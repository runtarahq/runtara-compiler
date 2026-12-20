# Resuming from a capture

`docs/event-horizon.md` proposes replacing the parallel stages below with
one rule at every depth, and the spikes that decide it.

Carried out on branch `volodymyr/snapshotable-state`; where the code went
another way than first planned, this says what it does. A program under a
plug takes a capture where it suspends (`docs/embedding.md`, "Captures
where a program suspends"), and a resume starts from it: the latest
capture kept, then a replay of what was recorded after it, and a replay
from the top wherever a capture cannot be used (`docs/replay.md` has what
that changed).

The two combine. Say a run has recorded 1000 effects and the capture kept
was taken at the 950th: a resume restores the capture and replays the 50
after it, and is then where a replay of all 1000 would have left it. It
runs 100 more and suspends: the capture taken there covers all 1100, and
the next resume replays nothing. A capture is the program's state where it
suspends, not a log, so its size is what the program holds there, however
many effects came before; and what is replayed is never more than what was
recorded since the last capture kept.

Four parts, in the order they land:

1. the run's key, `_c` (`docs/capture-key.md`);
2. the runtime: loading a capture and handing it to the code;
3. the emitted code: walking back down to the site the capture was taken at;
4. the plug: writing and reading `_c`, and deciding whether to use it.

## What makes it possible

The phases before this one leave four facts the plan rests on.

- **Nothing is on the stack of handles at an effect** (`settle.rs`). What
  the program holds at a site is in locals, and the live map (`Live`) names
  each of them.
- **A site's place in the program is static.** Which `let` binding, which
  branch of an `if`, which handler body, which deadline it is inside is
  known from the site's id. Only the passes of loops and the positions in
  mapping forms vary, and the capture's `path` holds them.
- **Sites are numbered in the order they are first emitted** (a counter
  in `Module::site`; a body emitted twice reuses its ids through
  `Emit::given`), so the sites inside any subtree are one range of ids,
  `[lo, hi)`, and "is the target inside this node" is two comparisons.
  Bodies emitted twice are inside parallel and overlapping forms, which
  hold no target. The emitter records each node's range, and checks it is
  one, rather than assuming it.
- **The live map is in the order the code descends**: outermost binding
  first. Restoring in that order is a cursor over the capture's `values`.

## Part 3: the emitted code (the large part)

### Approach: rewind by descending

The run function starts as it always does. When a restore is under way,
a global `target` holds the capture's site; otherwise it is `-1`. Each
node that has a capturable site inside it checks, before running, whether
the target is in its range. Where it is, the node does not evaluate what
comes before the target: it takes the values it would have held from the
capture and goes straight into the child that holds the target. At the
target's effect, `target` becomes `-1` and the program runs on as it
always does.

This is how Asyncify rewinds, without its unwinding half: the capture is
already taken where the program suspends. It needs no copy of the code for
each site and no dispatch table: the cost is one range check on each node
on a path to a capturable site, and nothing elsewhere.

The alternative, one resume block for each site reached by a dispatch at
entry, copies every enclosing loop and handler once for each site inside
it. Code grows with sites times nesting depth; rewinding grows with the
nodes alone.

### Node by node

`R` below is "rewinding and the target is inside this child".

| Node | Rewinding into it |
|---|---|
| `Let` | Bindings before the one that holds the target are not evaluated: each takes its value from the capture (`Live::Let`), then its pattern binds it as usual (destructuring is pure). The binding that holds the target, or the body, is entered. |
| `If` | Run as on any run: the condition is pure or reads restored values and replays its effects, so it takes the branch it took. |
| `Loop` | The pass's binding values come from the capture (`Live::Loop`), `first` is 0, and the pass counter is the capture's path entry. The binding expressions are not evaluated; the patterns bind. |
| `Each` | `items` comes from the capture (`Live::EachItems`), the results buffer is allocated for `count` and filled with the results captured so far (`Live::EachResults`), `at` and the position come from the path. The collection is not evaluated. Overlapping `Each` is never a target: it is refused at capture. |
| Handler (`try`) | Where the target is in the handler's body: the protected body is not run, and the caught error comes from the capture (`Live::Handler`). Where it is in the protected body: the catch block is entered as usual, so a later failure is still caught. |
| `Group` | Entered as usual, `rt_group_enter` included. The plug finds no outcome for a group still running; one with an outcome means the capture is stale, which part 4 checks before a restore begins. |
| `Deadline` | Entered as usual: `millis` is evaluated and the clock effect replays its record, so the expiry is the one the first run computed. At the target, `rt_restore_end` checks the deadlines entered against the capture's. |
| `Effect` at the target | `rt_restore_end(site)`, then `target` becomes `-1`. The input and options are evaluated (after `settle.rs` they are locals and literals), and the effect runs as on any resume: the plug has its recorded outcome, or suspends again. |
| `Effect`, not the target | Reached only where a node above runs as usual (`If`, `Deadline`, a condition): it replays its record, as on any resume. |
| `Parallel`, a `:keys` default | Hold no target: sites inside them are refused at capture. |

Handle scopes are entered on the way down as they are on a first run, and
each restored value is made in the scope it is bound in, so they are freed
where they would have been.

### Emitter changes

- The body holds the target in a local, set at its entry from
  `rt_restore_target()` under a plug where the body calls an effect.
- Each case above is an `if (target - lo) <u len then restore else as
  now` around the part it skips, emitted in place, so the branches inside
  the `else` keep their depth. `lo` and `len` are written as placeholders
  and patched once the node's children are emitted and their sites have
  ids; `len` is 0 where the range holds no site with a live map.
- No check is emitted inside a parallel form or a body run ahead.
- The order of `rt_restore_next` calls is the order of the live map;
  `rt_restore_end` at the target checks that every value was taken, and a
  program that takes other than the capture holds aborts.

### What the description says

`Description` gains, for each site, whether it can be a restore target.
That is `live[site].is_some()` today. Nothing else changes: the build
fingerprint already covers the code and the live maps.

## Part 2: the runtime

New exports in `abi.rs`, all under the plug only:

| Export | Does |
|---|---|
| `rt_restore_begin() -> i32` | Asks the plug for a capture (`Hook::restore`) and reads it: checks `build` against `rt_build`'s, the site against the tables, decodes `values` (`snapshot::decode`), keeps `site`, `path` and `deadlines`. 0 where there is none, or it is refused, malformed or for another build, or its path has a parallel body's entry: the run replays from the top. |
| `rt_restore_target() -> i32` | The capture's site, or `-1`. |
| `rt_restore_next() -> handle` | The next captured value, in order. |
| `rt_restore_items(buffer, room) -> u32` | Fills a mapping form's results buffer with the next captured list, and gives its length. |
| `rt_restore_pass(depth) -> u32` | The capture's path entry at `depth`. |
| `rt_restore_end(site) -> i32` | At the target: checks the site, that every value was taken and that the deadlines entered are the capture's. 0 aborts the run. |

A target's path has passes only. A site inside a parallel form is never
captured (the emitter marks it, and `holds_uncaptured` refuses where the
runtime holds a parallel form's state), so a branch entry in a capture's
path means it is malformed: it is refused, and no restore enters a
parallel form. Restoring inside one would need the capture to take that
state too; it is not planned.

The runtime keeps the restore state beside the capture state, and refuses
a second `rt_restore_begin` in one run. `holds_uncaptured` already makes
sure a capture holds everything the runtime does; the restore puts back
exactly that.

Tests: round trips in `abi.rs` (take a capture, restore it in a fresh
runtime, compare), and a refused build, a malformed capture and a
truncated value list.

## Part 4: the plug

The capture is taken inside the module, where the durable plug is, so the
plug writes and reads it itself. `Hook` gains two methods with defaults
that do nothing, so a plug that does not restore is unchanged:

```rust
/// What was taken where the program suspends: kept for the next run.
fn captured(&mut self, capture: &[u8]) {}
/// What the last run kept, to resume from; `None` to replay from the top.
fn restore(&mut self) -> Option<Vec<u8>> { None }
```

`rt_capture_end` calls `captured` for a capture that was not refused;
`rt_restore_begin`, which the run's entry calls after the tables and the
build, calls `restore`.

The durable plug:

- **Offers** every capture to the store with `put(_c, record)`, a new
  record kind byte `'c'` in its envelope, after the suspending effect's
  own record. A refusal is not put. Whether a capture is kept, and how
  often, is the store's to decide, not the compiler's or the plug's: the
  system behind the store may keep every one, keep one past some size of
  history, or keep none, and a run is correct whichever it does. An older
  `_c` is as good as the newest: the run restores from it and replays the
  records written after it. The store applies puts in order, so a kept
  capture never names a site whose earlier records are missing.
- **Reads** `_c` at the start of a run. It is used only where:
  - its build is this module's (checked again by `rt_restore_begin`);
  - **it is not stale**: no group around the site has a recorded outcome
    at the captured path. A step that ended may have had its records
    dropped by the store, and those are what a restore inside it would
    replay; while every step around the site is running, its records are
    all there. The plug walks the site's group chain with
    `runtara_durable_keys::group_key` and gets each; that is one get for
    each group around the site, against one get for each recorded step in
    a replay.
  - Otherwise the run replays from the top, exactly as today.
- **Replays what came after**: nothing new. Past the target, every effect
  the run reaches asks the plug as on any resume, and finds its record
  where the run got further than the capture.

`docs/embedding.md`, "The plug's part in a restore", says this for an
embedder.

## Part 1: keys and pins

- `runtara-durable-keys`: `run_key` and the kind `c`, with their proofs
  (`docs/capture-key.md`; branch `run-key`). Committed in that repository
  and its Lean proofs build; still to push, and to run its CI's
  `check-proofs.sh` (it checks the hand-written `run_key` in `Funs.lean`
  against Aeneas).
- This workspace: until that branch is pushed, `[patch]` in `Cargo.toml`,
  `examples/embedder/Cargo.toml` and `examples/upgrade-scenarios/Cargo.toml`
  builds it from the checkout beside this one. Once pushed, the patch goes
  and the pinned revision moves.
- Runtara: its pin moves from `runtara-compiler` at `95c3aa1` to
  `runtara-durable-keys` at the new revision, before any runtime writes
  `_c`: its store and server parse keys, and refuse a kind they do not
  know. Whether the move is a drop-in is to be checked there.

## Testing

- **`tests/restore.rs`** drives programs to their end with a store that
  keeps no capture (a replay from the top at each resume), every capture,
  and one in three, with and without a host that crashes partway through
  runs, and checks each ends alike and makes the same calls: lets, loops,
  nested loops, mapping forms, handlers, deadlines, held failures, effects
  among arguments, parallel forms. A capture inside a step that has ended,
  one of another build, and bytes that are not a capture or a damaged one
  are not resumed from. A fuzz writes nested programs and scripts and
  compares the ways.
- **Effect cases**: the durable mode resumes from the captures the plug
  keeps, and a second pass, with no capture kept, replays from the top.
- **`tests/recovery.rs`**: six workflows (`tests/recovery/*.rt`) recovered
  from a crash at each of their calls, and in every run, with each way of
  keeping captures.
- **`replay_measure`**: reads for each resume stay flat as the history
  grows (`docs/replay.md`).

## Parallel forms

A program that suspends inside a parallel form (`future`, `pmap`, branches
that overlap) was refused a capture, and a resume replayed from the last
capture before the form: for a loop of 100,000 passes with branches inside
each, that is every pass since, as costly as before any of this. Runtara
declares a start import for every agent's call, so its branches run in
waves; whatever is done must hold for them.

### What a complete capture is

Inside a parallel form the program is in several places at once. Its
state at a suspension is a tree: the path down to the form, as for a site,
then for each branch its value or held failure where it finished, or its
own path down to the effect it waits at, with its own values; a nested
form branches again. The rest of what the runtime holds while a form runs
is not state of its own:

| Held | Rebuilt from |
|---|---|
| Tickets of calls started | The call's durability key: started again, it is answered from its record, or reaches the same call at the host, as on a replay. |
| Bodies run ahead | The branches' positions. |
| Groups entered ahead | The positions: the groups around a site are static. |
| Wakes of other bodies | Each waiting branch asks its effect again. |

So the capture's format is that tree, and each stage below fills in more
of it; whatever a stage does not take, the run replays, as now.

### Stage 1: the form's start (done)

Where a program suspends inside a parallel form that no other is around,
what is live around the form is still held as it was when the form began:
nothing outside a form changes while its branches run. The capture takes
those values, with the form as its target, and leaves out the form's own
state, which is rebuilt. A restore goes down to the form, in the pass it
was in, and runs it as a replay would: its branches replay their records
of this run of the form, and the run goes on.

- **Target.** The form's first site, marked as a form (`"form": true`).
  It is inside every node around the form, so their range checks lead
  down to it; no site inside a parallel form has a check of its own, so
  nothing else stops there. A form with no effect never suspends and is
  never a target. For a mapping form whose items overlap, the target is
  after its collection, which runs again on the way down (it is pure, or
  replays).
- **Description.** `Description::forms`: for each form a capture can be
  taken at, by its target, what is live around it. Sites inside keep no
  live map. The build covers it.
- **Runtime.** `rt_capture_form_end` takes the capture where the form
  suspends, refusing it only for a value with no encoding or other
  deadlines than the compiler saw; a form capture's path is the form's,
  shorter than its target site's, and has passes only.
- **Plug.** A capture is stale where a step around the form has ended;
  the steps inside the form are not looked at, as a branch that has
  ended has its outcome recorded.

That makes a resume of a long loop with branches inside cost what one
run of the form recorded, whether or not its branches run in waves
(`docs/replay.md`: 10 reads a resume at any pass, against 80,009 replayed
at pass 40,000). It did not help a single branch that itself runs long:
that branch's run was replayed, until stage 2.

Tested by `tests/restore.rs` (loops with branches and with items that
overlap, in waves and not; the fuzz writes nested futures and overlapping
mapping forms, half of them in waves) and `tests/recovery.rs` (a sync whose
every pass suspends inside its branches, crashed at each call; every
workflow with a parallel form is recovered in waves too).

### Stage 2: branches resumed where they wait

Resuming inside a branch needs each waiting branch's position and values.
Descending into branches, as the sequential restore does, would have to
work in both copies of a branch that waves emit (one to run ahead and
start its calls, one to run in order). Compiling each branch as a state
machine instead (a state number and a frame of what is live across its
suspensions) was to remove the second copy. The spike below measured what
the second copy and the waves cost, and tried the frame without the
flattening.

#### The spike (2026-12-19)

`cargo run --release -p runtara-compiler --example waves_measure`: two
branches, each a loop of `k` calls where each waits for the one before,
one run with no plug.

What waves cost today. Each wave runs every branch from its start, taking
the answers the waves before it got, as far as the first call with no
answer, and starts it; an ordered run follows. A branch of `k` dependent
calls is run from its start `k` times:

| k | Calls in turn | In waves | Per call, in waves |
|---:|---:|---:|---:|
| 10 | 0.17 ms | 0.73 ms | 36.5 µs |
| 100 | 0.98 ms | 47.6 ms | 238 µs |
| 500 | 4.57 ms | 1,161 ms | 1,161 µs |
| 1,000 | 8.94 ms | 4,639 ms | 2,320 µs |

So the waves are quadratic in a branch's length, with or without a plug,
before any suspension. The second copy of the bodies costs little: 8 KB
on a module of 705 KB.

The prototype (then `resumable-branches`, a feature of `runtara-compiler`;
the default since). A body run ahead that stops where no answer is known keeps a
frame: the site, the path, its deadlines and the values its own bindings
hold, exactly a capture's, kept in memory by the body's id and the path
where it begins (`rt_frame_keep`). The next wave goes down to the frame's
site with the same rewind the sequential restore uses (`rt_frame_resume`,
then the existing wrappers and `rt_restore_end`), and a body that ended is
passed over (`rt_frame_done`). Only a parallel form that no other is
around keeps frames; a body that stops inside a form of its own keeps
none, and runs from its start in the next wave as before. The ordered run
is unchanged: it runs each body from its start once, and tells the plug
of each effect in order, which is what writes the records.

| k | In waves, frames kept | Per call |
|---:|---:|---:|
| 10 | 0.32 ms | 16.2 µs |
| 100 | 2.44 ms | 12.2 µs |
| 500 | 14.7 ms | 14.7 µs |
| 1,000 | 32.0 ms | 16.0 µs |

Linear: 145 times faster at 1,000 calls a branch, for 4.8 KB more code.
With the feature on, every test of `runtara-compiler` passes (136),
among them the waves' properties over nested forms with suspensions,
errors and skips, the effect cases with calls started, and the restore
fuzz and the recovery workflows in waves.

#### What it says

- **No flattening.** What a state machine gives a branch, resuming where
  it stopped with what it held, the frame and the rewind give without
  turning structured code into a dispatch loop: no new way of emitting
  loops, handlers or scopes, and a resume costs a range check for each
  node on the way down. A dispatch loop would be a rewrite of the emitter
  for no measured gain.
- **The second copy stays.** It costs little, and it is what keeps the
  plug told of effects in order. Removing it is not worth what it would
  change.
- **A frame is the tree's node for a branch.** The snapshot of a form that
  suspends is what is live around it (stage 1) and, for each branch that
  waits, its frame. That is what stage 2 is.

#### What was built (done)

- **Waves keep frames, always.** A body of a parallel form that no other
  is around, run ahead, keeps where it stops (`rt_frame_keep`) by the path
  where it begins; the next wave goes down to it (`rt_frame_resume`), and
  passes over a body that ended (`rt_frame_done`). A form clears what its
  bodies kept as it begins (`rt_frames_clear`). The same holds for the
  items of a mapping form whose items overlap.
- **The ordered run keeps frames where a body suspends.** The same sites
  keep what the body holds where it suspends in its turn; a body that
  suspends inside a parallel form of its own keeps nothing, and says it
  waits (`rt_body_waits`).
- **The form's capture holds its bodies.** After what is live around the
  form: the values its bodies gave, one vector (`Live::Bodies`), then one
  vector for each body that waits, what it held from its start, all in
  one encoding, so a future's failure held in two places stays one.
  `"waiting"` names each by its entry in the path, with the site, path and
  deadlines where it suspended, or marks it `"again"`. The description
  gives each frame site what is live there from the body's start
  (`Description::frames`); the build covers it.
- **A restore goes down into each body.** Arrived at the form, the
  runtime holds its bodies (`resuming`). In waves and in its turn, a body
  that ended gives its value (`rt_body_resume`, `rt_body_value`) and is
  not run; one that waits goes down to its frame with the rewind the
  sequential restore uses, its own target local in place of the
  function's; one marked `"again"`, or not begun, runs from its start.
  The ordered run goes down to the frame the capture holds, not to where
  the waves have since taken the body: everything before that frame's
  site is recorded, and what the waves did after it is not yet.
- **The second copy's sites.** The ordered copy reuses the ids its first
  emission gave; the rewind's ranges inside it read the next id from those
  (`Emit::sites`), where they had always been empty.
- **The plug** checks each waiting body as it checks a capture: one
  inside a step that has ended since is marked `"again"`. The rewind
  would not reach its site anyway, as a step with a record is skipped on
  the way down; the mark keeps the frame from being installed and left
  half restored. The same holds of the check on a whole capture: the
  sequential test of a capture inside a step that has ended passes with
  the check off, so the check is a guard, not what makes it pass.

Nested forms: a form inside a body keeps no frames of its own, and a body
that stops inside one keeps none either; it runs again from its start, in
the next wave or on a restore. Only the outermost form's bodies resume in
place.

Tested by `tests/restore.rs`: two branches and three overlapping items,
each a loop of calls that each suspend, in waves and not, every way the
other tests drive (captures kept or not, crashes); at twice the length a
resume reads as much as before, where a replay reads more, and with the
ordered run made to run bodies from their start the test fails. A branch
waiting in a step that has ended since runs again from its record. The
fuzz and the recovery workflows run unchanged over frames; the effect
cases check each body's frame against `Description::frames`.

Measured (`replay_measure`, "one long branch, in waves": a future that is
the loop, waiting on every pass, beside one that looked an order up once):
a resume at pass 40,000 reads 8 records in 0.26 ms, where before stage 2
it replayed the branch, 40,007 reads in 212 ms; all 40,000 resumes add up
to 9.0 s, against 70 min. Two branches a pass read 11 where stage 1 read
10: the plug's check of the body that waits. `waves_measure` stays linear
(27.6 ms for two branches of 1,000 calls in waves); its module, two
branches with no plug, grew from 705 to 722 KB in turn and from 713 to
733 KB in waves, the runtime's new functions with it.
