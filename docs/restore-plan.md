# Resuming from a capture: the plan

A plan, not yet carried out. Today a program under a plug takes a capture
where it suspends (`docs/embedding.md`, "Captures where a program
suspends"), and a resume replays every recorded effect from the top
(`docs/replay.md`). This is what is left to resume from the capture
instead: the latest capture, then a replay of what was recorded after it,
and a replay from the top wherever a capture cannot be used.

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
| `If` | The condition is not evaluated; the branch that holds the target is entered. If the target is in the condition, it is entered. |
| `Loop` | The pass's binding values come from the capture (`Live::Loop`), `first` is 0, and the pass counter is the capture's path entry. The binding expressions are not evaluated; the patterns bind. |
| `Each` | `items` comes from the capture (`Live::EachItems`), the results buffer is allocated for `count` and filled with the results captured so far (`Live::EachResults`), `at` and the position come from the path. The collection is not evaluated. Overlapping `Each` is never a target: it is refused at capture. |
| Handler (`try`) | Where the target is in the handler's body: the protected body is not run, and the caught error comes from the capture (`Live::Handler`). Where it is in the protected body: the catch block is entered as usual, so a later failure is still caught. |
| `Group` | Entered as usual, `rt_group_enter` included. The plug finds no outcome for a group still running; one with an outcome means the capture is stale, which part 4 checks before a restore begins. |
| `Deadline` | `millis` and the clock effect are not run; the expiry comes from the capture's `deadlines`, in order, through a new `rt_deadline_restore`. |
| `Effect` at the target | `target` becomes `-1`. The input and options are evaluated (after `settle.rs` they are locals and literals), and the effect runs as on any resume: the plug has its recorded outcome, or suspends again. |
| `Effect`, not the target, and every other node | Not on the path, so never reached while rewinding. |
| `Parallel`, a `:keys` default | Hold no target: sites inside them are refused at capture. |

Handle scopes are entered on the way down as they are on a first run, and
each restored value is made in the scope it is bound in, so they are freed
where they would have been.

### Emitter changes

- `Emit` keeps, for each node it emits, the range of capturable sites
  inside it. Site ids are given in one pass, so the range is known once the
  node's children are emitted; the check goes before them. Either emit the
  children into a buffer and prepend the check, or compute the ranges in a
  walk before emitting (the walk `liveness` already does).
- A global `target` in the module, set at entry from
  `rt_restore_target()` under a plug, and only where the module has a
  capturable site.
- Each case above gets an `if R then restore else as now` around the part
  it skips. The `else` side is today's code, unchanged.
- The order of `rt_restore_next` calls is the order of `self.live`; a
  debug check at the target compares the count with the live map's
  length.

### What the description says

`Description` gains, for each site, whether it can be a restore target.
That is `live[site].is_some()` today. Nothing else changes: the build
fingerprint already covers the code and the live maps.

## Part 2: the runtime

New exports in `abi.rs`, all under the plug only:

| Export | Does |
|---|---|
| `rt_restore_begin(ptr, len) -> i32` | Reads a capture: checks `build` against `rt_build`'s, decodes `values` (`snapshot::decode`), keeps `site`, `path` and `deadlines`. 0 where the capture is refused, malformed or for another build, or where its path has a parallel body's entry: the run replays from the top. |
| `rt_restore_target() -> i32` | The capture's site, or `-1`. |
| `rt_restore_next() -> handle` | The next captured value, in order. |
| `rt_restore_items(buffer, at)` | Fills a mapping form's results buffer with the next captured list. |
| `rt_restore_pass(depth) -> u32` | The capture's path entry at `depth`. |
| `rt_deadline_restore()` | Enters the next captured deadline, as `rt_deadline_enter` would. |
| `rt_restore_end()` | At the target: checks every value was taken, and drops what is left. |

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

`rt_capture_end` calls `captured`; the run's entry calls `restore` before
anything else and hands the result to `rt_restore_begin`.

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

`docs/embedding.md`'s "The plug's part in a restore (proposed)" becomes
this section, no longer proposed.

## Part 1: keys and pins

- `runtara-durable-keys`: `run_key` and the kind `c`, with their proofs
  (`docs/capture-key.md`; branch `run-key`). Committed and pushed in that
  repository, its CI's `check-proofs.sh` passing (it checks the
  hand-written `run_key` in `Funs.lean` against Aeneas).
- This workspace: the revision in `Cargo.toml` and in
  `examples/upgrade-scenarios/host/Cargo.toml`.
- Runtara: its pin moves from `runtara-compiler` at `95c3aa1` to
  `runtara-durable-keys` at the new revision, before any runtime writes
  `_c`: its store and server parse keys, and refuse a kind they do not
  know. Whether the move is a drop-in is to be checked there.

## Testing

- **Effect cases, a fourth mode.** `tests/effect_cases.rs` runs each case
  with no plug, with the durable plug, and replayed. Restored: at each
  suspension, a fresh instance restores from the capture and runs on; its
  calls and its result must be the replayed run's. Where the capture was
  refused, the restored run must be a replay.
- **Stale captures.** A case that suspends inside a step, ends the step,
  and then drops the step's ranges: the restore must fall back to replay.
- **`tests/capture.rs`** gains a restore for each test it has: let, loop,
  arguments, mapping form, handler, deadline, futures.
- **`replay_measure`** gains a restored column. The expectation, to be
  measured: gets for each resume stay flat as the history grows, against
  one for each recorded step today.
- **Code size**: the corpus compiled with and without the rewind checks,
  in `docs/replay.md`.

## Order of work

1. Keys: commit and push the `run-key` branch; CI's proofs pass; bump the
   pin here (part 1).
2. Runtime restore exports, with their unit tests (part 2).
3. Emitter: ranges, the `target` global, and the node cases, with
   `tests/capture.rs` restores driven by a fake host that hands the capture
   straight to `rt_restore_begin` (part 3).
4. Hook methods and the durable plug; the fourth effect-case mode; stale
   captures (part 4).
5. Measurement and docs.

Each step is a commit and leaves every check passing: until step 4, no
plug calls `restore`, so nothing restores outside tests.
