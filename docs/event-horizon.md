# The event horizon

A design for resuming a run from its state at any depth of parallel forms,
replacing the shape of stages 1 and 2 in `docs/restore-plan.md` while
keeping what they are built on. Nothing here is built yet; the spikes at
the end decide whether it is.

## Why

A resume costs what it reads. Records alone make it replay the whole
history; stages 1 and 2 made it restore a capture and replay what came
after, but only where the capture reached:

| Suspended in | Today |
|---|---|
| Sequential code, any depth | Restored |
| A parallel form inside a long loop | Restored (stage 1) |
| A long branch of the outermost form | Restored (stage 2) |
| A branch inside a branch | Replayed from the outer branch's start |

The last row is not rare: a branch that loops and fans out on each pass.
Measured with `replay_measure` (a branch looping, two branches inside each
pass, in waves): a resume at pass 40,000 reads 80,009 records in 1.07 s,
and resuming after every pass adds up to about 6 hours. The same branch
without the inner form reads 8 records in 0.26 ms.

Each stage added a structure of its own (a form capture, frames for the
outermost bodies, a form being resumed) and left the next level to
replay. The event horizon is one rule that holds at every level.

## Terms

- **Branch.** Code that runs in order: the run itself, a body of a
  parallel form (a future), or an item of a mapping form whose items
  overlap. Every branch has a place, and so a key: the run's is the
  empty path, a future's is its own step (`x.orders`), an item's is its
  pass of the mapping step (`each~3`). Branches nest: a branch's code may
  hold a form, whose bodies are branches inside it.
- **Position.** Where a branch is: a site and a path from the branch's
  start, or *ended*, with its value or the failure it holds. A branch
  with no recorded position is at its start.
- **Context.** What a branch holds at its position: the values its live
  map gives there, counted from the branch's start, and the deadlines it
  entered since.
- **Pair.** A record that holds a branch's position and its context,
  under the branch's key. The run's pair is `_c`, today's capture.
- **Horizon.** The pairs of a run's open branches, one position for each.
  Everything a branch recorded before its position is behind the horizon;
  what it recorded after is its **tail**.
- **Open form.** A parallel form that has begun and not ended. Only open
  forms have branch pairs that matter; an ended form is one value in its
  parent's context.

## The model

### A snapshot is a tree of sequential snapshots

A branch is sequential code, and a sequential snapshot is complete: it is
what the sequential restore takes today, at any depth of loops, `let`,
mapping forms run in order, handlers and deadlines. So:

```text
pair(branch) = sequential context at its position
               where the position is inside an open form F:
                 context around F, and each branch of F has its own pair
               or: ended, with its value or failure
```

The tree is not written as one value. Each branch writes its own pair, and
the tree is read back by key: a form's branches are the pairs inside its
step's range (`inside` in the keys crate, kind `c`).

### No pair means "at the start"

Every pair is optional. A branch with no pair runs from its start and
replays its records, exactly as a branch does today. So a missing pair, a
pair refused (another build, malformed) or one that is stale costs that
branch its replay, never the run's correctness, and never the other
branches' restores. The run's pair missing is today's replay from the top.

### A pair changes only when its own branch moves

While a form is open, the code around it does not move: it waits for the
form. So the parent's context around the form is written once, when the
form first stops, and stays good until the form ends. A branch rewrites
only its own pair, when it stops again. Each write is one branch's
context, whatever the number of open branches; today the whole capture is
encoded again each time.

### Order of writes

- A branch's records are written before its pair, so a pair never points
  past what is recorded. A crash between the two leaves the pair behind:
  the records after it are its tail.
- A parent's pair is written before its branches' pairs are used: a
  branch pair with no parent pair at its form is not read.
- Nothing needs the pairs written together. Each is consistent with its
  own branch's records; branches share nothing that changes (they read
  values of their parent's, which are immutable, and meet again only
  through the parent after `@`).

### Order on keys

Comparing two keys answers: is one inside the other, does one come before
the other, or are they on concurrent branches. On one branch the order is
the program's: the program is deterministic, so from a position the next
keys are known.

- **Inside**: the outer's path is a prefix of the inner's, up to a
  separator. The keys crate already gives this as ranges.
- **Before / after**: the paths split at a sequential point. An earlier
  pass comes first, compared as a number (`~9` before `~10`, which bytes
  do not give). In one pass, the step or site that comes first in the
  program comes first: site ordinals, and an order of the steps directly
  inside a group.
- **Concurrent**: the paths split into different bodies of one parallel
  form, or different items of a mapping form whose items overlap.

Keys name steps, so their order is not in the key: it comes from the
program. That keeps keys stable across builds, as now (reordering two
futures changes no key), and records good for a replay after an edit. The
keys crate gets `compare(a, b, tables)`, with the tables carrying the
order of each group's steps; the proofs show it is a partial order, that
*inside* agrees with the prefix ranges, and that *concurrent* is exactly a
split at a `Branch` or an overlapping pass.

What the order is used for:

- **Staleness.** A pair is stale when a step around its position has an
  outcome recorded: the branch went past the step and the pair was not
  rewritten. That is a comparison, not a check written for each case.
- **The tail.** A record of a branch that is behind its pair is never
  read on a resume; a record that is neither behind a pair nor in a tail
  of an open branch is a broken history.
- **Pruning.** Records behind the horizon on every branch are not needed
  to resume (below).

### Restore

1. Read the run's pair. None, refused or stale: replay from the top.
2. Go down to its position, as the sequential restore does, taking its
   context in place of what made it.
3. Where the position is an open form, read the pairs in the form's
   range. For each body or item of the form:
   - ended: take its value or its failure, do not run it;
   - a pair that is good: go down into the body to its position, with
     its context, and apply step 3 again inside it;
   - no pair, refused or stale: run the body from its start.
4. From there the run goes on as any run: each branch replays its tail
   from its records, and calls past the tail are made.

The descent is the one the sequential restore has: a target site, range
checks on the way down, values restored by `let`, loops, mapping forms and
handlers. What changes is that a form is a node the descent goes through,
into each body, instead of a place it stops.

### Taking pairs

- **At a suspension.** Each branch that stops writes its pair: its
  position and its context, from its own live map. A branch that ends
  writes its value. The parent, the first time its form stops, writes
  its own pair at the form.
- **Run ahead in waves.** A body run ahead stops at a call whose outcome
  is not known: it writes its pair there, and the next wave, and the
  ordered run, go down to it. The runtime's frames for waves and its
  frames for the ordered run become the same thing: pairs.
- **At a checkpoint.** At a call, the plug may ask for the running
  branch's pair without stopping (`Hook::checkpoint() -> bool`). Only the
  running branch's pair changes: the branches around it are at their
  forms. A crash then replays only what came after.

When to take a pair, beyond a suspension, is the plug's to decide: every
`n` calls, every few seconds, or when a tail passes a size.

### What liveness must guarantee

A pair stands for everything behind it because the live map holds every
value later code can reach. That holds while:

- a past result is reached only through a binding: no form reads a step's
  result by name or walks the run's history;
- an embedder's form takes past values as arguments, never by reading a
  record itself.

A form that needs either must declare what it reads, so the compiler can
count it live. A program that gathers its own history (a loop that adds
every result to a vector) keeps it live: its pair grows with it, as its
replay would. That is the program's state, not a defect, but worth a lint.

### Values shared between pairs

One encoding today keeps a value shared where several places hold it, and
a deferred error the same error wherever it is held, so it is raised once.
Pairs are encoded apart, so a value held by a parent and read by a branch
is written in both. For plain values a copy is the same value. For a
deferred error it is not: two copies would raise twice. Either deferred
errors get an identity of their own (the key of the body that failed is
one), or a branch's pair refers to values of its parent's pair by index.
A spike decides.

### Pruning

What a resume needs is the horizon and the tails. Records behind the
horizon are needed only for a replay from the top (a capture refused
after a build changes), an audit or a view of a step's outcome. Dropping
them is the host's choice; the order says which they are. Branch pairs of
an ended form can go once the parent's pair is past the form.

### Builds

Each pair names its build, as a capture does. A new build refuses every
pair, and the run replays from the top: the records are what carry a run
across an edit. Restoring a pair across builds (when the branch's code
did not change) is not part of this design.

## What it replaces

| Today (stages 1 and 2) | Event horizon |
|---|---|
| One capture under `_c`, encoded whole at each suspension | One pair per open branch, each under the branch's key, written when it moves |
| Form capture (`"form": true`, `Description::forms`) | The parent's pair at an open form |
| `waiting`, `Live::Bodies`, `"again"` | Branch pairs; a branch that ended holds its value; no pair or a stale one means run from the start |
| Runtime `frames`, `kept`, `resuming`, `Bodies` | Pairs read by key, in waves and in the ordered run alike |
| Outermost form only | Any depth |
| The plug's checks of a capture and of each waiting body | `compare` on keys |

Kept as they are: the language, lowering, `settle`, live maps, the
snapshot codec, build pinning, the descent and its range checks, the keys
crate (extended), the test host, the fuzz, the recovery workflows and the
measurements. `tests/restore.rs`' rule, a restored run gives what a
replay gives, is the acceptance test, with the nested workload added.

The work starts on a new branch from the sequential restore (`a0de9e1`,
before the parallel stages), and takes tests and measurements from
`volodymyr/snapshotable-state`.

## Not in scope

- A state machine. A pair holds what a state machine's snapshot would
  hold; how the code gets back to a position (descent, or a dispatch on a
  state number) is apart from it, and can change later without changing
  pairs, keys or the plug.
- Captures anywhere but at a call.
- Pairs that outlive a build.
- An effect inside a `:keys` default: its sites stay refused.

## Spikes

Each spike answers one question, on a branch of its own, and is thrown
away or kept by what it measures. S1, S6 and S7 need nothing else; S2
needs S1's tables only for staleness, and can start with prefix ranges.

### S1: an order on keys from the program

- **Question.** Do site ordinals and an order of each group's steps give
  a partial order on keys that agrees with execution on every branch?
- **How.** Add the order of steps to the tables; write `compare` in the
  keys crate. Over the fuzz's programs, check that the records each
  branch writes are increasing under `compare`, that records of different
  bodies of one form are concurrent, and that *inside* agrees with
  `inside`. Look for the cases where emission order is not run order
  (handlers, loops, mapping forms, retries, `_d` and other kinds).
- **Done when.** No violation over the fuzz and the recovery workflows,
  and a written statement of the order for the Lean proof, with an
  estimate of the proof's size.
- **Stops the design if.** Program order cannot be read from the tables
  without putting ordinals into keys.

### S2: a pair per branch, any depth

- **Question.** Does a restore that goes down into each open form's
  branch pairs, at any depth, make a resume cost the tail only?
- **How.** Futures only, no waves, no mapping forms. Write a pair per
  branch under `<branch>_c`; restore recursively as above. Run the nested
  workload (a branch looping with two branches inside each pass) and a
  three-level one.
- **Done when.** Restored reads per resume grow less than 1.1× from 40 to
  80 passes at every depth (as `tests/restore.rs` checks today), the
  nested workload reads a constant number of records at pass 40,000, and
  the effect cases, the fuzz and the recovery workflows restore to what a
  replay gives.
- **Stops the design if.** Going down into a body needs code the
  sequential descent does not have, at each level.

### S3: values shared between pairs

- **Question.** How do pairs encoded apart keep a deferred error one
  error, and how much do they write twice?
- **How.** Effect cases where a future's failure is held by the parent
  and by a branch, and is raised once. Try an identity per deferred error
  against references into the parent's pair. Measure bytes written per
  suspension on the workloads in `replay_measure`.
- **Done when.** The cases raise each failure once after a restore, and
  the choice is made.

### S4: pairs in waves

- **Question.** Can bodies run ahead keep pairs in place of the runtime's
  frames, with waves still linear?
- **How.** S2's pairs used by waves and the ordered run; drop `frames`
  and `kept`. Run `waves_measure` and the long-branch workloads in waves.
- **Done when.** `waves_measure` stays linear (27.6 ms today for two
  branches of 1,000 calls), and the module is no larger than stage 2's
  (722 KB in turn, 733 KB in waves).

### S5: writing pairs apart

- **Question.** What do many small writes cost against one capture, and
  does a crash between two of them leave a run that resumes right?
- **How.** Count puts and bytes per suspension with 1, 10 and 100 open
  branches (a mapping form whose items overlap). Crash after each put,
  using the recovery harness, and resume.
- **Done when.** Every crash resumes to what a replay gives, and the
  write cost per suspension is known; if one batch write is needed, the
  plug's interface says so.

### S6: checkpoints

- **Question.** What does a check at every call cost, and what does a
  checkpoint save after a crash?
- **How.** `Hook::checkpoint`, asked after each call with a live map. A
  loop of 100,000 calls that never suspends: time with checks off and on,
  then a crash at 90% with a checkpoint every 1,000 calls.
- **Done when.** The check costs under a few percent of a call, and the
  resume after the crash reads at most what came after the last
  checkpoint.

### S7: memory that grows in a long branch

- **Question.** What does a branch keep on each pass? A live run of the
  long-branch workload ends at 11 MB of linear memory at pass 40,000, and
  the nested one at 20 MB, where a loop with no branch stays at 1.5 MB.
- **How.** Count what the runtime holds per pass in a body (handles,
  frames, tickets, waves' state) and find what is never released.
- **Done when.** The cause is known, and fixed or written down. It
  matters to long live runs whatever is chosen here, and to the size of a
  pair if what is kept is live.

## Open questions

- A branch's key for an item of a mapping form whose items overlap is its
  pass (`each~3_c`). Is a pair in a step's own range right for an item
  that is not a step of its own, and does dropping a step's records then
  drop its items' pairs as it should?
- Whether `c` is the pair's kind at every place (the run's `_c` being one
  of them) or the run keeps `c` and branches get a new kind. One kind is
  less to prove.
- Whether the parent's pair at an open form should hold which bodies have
  begun, or whether the form's own static shape and the items' count are
  enough.
