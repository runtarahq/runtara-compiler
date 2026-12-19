# What a resume costs

A suspended workflow resumes in a new instance. Replayed, it runs the
program from the start, and the durable plug answers each step and effect
it has a record of from the store, so nothing is called twice. A step that ended is skipped in
one `get`, whatever it did. A loop whose step has not ended is not: every
pass it has made runs again, and each step in a pass costs a `get`. A loop
that suspends on every pass (an agent taking one message at a time, a poll)
then pays for its whole history on every resume, and for the square of it
over the run.

The baseline below is that replay. Resumed from a capture, the program
starts where it suspended instead (`docs/restore-plan.md`): the second half
measures that, with replay as the fallback.

## Measuring

```sh
cargo run --release -p runtara-compiler --example replay_measure
```

For each N, one run records N passes of a loop and suspends at the next;
the resume over that store is then timed. Two loops: one effect a pass (a
wait), and three (a log line, a lookup, a wait). The store is an in-memory
map: against a real store, add the `get`s times its latency.

## Baseline (2026-12-18)

One machine: AMD Ryzen 7 7840HS, Linux, wasmtime with Cranelift, release
build. Medians.

One effect a pass:

| N | Resume | Per recorded pass | `get`s | `put`s |
|---:|---:|---:|---:|---:|
| 0 | 0.08 ms | - | 5 | 2 |
| 1,000 | 3.18 ms | 3.18 µs | 1,005 | 2 |
| 10,000 | 33.5 ms | 3.35 µs | 10,005 | 2 |
| 25,000 | 87.2 ms | 3.49 µs | 25,005 | 2 |
| 40,000 | 140 ms | 3.50 µs | 40,005 | 2 |

Three effects a pass:

| N | Resume | Per recorded pass | `get`s | `put`s |
|---:|---:|---:|---:|---:|
| 0 | 0.11 ms | - | 11 | 6 |
| 1,000 | 8.82 ms | 8.82 µs | 3,011 | 6 |
| 10,000 | 92.4 ms | 9.24 µs | 30,011 | 6 |
| 25,000 | 214 ms | 8.56 µs | 75,011 | 6 |
| 40,000 | 370 ms | 9.26 µs | 120,011 | 6 |

A run that suspends on every pass, all its resumes added up:

| Passes | One effect a pass | Three effects a pass |
|---:|---:|---:|
| 1,000 | 1.6 s | 4.4 s |
| 10,000 | 172 s | 452 s |
| 40,000 | 46 min | 1.98 h |

- A resume costs a fixed amount per recorded pass, about 3.5 µs and one
  `get` for each step in it, so it grows linearly with the history and the
  run's total grows with its square.
- What a resume writes does not grow: the new pass's records only.
- Against a store with a 0.2 ms round trip, the `get`s alone make a resume
  at 40,000 passes of one effect take about 8 s.

## Resuming from a capture (2026-12-18)

The same machine and measurement, with the durable plug keeping every
capture under `_c` and each resume starting from it (`docs/restore-plan.md`).
Medians.

One effect a pass:

| N | Resume | `get`s | `put`s |
|---:|---:|---:|---:|
| 0 | 0.10 ms | 8 | 3 |
| 1,000 | 0.11 ms | 8 | 3 |
| 10,000 | 0.19 ms | 8 | 3 |
| 25,000 | 0.25 ms | 8 | 3 |
| 40,000 | 0.27 ms | 8 | 3 |

Three effects a pass:

| N | Resume | `get`s | `put`s |
|---:|---:|---:|---:|
| 0 | 0.13 ms | 12 | 7 |
| 1,000 | 0.14 ms | 12 | 7 |
| 10,000 | 0.24 ms | 12 | 7 |
| 25,000 | 0.35 ms | 12 | 7 |
| 40,000 | 0.34 ms | 12 | 7 |

A run that suspends on every pass, all its resumes added up:

| Passes | One effect a pass | Three effects a pass |
|---:|---:|---:|
| 1,000 | 0.1 s | 0.1 s |
| 10,000 | 1.3 s | 1.8 s |
| 40,000 | 8.5 s | 11.4 s |

Two branches a pass, a lookup and the wait, as futures whose calls are
started ahead of their turn: the run suspends inside the parallel form on
every pass, and a resume restores around the form, in its pass. With
`REPLAY_ONLY` set, the same measurement keeps no capture.

| N | Restored | `get`s | Replayed | `get`s |
|---:|---:|---:|---:|---:|
| 0 | 0.14 ms | 10 | 0.14 ms | 9 |
| 1,000 | 0.15 ms | 10 | 10.1 ms | 2,009 |
| 10,000 | 0.26 ms | 10 | 103 ms | 20,009 |
| 40,000 | 0.32 ms | 10 | 411 ms | 80,009 |

All its resumes added up: 10.8 s restored at 40,000 passes, 2.3 h
replayed.

- A resume reads the same whatever the history: the capture, the steps
  around its site (to know it is not stale), and the records of the pass
  it resumes in. Against a 0.2 ms store that is under 3 ms at any N,
  where a replay of 40,000 passes took about 8 s.
- It writes one record more: the capture.
- What grows with N is the store itself, which the measurement keeps in
  memory; its own lookups are what the slight rise in time is.
- A run's total grows linearly with its passes, not with their square:
  40,000 passes of one effect take 8.5 s, against 46 min replayed.

One long branch: a future that is the loop, waiting on every pass, beside
one that looked an order up once. The run suspends inside the form on every
pass, and a resume goes down into the branch, to the pass it waits in.

| N | Restored | `get`s | Replayed | `get`s |
|---:|---:|---:|---:|---:|
| 0 | 0.15 ms | 8 | 0.13 ms | 7 |
| 1,000 | 0.15 ms | 8 | 5.19 ms | 1,007 |
| 10,000 | 0.19 ms | 8 | 51.9 ms | 10,007 |
| 40,000 | 0.26 ms | 8 | 212 ms | 40,007 |

All its resumes added up: 9.0 s restored at 40,000 passes, 70 min
replayed. With two branches a pass, a resume now reads 11 where it read
10: the plug checks that no step around the body that waits has ended.

A resume replays from the start where no capture can be used: none kept,
one of another build, or one inside a step that has ended; there it costs
what the baseline above says. Inside a parallel form, a body that waits
inside a parallel form of its own runs again from its start, and replays
what it recorded.
