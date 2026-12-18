# What a resume costs

A suspended workflow resumes in a new instance, which runs the program from
the start. The durable plug answers each step and effect it has a record of
from the store, so nothing is called twice. A step that ended is skipped in
one `get`, whatever it did. A loop whose step has not ended is not: every
pass it has made runs again, and each step in a pass costs a `get`. A loop
that suspends on every pass (an agent taking one message at a time, a poll)
then pays for its whole history on every resume, and for the square of it
over the run.

This is the baseline for resuming from saved state, with replay as the
fallback.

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

## Toward resuming from state

A resume is to start from what the program held where it suspended, and
replay only what was recorded after that; a full replay stays what happens
whenever that cannot be done. In place so far, with nothing restoring yet
(`docs/embedding.md`, "Captures where a program suspends"):

- every effect is settled, so nothing is pending on the stack of handles
  where a program suspends;
- the snapshot encoding of values, which carries a future's failure and
  refuses what it cannot keep exactly;
- a live map for each site, and a capture of it where a program suspends
  under a plug, checked against every effect case;
- a capture refused where the runtime holds more than it takes, and named
  by the build it is good for;
- the plug's part in a restore, proposed.

Still to come: restoring from a capture outside parallel forms, then inside
them, each measured here against the baseline above.
