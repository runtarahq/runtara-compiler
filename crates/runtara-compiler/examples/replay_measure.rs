// Copyright (C) 2026 SyncMyOrders Sp. z o.o.
// SPDX-License-Identifier: AGPL-3.0-or-later
//! What a resume costs under the durable plug as a run's history grows: a loop whose step
//! has not ended, suspended at pass N, resumed.
//!
//! ```sh
//! cargo run --release -p runtara-compiler --example replay_measure
//! ```
//!
//! For each N the store is built in one run: N passes answered, then a "not yet". The
//! resume is then timed over a copy of that store: it replays the N passes from their
//! records, answers pass N, and suspends at pass N + 1. A run that suspends on every pass
//! pays one such resume per pass; the last table adds them up.
//!
//! The store is an in-memory map, so a `get` here costs next to nothing: against a real
//! store, add the `get`s column times its latency.
//!
//! Each resume restores the capture the run kept. With `REPLAY_ONLY` set in the
//! environment, the store keeps none, and each resume replays from the start.

#[path = "../tests/common/mod.rs"]
mod common;

use std::time::{Duration, Instant};

use common::durable_runtime_bytes;
use runtara_compiler::workflow::{Compiled, compile_with};
use runtara_test_host::forms::TestForms;
use runtara_test_host::{Answer, Ended, Host, declarations_that_start, run};
use serde_json::{Value, json};
use wasmtime::{Engine, Module};

const HEADER: &str = "(ns measure (:require [runtara.core :as wf] [store :as store]))\n\
                      (def config {:name \"Measure\"})\n";

/// One effect a pass: the pass waits for a message and adds it up.
const ONE: &str = "(defn run [data]
  (loop [n 0 total 0]
    (if (< n (:passes data))
      (let [message (wf/wait-for-signal)]
        (recur (inc n) (+ total (:k message))))
      total)))";

/// Three effects a pass: a log line and a lookup before the wait.
const THREE: &str = "(defn run [data]
  (loop [n 0 total 0]
    (if (< n (:passes data))
      (let [_       (wf/log \"info\" \"pass\")
            order   (store/get-order {:id n})
            message (wf/wait-for-signal)]
        (recur (inc n) (+ total (:k message) (:k order))))
      total)))";

/// Two branches a pass, which overlap: a lookup and the wait. With `waves`, their calls can
/// be started ahead of their turn.
const BRANCHES: &str = "(defn run [data]
  (loop [n 0 total 0]
    (if (< n (:passes data))
      (let [order   (future (store/get-order {:id n}))
            message (future (wf/wait-for-signal))]
        (recur (inc n) (+ total (:k @message) (:k @order))))
      total)))";

/// One branch that is the loop, beside one that looked an order up once: every pass is
/// inside the branch, which waits at pass N.
const LONG_BRANCH: &str = "(defn run [data]
  (let [order (future (store/get-order {:id 0}))
        total (future (loop [n 0 total 0]
                        (if (< n (:passes data))
                          (let [message (wf/wait-for-signal)]
                            (recur (inc n) (+ total (:k message))))
                          total)))]
    (+ (:k @order) @total)))";

const PASSES: [usize; 7] = [0, 100, 1_000, 5_000, 10_000, 25_000, 40_000];

/// What one pass's effects answer: every effect but the wait answers at once.
fn script_pass(host: &mut Host, lookups: bool, wait: Answer) {
    if lookups {
        host.script("store/get-order", Answer::Value(json!({"k": 1})));
    }
    host.script("runtara.core/wait-for-signal", wait);
}

struct Workload {
    name: &'static str,
    effects_a_pass: usize,
    lookups: bool,
    /// One lookup, before the first pass, in place of one a pass.
    lookup_once: bool,
    compiled: Compiled,
    module: Module,
}

/// A store with `passes` passes recorded and the run suspended at the next.
fn recorded(engine: &Engine, w: &Workload, input: &Value, passes: usize) -> Host {
    let mut host = Host::default();
    if w.lookup_once {
        host.script("store/get-order", Answer::Value(json!({"k": 1})));
    }
    for _ in 0..passes {
        script_pass(&mut host, w.lookups, Answer::Value(json!({"k": 1})));
    }
    script_pass(
        &mut host,
        w.lookups,
        Answer::NotYet(json!({"signal": "next"})),
    );
    let (ended, host) = run(engine, &w.module, &w.compiled.description, host, input);
    assert!(
        matches!(ended, Ended::Suspended(_)),
        "{}: {ended:?}",
        w.name
    );
    host
}

struct Resume {
    time: Duration,
    gets: usize,
    puts: usize,
}

/// Resume over `store`: pass N is answered, and pass N + 1 suspends.
fn resume(engine: &Engine, w: &Workload, input: &Value, store: &Host) -> Resume {
    let mut host = Host {
        store: store.store.clone(),
        ..Host::default()
    };
    if std::env::var_os("REPLAY_ONLY").is_some() {
        host.store.remove(b"_c".as_slice());
    }
    // Pass N: its lookup was recorded before it suspended, its wait now answers.
    host.script(
        "runtara.core/wait-for-signal",
        Answer::Value(json!({"k": 1})),
    );
    script_pass(
        &mut host,
        w.lookups,
        Answer::NotYet(json!({"signal": "next"})),
    );
    let start = Instant::now();
    let (ended, host) = run(engine, &w.module, &w.compiled.description, host, input);
    let time = start.elapsed();
    assert!(
        matches!(ended, Ended::Suspended(_)),
        "{}: {ended:?}",
        w.name
    );
    assert_eq!(
        host.calls.len(),
        w.effects_a_pass,
        "{}: replay called an effect",
        w.name
    );
    Resume {
        time,
        gets: host.gets,
        puts: host.puts,
    }
}

fn median(runs: usize, mut f: impl FnMut() -> Resume) -> Resume {
    let mut all: Vec<Resume> = (0..runs).map(|_| f()).collect();
    all.sort_by_key(|r| r.time);
    all.swap_remove(runs / 2)
}

fn ms(d: Duration) -> String {
    format!("{:.2} ms", d.as_secs_f64() * 1000.0)
}

/// What resuming after every pass costs up to `passes`, with the cost of one resume
/// taken as linear between the measured points.
fn cumulative(points: &[(usize, Duration)], passes: usize) -> Duration {
    let mut total = 0.0;
    for pair in points.windows(2) {
        let ((a, ta), (b, tb)) = (pair[0], pair[1]);
        if a >= passes {
            break;
        }
        let end = b.min(passes);
        let (ta, tb) = (ta.as_secs_f64(), tb.as_secs_f64());
        let t_end = ta + (tb - ta) * (end - a) as f64 / (b - a) as f64;
        total += (ta + t_end) / 2.0 * (end - a) as f64;
    }
    Duration::from_secs_f64(total)
}

fn main() {
    let engine = Engine::default();
    let workloads: Vec<Workload> = [
        ("one effect a pass", ONE, 1, false, false, false),
        ("three effects a pass", THREE, 3, true, false, false),
        (
            "two branches a pass, in waves",
            BRANCHES,
            2,
            true,
            false,
            true,
        ),
        (
            "one long branch, in waves",
            LONG_BRANCH,
            1,
            false,
            true,
            true,
        ),
    ]
    .into_iter()
    .map(
        |(name, program, effects_a_pass, lookups, lookup_once, waves)| {
            let declared = declarations_that_start(&["store/get-order"], &[], waves);
            let forms = TestForms::new(&declared);
            let compiled = compile_with(
                &format!("{HEADER}{program}"),
                &declared,
                &forms,
                durable_runtime_bytes(),
            )
            .unwrap_or_else(|e| panic!("{name}: {e}"));
            let module = Module::new(&engine, &compiled.module).expect("wasmtime compiles");
            Workload {
                name,
                effects_a_pass,
                lookups,
                lookup_once,
                compiled,
                module,
            }
        },
    )
    .collect();

    // Enough passes that the loop never ends here.
    let input = json!({"data": {"passes": 1_000_000}, "variables": {}, "run": {}});
    let mut curves = Vec::new();
    for w in &workloads {
        println!("## Resume at pass N: {}\n", w.name);
        println!("| N | Resume | Per recorded pass | `get`s | `put`s | Records in store |");
        println!("|---:|---:|---:|---:|---:|---:|");
        let mut points = Vec::new();
        for passes in PASSES {
            let store = recorded(&engine, w, &input, passes);
            let runs = if passes <= 5_000 { 11 } else { 5 };
            let r = median(runs, || resume(&engine, w, &input, &store));
            let per = match passes {
                0 => "-".to_string(),
                n => format!("{:.2} µs", r.time.as_secs_f64() * 1e6 / n as f64),
            };
            println!(
                "| {passes} | {} | {per} | {} | {} | {} |",
                ms(r.time),
                r.gets,
                r.puts,
                store.store.len()
            );
            points.push((passes, r.time));
        }
        println!();
        curves.push((w.name, points));
    }

    println!("## A run that suspends on every pass: all its resumes together\n");
    print!("| Passes |");
    for (name, _) in &curves {
        print!(" {name} |");
    }
    println!();
    println!("|---:|{}", "---:|".repeat(curves.len()));
    for passes in [1_000, 10_000, 25_000, 40_000] {
        print!("| {passes} |");
        for (_, points) in &curves {
            let t = cumulative(points, passes);
            print!(" {:.1} s |", t.as_secs_f64());
        }
        println!();
    }
}
