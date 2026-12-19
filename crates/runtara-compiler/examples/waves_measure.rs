// Copyright (C) 2026 SyncMyOrders Sp. z o.o.
// SPDX-License-Identifier: AGPL-3.0-or-later
//! What running parallel branches in waves costs as a branch's chain of calls grows.
//!
//! ```sh
//! cargo run --release -p runtara-compiler --example waves_measure
//! ```
//!
//! Two branches, each a loop of `k` calls where each call waits for the one before. Where
//! the effects can be started, the branches run in waves: each wave takes every branch on
//! from where it stopped in the wave before, as far as a call no answer is known for, and
//! starts it; an ordered run follows. Where they cannot, each branch runs in its turn and
//! calls its effects one after another. No plug: one run, nothing recorded.
//!
//! Before a branch kept where it stopped, each wave ran it again from its start, and a
//! branch of `k` calls cost `k` runs of it (`docs/restore-plan.md`).

#[path = "../tests/common/mod.rs"]
mod common;

use std::time::{Duration, Instant};

use common::runtime_bytes;
use runtara_compiler::workflow::{Compiled, compile_with};
use runtara_test_host::forms::TestForms;
use runtara_test_host::{Answer, Ended, Host, declarations_that_start, run};
use serde_json::json;
use wasmtime::{Engine, Module};

const SOURCE: &str = "(ns measure (:require [svc :as svc]))
(def config {:name \"Measure\"})
(defn run [data]
  (let [left  (future (loop [i 0 x 0]
                        (if (< i (:k data)) (recur (inc i) (+ x (:v (svc/a {:n i})))) x)))
        right (future (loop [i 0 x 0]
                        (if (< i (:k data)) (recur (inc i) (+ x (:v (svc/b {:n i})))) x)))]
    (+ @left @right)))";

fn compiled(start: bool) -> Compiled {
    let declared = declarations_that_start(&["svc/a", "svc/b"], &[], start);
    let forms = TestForms::new(&declared);
    compile_with(SOURCE, &declared, &forms, runtime_bytes()).expect("compiles")
}

fn once(engine: &Engine, module: &Module, compiled: &Compiled, k: usize) -> (Duration, usize) {
    let mut host = Host::default();
    for _ in 0..k {
        host.script("svc/a", Answer::Value(json!({"v": 1})));
        host.script("svc/b", Answer::Value(json!({"v": 1})));
    }
    let input = json!({"data": {"k": k}, "variables": {}, "run": {}});
    let start = Instant::now();
    let (ended, host) = run(engine, module, &compiled.description, host, &input);
    let time = start.elapsed();
    assert_eq!(ended, Ended::Value(json!(2 * k)));
    let waits = host.events.iter().filter(|e| e.starts_with("wait")).count();
    (time, waits)
}

fn main() {
    let engine = Engine::default();
    let ways = [("calls in turn", false), ("calls started, in waves", true)];
    println!("| Way | Module |");
    println!("|---|---:|");
    let ways: Vec<_> = ways
        .into_iter()
        .map(|(name, start)| {
            let compiled = compiled(start);
            println!("| {name} | {} bytes |", compiled.module.len());
            let module = Module::new(&engine, &compiled.module).expect("wasmtime compiles");
            (name, compiled, module)
        })
        .collect();
    println!();
    println!("| k | Way | Run | Per call | Waves |");
    println!("|---:|---|---:|---:|---:|");
    for k in [1, 10, 100, 250, 500, 1000] {
        for (name, compiled, module) in &ways {
            let mut runs: Vec<_> = (0..5).map(|_| once(&engine, module, compiled, k)).collect();
            runs.sort();
            let (time, waits) = runs[2];
            println!(
                "| {k} | {name} | {:.2} ms | {:.2} µs | {waits} |",
                time.as_secs_f64() * 1e3,
                time.as_secs_f64() * 1e6 / (2 * k) as f64
            );
        }
    }
}
