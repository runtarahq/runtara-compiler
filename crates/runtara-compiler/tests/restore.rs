// Copyright (C) 2026 SyncMyOrders Sp. z o.o.
// SPDX-License-Identifier: AGPL-3.0-or-later
//! Resuming from a capture: a run that suspends is run again over the durable plug's store,
//! and goes straight down to where its last kept capture was taken, replaying only what was
//! recorded after it.
//!
//! Every program here is run to its end three ways over the fake host, and must end the
//! same way and call the same effects in the same order each time:
//!
//! - with a store that keeps no capture: every resume replays from the start, as before
//!   captures were restored;
//! - with a store that keeps every capture;
//! - with a store that keeps one capture in three, so that a resume restores an older one
//!   and replays what came after it.
//!
//! and again with a host that crashes partway through runs. A store that keeps captures
//! must be read less than one that keeps none.

mod common;

use common::durable_runtime_bytes;
use proptest::prelude::*;
use runtara_compiler::workflow::{Compiled, compile_with};
use runtara_test_host::forms::TestForms;
use runtara_test_host::{Answer, Call, Ended, Host, declarations, run};
use serde_json::{Value, json};
use wasmtime::{Engine, Module};

const HEADER: &str = "(ns case (:require [runtara.core :as wf] [store :as store] \
                      [echo :as echo]))\n(def config {:name \"Case\"})\n";

const CAPTURE: &[u8] = b"_c";

/// A program compiled, and its module ready to run.
struct Ready {
    compiled: Compiled,
    engine: Engine,
    module: Module,
}

fn ready(program: &str) -> Ready {
    let compiled = compile(program);
    let engine = Engine::default();
    let module = Module::new(&engine, &compiled.module).unwrap();
    Ready {
        compiled,
        engine,
        module,
    }
}

fn compile(program: &str) -> Compiled {
    let declared = declarations(&["store/get-order", "echo/e"], &[]);
    let forms = TestForms::new(&declared);
    compile_with(
        &format!("{HEADER}{program}"),
        &declared,
        &forms,
        durable_runtime_bytes(),
    )
    .unwrap_or_else(|e| panic!("{e}\n{program}"))
}

/// Which captures the store keeps.
#[derive(Debug, Clone, Copy, PartialEq)]
enum Keeps {
    None,
    Every,
    /// One in this many: the others are not kept, and the one kept before stays.
    OneIn(usize),
}

/// How a program ended, driven to its end.
#[derive(Debug)]
struct Driven {
    ended: Ended,
    calls: Vec<Call>,
    gets: usize,
    runs: usize,
}

/// Run `program` until it ends: again after each suspension, and after each crash where
/// `crash_after` is a number of calls a run may answer before its host crashes.
fn drive(
    ready: &Ready,
    data: &Value,
    script: &[(&str, Answer)],
    keeps: Keeps,
    crash_after: Option<usize>,
) -> Driven {
    let Ready {
        compiled,
        engine,
        module,
    } = ready;
    let mut host = Host::default();
    for (effect, answer) in script {
        host.script(effect, answer.clone());
    }
    let input = json!({"data": data, "variables": {}, "run": {}});
    let (mut suspensions, mut runs, mut crashes) = (0, 0, 0);
    loop {
        runs += 1;
        assert!(runs < 5_000, "the program does not end");
        let kept = host.store.get(CAPTURE).cloned();
        host.crash_at = crash_after.map(|n| host.calls.len() + n);
        let (ended, after) = run(engine, module, &compiled.description, host, &input);
        host = after;
        if host.crashed {
            crashes += 1;
            assert!(crashes < 5_000, "the program crashes without end");
            continue;
        }
        let Ended::Suspended(_) = ended else {
            return Driven {
                ended,
                calls: host.calls,
                gets: host.gets,
                runs,
            };
        };
        suspensions += 1;
        let keep = match keeps {
            Keeps::None => false,
            Keeps::Every => true,
            Keeps::OneIn(n) => suspensions % n == 0,
        };
        if !keep {
            match kept {
                Some(kept) => host.store.insert(CAPTURE.to_vec(), kept),
                None => host.store.remove(CAPTURE),
            };
        }
    }
}

/// Drive `program` every way, check each ends as the replay does, and give the replay's and
/// the restored runs' reads.
fn every_way(program: &str, data: Value, script: &[(&str, Answer)]) -> (Driven, Driven) {
    let compiled = ready(program);
    let replayed = drive(&compiled, &data, script, Keeps::None, None);
    assert!(
        !matches!(replayed.ended, Ended::Aborted(_)),
        "{program}\n{:?}",
        replayed.ended
    );
    let restored = drive(&compiled, &data, script, Keeps::Every, None);
    for (way, driven) in [
        ("every capture kept", &restored),
        (
            "one capture in three kept",
            &drive(&compiled, &data, script, Keeps::OneIn(3), None),
        ),
        (
            "every capture kept, crashing",
            &drive(&compiled, &data, script, Keeps::Every, Some(2)),
        ),
        (
            "one capture in two kept, crashing",
            &drive(&compiled, &data, script, Keeps::OneIn(2), Some(1)),
        ),
    ] {
        assert_eq!(driven.ended, replayed.ended, "{way}: {program}");
        assert_eq!(driven.calls, replayed.calls, "{way}: {program}");
    }
    (replayed, restored)
}

/// Each answer of `effect` comes after a "not yet": the program suspends at every call.
fn suspending(
    effect: &'static str,
    answers: impl IntoIterator<Item = Value>,
) -> Vec<(&'static str, Answer)> {
    answers
        .into_iter()
        .flat_map(|value| {
            [
                (effect, Answer::NotYet(json!("later"))),
                (effect, Answer::Value(value)),
            ]
        })
        .collect()
}

/// A program that suspends often reads the store less where captures are kept.
fn reads_less(replayed: &Driven, restored: &Driven) {
    assert!(
        restored.gets < replayed.gets,
        "restored {} reads, replayed {}",
        restored.gets,
        replayed.gets
    );
}

#[test]
fn a_let_resumes_after_its_bindings() {
    let (replayed, restored) = every_way(
        "(defn run [data]
           (let [first  (store/get-order {:id 1})
                 second (store/get-order {:id 2})
                 [a b]  [(:total first) (:total second)]
                 [x y]  [(+ a b) (:k data)]
                 third  (store/get-order {:id 3})
                 fourth (store/get-order {:id 4})]
             [a b x y (:total third) (:total fourth)]))",
        json!({"k": "kept"}),
        &suspending("store/get-order", (1..=4).map(|n| json!({"total": n * 10}))),
    );
    assert_eq!(
        replayed.ended,
        Ended::Value(json!([10, 20, 30, "kept", 30, 40]))
    );
    reads_less(&replayed, &restored);
}

#[test]
fn a_loop_resumes_on_the_pass_it_was_on() {
    let (replayed, restored) = every_way(
        "(defn run [data]
           (loop [n 0 total 10 seen []]
             (if (< n 12)
               (let [message (wf/wait-for-signal)]
                 (recur (inc n) (+ total (:k message)) (conj seen n)))
               [total seen])))",
        json!({}),
        &suspending(
            "runtara.core/wait-for-signal",
            (0..12).map(|k| json!({"k": k})),
        ),
    );
    assert_eq!(
        replayed.ended,
        Ended::Value(json!([76, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]]))
    );
    reads_less(&replayed, &restored);
}

#[test]
fn nested_loops_resume_on_both_passes() {
    let (replayed, restored) = every_way(
        "(defn run [data]
           (loop [i 0 out []]
             (if (< i 3)
               (recur (inc i)
                      (conj out ^{:id \"inner\"} (loop [j 0 sum 0]
                                  (if (< j 3)
                                    (recur (inc j) (+ sum (* i (:k ^{:id \"signal\"} (wf/wait-for-signal)))))
                                    sum))))
               out)))",
        json!({}),
        &suspending("runtara.core/wait-for-signal", (1..=9).map(|k| json!({"k": k}))),
    );
    assert_eq!(replayed.ended, Ended::Value(json!([0, 15, 48])));
    // Nine short passes: a resume reads about as much restored as replayed, the capture
    // and the steps around its site against the few steps before it.
    assert!(
        restored.gets <= replayed.gets + 9 * 2,
        "{} {}",
        restored.gets,
        replayed.gets
    );
}

#[test]
fn a_mapping_form_resumes_at_its_item_with_its_results_so_far() {
    let (replayed, restored) = every_way(
        "(defn run [data]
           (mapv (fn [id] (+ id (:total (store/get-order {:id id})))) (:ids data)))",
        json!({"ids": [1, 2, 3, 4, 5, 6]}),
        &suspending(
            "store/get-order",
            (1..=6).map(|n| json!({"total": n * 100})),
        ),
    );
    assert_eq!(
        replayed.ended,
        Ended::Value(json!([101, 202, 303, 404, 505, 606]))
    );
    reads_less(&replayed, &restored);
}

#[test]
fn a_mapping_form_inside_a_loop_resumes_at_both() {
    let (replayed, _) = every_way(
        "(defn run [data]
           (loop [round 0 out []]
             (if (< round 2)
               (recur (inc round)
                      (conj out (mapv (fn [x] (* x (:k (wf/wait-for-signal)))) [1 2 3])))
               out)))",
        json!({}),
        &suspending(
            "runtara.core/wait-for-signal",
            (1..=6).map(|k| json!({"k": k})),
        ),
    );
    assert_eq!(
        replayed.ended,
        Ended::Value(json!([[1, 4, 9], [4, 10, 18]]))
    );
}

#[test]
fn a_handler_resumes_with_the_error_it_caught() {
    let mut script = vec![(
        "store/get-order",
        Answer::Error(json!({"code": "GONE", "id": 1})),
    )];
    script.extend(suspending(
        "runtara.core/wait-for-signal",
        [json!({"k": 1}), json!({"k": 2})],
    ));
    let (replayed, _) = every_way(
        "(defn run [data]
           (try
             (fn [] (store/get-order {:id 1}))
             (fn [e]
               (let [a (wf/wait-for-signal)
                     b (wf/wait-for-signal)]
                 [(:code e) (:id e) (:k a) (:k b)]))))",
        json!({}),
        &script,
    );
    assert_eq!(replayed.ended, Ended::Value(json!(["GONE", 1, 1, 2])));
}

#[test]
fn a_body_under_a_handler_resumes_inside_it_and_its_failure_is_still_caught() {
    let mut script = suspending("runtara.core/wait-for-signal", [json!({"k": 1})]);
    script.push(("store/get-order", Answer::NotYet(json!("later"))));
    script.push(("store/get-order", Answer::Error(json!({"code": "GONE"}))));
    let (replayed, _) = every_way(
        "(defn run [data]
           (try
             (fn [] (let [a (wf/wait-for-signal)
                          o (store/get-order {:id (:k a)})]
                      [a o]))
             (fn [e] (str \"caught \" (:code e)))))",
        json!({}),
        &script,
    );
    assert_eq!(replayed.ended, Ended::Value(json!("caught GONE")));
}

#[test]
fn a_deadline_is_entered_again_on_the_way_down() {
    let mut script = vec![("runtara.core/now", Answer::Value(json!(500)))];
    script.extend(suspending(
        "runtara.core/wait-for-signal",
        (0..4).map(|k| json!({"k": k})),
    ));
    let (replayed, _) = every_way(
        "(defn run [data]
           ^{:timeout-ms 1000} (loop [n 0 acc 0]
             (if (< n 4)
               (recur (inc n) (+ acc (:k (wf/wait-for-signal))))
               acc)))",
        json!({}),
        &script,
    );
    assert_eq!(replayed.ended, Ended::Value(json!(6)));
}

#[test]
fn an_effect_among_arguments_resumes_with_the_arguments_before_it() {
    let (replayed, _) = every_way(
        "(defn run [data]
           (str (:name data) \"-\" (:tag ^{:id \"one\"} (store/get-order {:id 1})) \"-\"
                (:tag ^{:id \"two\"} (store/get-order {:id 2}))))",
        json!({"name": "order"}),
        &suspending(
            "store/get-order",
            [json!({"tag": "a"}), json!({"tag": "b"})],
        ),
    );
    assert_eq!(replayed.ended, Ended::Value(json!("order-a-b")));
}

#[test]
fn a_held_failure_is_restored_as_one_failure() {
    let (replayed, _) = every_way(
        "(defn run [data]
           (let [f (future (fail {:code \"UNPAID\"}))]
             (let [_ ^{:id \"one\"} (wf/wait-for-signal)
                   _ ^{:id \"two\"} (wf/wait-for-signal)]
               [(try (fn [] @f) (fn [e] (:code e)))
                (try (fn [] @f) (fn [e] (:code e)))])))",
        json!({}),
        &suspending("runtara.core/wait-for-signal", [json!({}), json!({})]),
    );
    assert_eq!(replayed.ended, Ended::Value(json!(["UNPAID", "UNPAID"])));
}

#[test]
fn a_run_inside_a_parallel_form_resumes_from_the_capture_before_it() {
    let mut script = suspending(
        "runtara.core/wait-for-signal",
        [json!({"k": 1}), json!({"k": 2})],
    );
    // The futures' calls may come in either order: both are answered alike.
    script.extend(suspending(
        "store/get-order",
        [json!({"total": 3}), json!({"total": 3})],
    ));
    let (replayed, _) = every_way(
        "(defn run [data]
           (let [a (wf/wait-for-signal)
                 b (wf/wait-for-signal)
                 f (future (store/get-order {:id 1}))
                 g (future (store/get-order {:id 2}))]
             [(:k a) (:k b) (:total @f) (:total @g)]))",
        json!({}),
        &script,
    );
    assert_eq!(replayed.ended, Ended::Value(json!([1, 2, 3, 3])));
}

#[test]
fn a_long_loop_resumes_in_constant_reads() {
    let compiled = ready(
        "(defn run [data]
           (loop [n 0 acc 0]
             (if (< n 200)
               (recur (inc n) (+ acc (:k (wf/wait-for-signal))))
               acc)))",
    );
    let script = suspending(
        "runtara.core/wait-for-signal",
        (0..200).map(|k| json!({"k": k})),
    );
    let replayed = drive(&compiled, &json!({}), &script, Keeps::None, None);
    let restored = drive(&compiled, &json!({}), &script, Keeps::Every, None);
    assert_eq!(restored.ended, Ended::Value(json!(19900)));
    assert_eq!(restored.ended, replayed.ended);
    assert_eq!(restored.runs, 201);
    // Replayed, the resumes read every pass recorded before: some 200 * 201 / 2. Restored,
    // each reads a handful whatever came before.
    assert!(replayed.gets > 20_000, "{}", replayed.gets);
    assert!(restored.gets < 201 * 12, "{}", restored.gets);
}

/// A program whose capture, taken inside step `sum`, the store keeps after the step has
/// ended, while it drops what was recorded inside the step.
const STALE: &str = "(defn run [data]
  (let [total ^{:id \"sum\"} (loop [n 0 acc 0]
                               (if (< n 2)
                                 (recur (inc n) (+ acc (:k (wf/wait-for-signal))))
                                 acc))
        after (wf/wait-for-signal)]
    [total (:k after)]))";

#[test]
fn a_capture_inside_a_step_that_has_ended_is_not_resumed_from() {
    let compiled = compile(STALE);
    let engine = Engine::default();
    let module = Module::new(&engine, &compiled.module).unwrap();
    let mut host = Host::default();
    for (effect, answer) in suspending(
        "runtara.core/wait-for-signal",
        [json!({"k": 1}), json!({"k": 2}), json!({"k": 30})],
    ) {
        host.script(effect, answer);
    }
    let input = json!({"data": {}, "variables": {}, "run": {}});
    // Suspended inside `sum` on its first pass, then on its second: the capture is taken
    // there.
    for _ in 0..2 {
        let (ended, after) = run(&engine, &module, &compiled.description, host, &input);
        assert!(matches!(ended, Ended::Suspended(_)), "{ended:?}");
        host = after;
    }
    let inside = host.store.get(CAPTURE).cloned().unwrap();
    // `sum` ends and the program suspends after it; the store keeps the capture before.
    let (ended, mut host) = run(&engine, &module, &compiled.description, host, &input);
    assert!(matches!(ended, Ended::Suspended(_)), "{ended:?}");
    assert!(
        host.store.contains_key(b"sum".as_slice()),
        "the step has ended"
    );
    host.store.insert(CAPTURE.to_vec(), inside);
    // And drops what was recorded inside `sum`, which its own record stands for now.
    for prefix in runtara_durable_keys::inside("sum") {
        host.store
            .retain(|key, _| !prefix.contains(std::str::from_utf8(key).unwrap()));
    }
    let calls = host.calls.len();
    let (ended, host) = run(&engine, &module, &compiled.description, host, &input);
    // Restored inside `sum`, the run would ask for its signals again, which nobody sends:
    // it replays from the start instead, `sum` from its record.
    assert_eq!(ended, Ended::Value(json!([3, 30])));
    assert_eq!(host.calls.len(), calls + 1);
}

#[test]
fn a_capture_of_another_build_is_not_resumed_from() {
    let before = compile(
        "(defn run [data]
           (let [a (wf/wait-for-signal) b (wf/wait-for-signal)] [(:k a) (:k b)]))",
    );
    let after = compile(
        "(defn run [data]
           (let [a (wf/wait-for-signal) b (wf/wait-for-signal)] [(:k b) (:k a) :new]))",
    );
    assert_ne!(before.description.build, after.description.build);
    let engine = Engine::default();
    let mut host = Host::default();
    for (effect, answer) in suspending(
        "runtara.core/wait-for-signal",
        [json!({"k": 1}), json!({"k": 2})],
    ) {
        host.script(effect, answer);
    }
    let input = json!({"data": {}, "variables": {}, "run": {}});
    let module = Module::new(&engine, &before.module).unwrap();
    for _ in 0..2 {
        let (ended, after) = run(&engine, &module, &before.description, host, &input);
        assert!(matches!(ended, Ended::Suspended(_)), "{ended:?}");
        host = after;
    }
    assert!(host.store.contains_key(CAPTURE));
    // The new version replays the old one's records from the start, and goes on.
    let module = Module::new(&engine, &after.module).unwrap();
    let (ended, host) = run(&engine, &module, &after.description, host, &input);
    assert_eq!(ended, Ended::Value(json!([2, 1, "new"])));
    assert_eq!(host.calls.len(), 2, "no signal was asked for twice");
}

/// A program that suspends three times, compiled once.
fn three_signals() -> &'static Ready {
    static READY: std::sync::OnceLock<Ready> = std::sync::OnceLock::new();
    READY.get_or_init(|| {
        ready(
            "(defn run [data]
               (loop [n 0 acc []]
                 (if (< n 3)
                   (recur (inc n) (conj acc (:k (wf/wait-for-signal))))
                   acc)))",
        )
    })
}

/// [`three_signals`] and the store after its second suspension.
fn suspended_twice() -> (&'static Ready, Host) {
    let ready = three_signals();
    let Ready {
        compiled,
        engine,
        module,
    } = ready;
    let mut host = Host::default();
    for (effect, answer) in suspending(
        "runtara.core/wait-for-signal",
        [json!({"k": "a"}), json!({"k": "b"}), json!({"k": "c"})],
    ) {
        host.script(effect, answer);
    }
    let input = json!({"data": {}, "variables": {}, "run": {}});
    for _ in 0..2 {
        let (ended, after) = run(engine, module, &compiled.description, host, &input);
        assert!(matches!(ended, Ended::Suspended(_)), "{ended:?}");
        host = after;
    }
    (ready, host)
}

/// Run what [`suspended_twice`] left to its end.
fn finish(ready: &Ready, mut host: Host) -> Ended {
    let Ready {
        compiled,
        engine,
        module,
    } = ready;
    let input = json!({"data": {}, "variables": {}, "run": {}});
    for _ in 0..4 {
        let (ended, after) = run(engine, module, &compiled.description, host, &input);
        if !matches!(ended, Ended::Suspended(_)) {
            return ended;
        }
        host = after;
    }
    panic!("the program does not end");
}

proptest! {
    #![proptest_config(ProptestConfig { cases: 64, failure_persistence: None, ..ProptestConfig::default() })]

    /// Whatever bytes are kept under `_c`, the run ends as a replay does: a capture that
    /// cannot be read is not resumed from.
    #[test]
    fn a_capture_that_cannot_be_read_is_replayed(bytes in prop::collection::vec(any::<u8>(), 0..64)) {
        let (compiled, mut host) = suspended_twice();
        host.store.insert(CAPTURE.to_vec(), bytes);
        prop_assert_eq!(finish(compiled, host), Ended::Value(json!(["a", "b", "c"])));
    }

    /// A capture cut short, or with its JSON mangled, is not resumed from either.
    #[test]
    fn a_damaged_capture_is_replayed(cut in 0usize..400, flip in 0usize..400, to in any::<u8>()) {
        let (compiled, mut host) = suspended_twice();
        let mut kept = host.store.get(CAPTURE).cloned().unwrap();
        let header = 4 + "capture".len();
        // Damage the JSON, not the envelope: a byte of it changed, then the rest cut off.
        let at = header + flip % (kept.len() - header);
        let changed = kept[at] != to;
        kept[at] = to;
        kept.truncate(header + cut.min(kept.len() - header));
        host.store.insert(CAPTURE.to_vec(), kept);
        let ended = finish(compiled, host);
        // A change that leaves the JSON a capture of this build at a site of the program
        // can only change a value it holds, a number in it: the run then ends otherwise, or
        // aborts where the program takes other than it holds. It never ends in a trap.
        if !changed {
            prop_assert_eq!(ended, Ended::Value(json!(["a", "b", "c"])));
        }
    }
}

/// The name of a step whose body is `body`, where it is one: where the body calls an effect.
fn step(body: &str) -> &'static str {
    if body.contains("ID") { "^{:id ID}" } else { "" }
}

/// A program the fuzz below writes: effects that suspend and effects that do not, inside
/// lets, loops, mapping forms, handlers, branches and failures, nested.
fn program() -> impl Strategy<Value = String> {
    let leaf = prop_oneof![
        (0i64..9).prop_map(|n| n.to_string()),
        Just("(:k ^{:id ID} (wf/wait-for-signal))".to_string()),
        (0i64..9).prop_map(|n| format!("(:n (:echo ^{{:id ID}} (echo/e {{:n {n}}})))")),
        (0i64..9).prop_map(|n| format!("(:total ^{{:id ID}} (store/get-order {{:id {n}}}))")),
    ];
    leaf.prop_recursive(4, 24, 3, |inner| {
        prop_oneof![
            (inner.clone(), inner.clone()).prop_map(|(a, b)| format!("(+ {a} {b})")),
            (inner.clone(), inner.clone(), inner.clone())
                .prop_map(|(a, b, c)| format!("(let [a {a} b {b}] (+ a b {c}))")),
            // A loop or a mapping form that calls an effect is a step, and is named.
            (0i64..3, inner.clone()).prop_map(|(m, e)| format!(
                "{} (loop [i 0 acc 0] (if (< i {m}) (recur (inc i) (+ acc i {e})) acc))",
                step(&e)
            )),
            inner
                .clone()
                .prop_map(|e| format!("(reduce + 0 {} (mapv (fn [x] (+ x {e})) [1 2]))", step(&e))),
            (inner.clone(), inner.clone())
                .prop_map(|(a, b)| format!("(try (fn [] {a}) (fn [e] {b}))")),
            (inner.clone(), inner.clone(), inner.clone())
                .prop_map(|(c, a, b)| format!("(if (odd? {c}) {a} {b})")),
            inner.prop_map(|e| format!("(let [v {e}] (if (> v 12) (fail {{:code \"BIG\"}}) v))")),
        ]
    })
    .prop_map(|body| {
        // Every step a name of its own.
        let mut named = String::new();
        for (n, part) in body.split("ID").enumerate() {
            if n > 0 {
                named.push_str(&format!("\"s{n}\""));
            }
            named.push_str(part);
        }
        named
    })
}

/// What the effects answer, in the order they are called: a signal or an order may come
/// after a "not yet", and an order may fail.
fn script() -> impl Strategy<Value = Vec<(&'static str, Answer)>> {
    let signal = (any::<bool>(), 0i64..5).prop_map(|(wait, k)| {
        let mut answers = Vec::new();
        if wait {
            answers.push((
                "runtara.core/wait-for-signal",
                Answer::NotYet(json!("later")),
            ));
        }
        answers.push((
            "runtara.core/wait-for-signal",
            Answer::Value(json!({"k": k})),
        ));
        answers
    });
    let order = (0u8..4, 0i64..5).prop_map(|(how, total)| {
        let mut answers = Vec::new();
        if how == 0 {
            answers.push(("store/get-order", Answer::NotYet(json!("later"))));
        }
        answers.push((
            "store/get-order",
            if how == 3 {
                Answer::Error(json!({"code": "GONE"}))
            } else {
                Answer::Value(json!({"total": total}))
            },
        ));
        answers
    });
    (
        prop::collection::vec(signal, 40),
        prop::collection::vec(order, 40),
    )
        .prop_map(|(signals, orders)| signals.into_iter().chain(orders).flatten().collect())
}

proptest! {
    #![proptest_config(ProptestConfig { cases: 96, failure_persistence: None, ..ProptestConfig::default() })]

    /// Restored from every capture, from one in three, and crashing as it goes, a program
    /// ends as its replay does and calls the same effects in the same order.
    #[test]
    fn a_restored_run_ends_as_its_replay_does(body in program(), script in script()) {
        let program = format!("(defn run [data] {body})");
        let compiled = ready(&program);
        let data = json!({});
        let replayed = drive(&compiled, &data, &script, Keeps::None, None);
        prop_assert!(!matches!(replayed.ended, Ended::Aborted(_)), "{:?}", replayed.ended);
        for (keeps, crash_after) in [
            (Keeps::Every, None),
            (Keeps::OneIn(3), None),
            (Keeps::Every, Some(1)),
        ] {
            let driven = drive(&compiled, &data, &script, keeps, crash_after);
            prop_assert_eq!(&driven.ended, &replayed.ended, "{:?} {:?}: {}", keeps, crash_after, program);
            prop_assert_eq!(&driven.calls, &replayed.calls, "{:?} {:?}: {}", keeps, crash_after, program);
        }
    }
}
