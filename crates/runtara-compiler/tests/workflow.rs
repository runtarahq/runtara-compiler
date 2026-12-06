// Copyright (C) 2026 SyncMyOrders Sp. z o.o.
// SPDX-License-Identifier: AGPL-3.0-or-later
//! A workflow compiled and run over the fake host: the module, its description, and what the
//! effect cases do not say.

mod common;

use common::{durable_runtime_bytes, runtime_bytes};
use runtara_compiler::workflow::{
    CompileError, Compiled, compile, compile_kernel, compile_kernel_carrying, compile_with,
};
use runtara_lisp::EffectName;
use runtara_lisp_forms::{EffectCall, GExpr, Handler, LowerError, Step};
use runtara_test_host::forms::TestForms;
use runtara_test_host::{Answer, Ended, Host, declarations, run};
use serde_json::{Value, json};
use wasmtime::{Engine, Module};

const SOURCE: &str = r#"
(ns orders.total
  (:require [runtara.core :as wf]
            [store :as store]))

(def config {:name "Order total"})

(defn run [data]
  (let [order (store/get-order {:id (:id data)} {:timeout-ms 500})
        _     (wf/log :info (str "order " (:id order)))]
    {:total (reduce + 0 (mapv (fn [l] (* (:qty l) (:price l))) (:lines order)))}))
"#;

fn compiled(source: &str, runtime: &[u8]) -> Compiled {
    let effects = declarations(&["store/get-order"], &[("store/get-order", "id")]);
    let compiled = compile(source, &effects, runtime).unwrap_or_else(|e| panic!("{e}"));
    wasmparser::Validator::new()
        .validate_all(&compiled.module)
        .unwrap_or_else(|e| panic!("the compiled module is not valid: {e}"));
    compiled
}

fn order() -> Value {
    json!({"id": "o1", "lines": [{"qty": 2, "price": 5}, {"qty": 1, "price": 3}]})
}

fn run_once(compiled: &Compiled, host: Host, data: Value) -> (Ended, Host) {
    let engine = Engine::default();
    let module = Module::new(&engine, &compiled.module).expect("wasmtime compiles the module");
    run(
        &engine,
        &module,
        &compiled.description,
        host,
        &json!({"data": data}),
    )
}

#[test]
fn a_workflow_runs_with_no_plug() {
    let compiled = compiled(SOURCE, runtime_bytes());
    let mut host = Host::default();
    host.script("store/get-order", Answer::Value(order()));
    let (ended, host) = run_once(&compiled, host, json!({"id": "o1"}));
    assert_eq!(ended, Ended::Value(json!({"total": 13})));
    let calls: Vec<(&str, &Value)> = host
        .calls
        .iter()
        .map(|c| (c.effect.as_str(), &c.arguments))
        .collect();
    assert_eq!(
        calls,
        [
            (
                "store/get-order",
                &json!({"input": {"id": "o1"}, "options": {"timeout-ms": 500}})
            ),
            (
                "runtara.core/log",
                &json!({"input": {"level": "info", "message": "order o1"}})
            ),
        ]
    );
    assert_eq!((host.gets, host.puts), (0, 0));
}

#[test]
fn the_description_names_steps_sites_and_imports() {
    let plain = compiled(SOURCE, runtime_bytes()).description;
    let durable = compiled(SOURCE, durable_runtime_bytes()).description;
    assert!(!plain.has_plug);
    assert!(durable.has_plug);
    assert_eq!(
        plain.to_json(),
        json!({
            "steps": [
                {"stepId": "order", "kind": "store/get-order", "name": null, "path": [],
                 "parent": null, "named": true, "continuationOf": null},
                {"stepId": "call-1", "kind": "Log", "name": null, "path": [], "parent": null,
                 "named": false, "continuationOf": null},
            ],
            "sites": [
                {"effect": "store/get-order", "group": 0,
                 "required": [{"name": "id", "type": "any"}]},
                {"effect": "runtara.core/log", "group": 1, "required": []},
            ],
            "imports": [
                {"module": "effects", "name": "store/get-order", "effect": "store/get-order",
                 "role": "call"},
                {"module": "effects", "name": "runtara.core/log", "effect": "runtara.core/log",
                 "role": "call"},
            ],
            "hasPlug": false,
            "fingerprint": plain.fingerprint,
        })
    );
    // The durable module imports its store ahead of the effects, and nothing else differs
    // but the fingerprint, which the runtime module is part of.
    let names: Vec<(&str, &str)> = durable
        .imports
        .iter()
        .map(|i| (i.module.as_str(), i.name.as_str()))
        .collect();
    assert_eq!(names[..2], [("durable", "get"), ("durable", "put")]);
    assert_eq!(durable.imports[2..], plain.imports[..]);
    assert_eq!(
        (&durable.steps, &durable.sites),
        (&plain.steps, &plain.sites)
    );
    assert_ne!(durable.fingerprint, plain.fingerprint);
    assert_eq!(plain.fingerprint.len(), 64);
    assert_eq!(
        plain.fingerprint,
        compiled(SOURCE, runtime_bytes()).description.fingerprint
    );

    // What the module imports is what the description says, in the same order.
    let engine = Engine::default();
    let module = Module::new(&engine, &compiled(SOURCE, durable_runtime_bytes()).module).unwrap();
    let imported: Vec<(String, String)> = module
        .imports()
        .map(|i| (i.module().to_string(), i.name().to_string()))
        .collect();
    let described: Vec<(String, String)> = durable
        .imports
        .iter()
        .map(|i| (i.module.clone(), i.name.clone()))
        .collect();
    assert_eq!(imported, described);
    let exports: Vec<&str> = module.exports().map(|e| e.name()).collect();
    assert_eq!(exports, ["memory", "alloc", "run"]);
}

/// Steps inside a mapping form and a loop, and steps in futures.
const NESTED: &str = r#"
(ns orders.each
  (:require [runtara.core :as wf]
            [store :as store]))

(defn run [data]
  (let [head (store/get-order {:id 0})
        both (let [a (future (store/get-order {:id 1}))
                   b (future (store/get-order {:id 2}))]
               {:a @a :b @b})
        rows (mapv (fn [id]
                     (let [order (store/get-order {:id id})]
                       (loop [n 0]
                         (if (< n 1)
                           (do (wf/log :info "again") (recur (inc n)))
                           order))))
                   (:ids data))]
    {:rows rows}))
"#;

/// A step says what each entry of its path counts: the step around the loop, the mapping
/// form or the futures that number it.
#[test]
fn a_step_knows_which_step_each_entry_of_its_path_is_counted_in() {
    let description = compiled(NESTED, durable_runtime_bytes()).description;
    let at = |id: &str| {
        description
            .steps
            .iter()
            .position(|step| step.step_id == id)
            .unwrap_or_else(|| panic!("no step `{id}` in {:?}", description.steps)) as u32
    };
    let path = |id: &str| description.steps[at(id) as usize].path.clone();
    assert_eq!(path("head"), []);
    // The futures are at the root, with no step around them.
    assert_eq!(path("a"), [None]);
    assert_eq!(path("b"), [None]);
    assert_eq!(path("rows"), []);
    assert_eq!(path("order"), [Some(at("rows"))]);
    let looped = description
        .steps
        .iter()
        .find(|step| step.kind == "Loop")
        .expect("the loop is a step");
    assert_eq!(looped.path, [Some(at("rows"))]);
    let log = description
        .steps
        .iter()
        .find(|step| step.kind == "Log")
        .expect("the log is a step");
    assert_eq!(log.path, [Some(at("rows")), Some(at(&looped.step_id))]);
    assert_eq!(
        description.to_json()["steps"][at("order") as usize]["path"],
        json!([at("rows")])
    );

    // A step also says which step it is directly inside, whether or not that step counts
    // anything: a step later in the program has a greater place in the table, and the steps
    // around a step have lesser ones.
    let parent = |id: &str| description.steps[at(id) as usize].parent;
    assert_eq!(parent("head"), None);
    assert_eq!(parent("a"), None);
    assert_eq!(parent("rows"), None);
    assert_eq!(parent("order"), Some(at("rows")));
    assert_eq!(looped.parent, Some(at("rows")));
    assert_eq!(log.parent, Some(at(&looped.step_id)));
    assert!(at("rows") < at("order") && at("order") < at(&looped.step_id));
    assert_eq!(
        description.to_json()["steps"][at("order") as usize]["parent"],
        json!(at("rows"))
    );
}

/// Each record is under the steps around it, each with its pass: a durability key.
#[test]
fn a_durable_run_keys_each_record_by_the_steps_around_it() {
    let compiled = compiled(NESTED, durable_runtime_bytes());
    let mut host = Host::default();
    for _ in 0..5 {
        host.script("store/get-order", Answer::Value(order()));
    }
    let (ended, host) = run_once(&compiled, host, json!({"ids": [7, 8]}));
    assert!(matches!(ended, Ended::Value(_)), "{ended:?}");
    let keys: Vec<String> = host
        .store
        .keys()
        .map(|k| String::from_utf8(k.clone()).unwrap())
        .collect();
    for key in &keys {
        runtara_durable_keys::parse(key).unwrap_or_else(|e| panic!("{key}: {e}"));
    }
    assert_eq!(
        keys,
        [
            // The futures are outside every step: their bodies count nothing a key holds.
            "a",
            "a_e1",
            "b",
            "b_e2",
            "head",
            "head_e0",
            "rows",
            "rows~0.order",
            "rows~0.order_e3",
            "rows~0.while-1",
            "rows~0.while-1~0.call-3",
            "rows~0.while-1~0.call-3_e4",
            "rows~1.order",
            "rows~1.order_e3",
            "rows~1.while-1",
            "rows~1.while-1~0.call-3",
            "rows~1.while-1~0.call-3_e4",
        ]
    );
}

/// An embedder's form keeps the steps it makes under the call's: a child workflow's steps
/// under the step that runs it, and each attempt of a retried call on a pass of its own.
#[test]
fn a_form_s_steps_are_keyed_under_the_call_s() {
    let source = r#"
(ns case (:require [workflow.pricing :as pricing] [store :as store]))
(defn run [data]
  (let [priced (pricing/run {:id 1})
        fetched (store/get-order {:id 2} {:max-retries 2 :retry-delay-ms 50})]
    [(:price priced) (:total fetched)]))
"#;
    let child = r#"
(ns workflow.pricing (:require [store :as store]))
(defn run [data]
  (let [order (store/get-order {:id (:id data)})]
    {:price (* 2 (:total order))}))
"#;
    let effects = declarations(&["store/get-order"], &[]);
    let mut forms = TestForms::new(&effects);
    forms
        .children
        .insert("workflow.pricing".to_string(), child.to_string());
    let compiled = compile_with(source, &effects, &forms, durable_runtime_bytes()).unwrap();
    let mut host = Host::default();
    host.script("store/get-order", Answer::Value(json!({"total": 3})));
    host.script("store/get-order", Answer::Error(json!({"code": "BUSY"})));
    host.script("store/get-order", Answer::Value(json!({"total": 4})));
    let (ended, host) = run_once(&compiled, host, json!({}));
    assert_eq!(ended, Ended::Value(json!([6, 4])));
    let keys: Vec<String> = host
        .store
        .keys()
        .map(|k| String::from_utf8(k.clone()).unwrap())
        .collect();
    assert_eq!(
        keys,
        [
            "fetched",
            "fetched~0.fetched-attempt",
            // The failed attempt's call, and the delay its handler waited.
            "fetched~0.fetched-attempt_e1",
            "fetched~0.fetched-attempt_e2",
            "fetched~1.fetched-attempt",
            "fetched~1.fetched-attempt_e1",
            "priced",
            "priced.order",
            "priced.order_e0",
        ]
    );
}

#[test]
fn a_recorded_run_replays_without_calling_an_effect() {
    let compiled = compiled(SOURCE, durable_runtime_bytes());
    let mut host = Host::default();
    host.script("store/get-order", Answer::Value(order()));
    let (first, host) = run_once(&compiled, host, json!({"id": "o1"}));
    assert_eq!(first, Ended::Value(json!({"total": 13})));
    assert_eq!(host.calls.len(), 2);
    // Each effect's outcome and each step's.
    let keys: Vec<String> = host
        .store
        .keys()
        .map(|k| String::from_utf8(k.clone()).unwrap())
        .collect();
    assert_eq!(keys, ["call-1", "call-1_e1", "order", "order_e0"]);

    let gets = host.gets;
    let (again, host) = run_once(&compiled, host, json!({"id": "o1"}));
    assert_eq!(again, first);
    assert_eq!(host.calls.len(), 2, "an effect was called again on replay");
    assert_eq!(host.puts, 4, "something was recorded again on replay");
    // Each step was skipped on its own record: the effects inside were not looked up.
    assert_eq!(host.gets - gets, 2);
}

#[test]
fn what_does_not_compile_says_why() {
    let effects = declarations(&[], &[]);
    let error = compile(SOURCE, &effects, runtime_bytes()).unwrap_err();
    match &error {
        CompileError::Lower(LowerError::Undeclared { effect, .. }) => {
            assert_eq!(effect.to_string(), "store/get-order");
        }
        other => panic!("{other}"),
    }
    assert!(error.to_string().contains("`store/get-order`"));

    // An option of a control form that is not the language's does not parse.
    let effects = declarations(&["store/get-order"], &[]);
    let batched = SOURCE.replace(
        "(store/get-order {:id (:id data)} {:timeout-ms 500})",
        "^{:batch-size 2} (mapv (fn [x] (wf/delay x)) [1 2])",
    );
    let error = compile(&batched, &effects, runtime_bytes()).unwrap_err();
    assert!(matches!(error, CompileError::Parse(_)), "{error}");
    assert!(error.to_string().contains("`:batch-size`"), "{error}");

    // A function where no form takes it.
    let given = SOURCE.replace("{:timeout-ms 500}", "{:on-error (fn [e] 0)}");
    let error = compile(&given, &effects, runtime_bytes()).unwrap_err();
    assert!(matches!(error, CompileError::Lower(_)), "{error}");
    assert!(error.to_string().contains("function"), "{error}");

    // A program in the general kernel with a step whose id is no step ID.
    let misnamed = GExpr::Group {
        step: Some(Step {
            id: "Get/Order".to_string(),
            kind: "Get".to_string(),
            name: None,
            named: true,
        }),
        handler: None,
        body: Box::new(call("store/get-order", "id", GExpr::string("x"))),
    };
    let error = compile_kernel(&misnamed, "x", &effects, runtime_bytes()).unwrap_err();
    assert!(
        matches!(&error, CompileError::StepId(id) if id == "Get/Order"),
        "{error}"
    );

    // An `:id` that is no step ID, with the nearest one that is.
    let misnamed = SOURCE.replace("{:timeout-ms 500}", "{:id \"Get Order\"}");
    let error = compile(&misnamed, &effects, runtime_bytes()).unwrap_err();
    assert!(
        matches!(&error, CompileError::Lower(LowerError::StepId { nearest, .. }) if nearest == "get-order"),
        "{error}"
    );

    // A program in the general kernel that calls an effect nobody declared.
    let undeclared = call("store/unknown", "id", GExpr::string("x"));
    let error = compile_kernel(&undeclared, "x", &effects, runtime_bytes()).unwrap_err();
    assert!(matches!(error, CompileError::Undeclared(_)), "{error}");

    assert!(matches!(
        compile("(defn run [", &effects, runtime_bytes()),
        Err(CompileError::Parse(_))
    ));
    assert!(matches!(
        compile(SOURCE, &effects, b"not wasm"),
        Err(CompileError::Link(_))
    ));
}

#[test]
fn the_corpus_compiles_where_its_forms_have_a_lowering() {
    let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../runtara-lisp/tests/corpus");
    let effects = declarations(
        &[
            "crm/get-order",
            "warehouse/reserve",
            "http/http-request",
            "runtara.core/ai-agent",
            "workflow.child-sync-wf/run",
        ],
        &[],
    );
    let mut compiled = Vec::new();
    let mut paths: Vec<_> = std::fs::read_dir(dir)
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .collect();
    paths.sort();
    for path in paths {
        let source = std::fs::read_to_string(&path).unwrap();
        let name = path.file_stem().unwrap().to_string_lossy().into_owned();
        for runtime in [runtime_bytes(), durable_runtime_bytes()] {
            match compile(&source, &effects, runtime) {
                Ok(module) => {
                    wasmparser::Validator::new()
                        .validate_all(&module.module)
                        .unwrap_or_else(|e| panic!("{name}: not valid: {e}"));
                    compiled.push(name[..2].to_string());
                }
                Err(CompileError::Lower(_)) => {}
                Err(other) => panic!("{name}: {other}"),
            }
        }
    }
    assert_eq!(
        compiled,
        [
            "01", "01", "02", "02", "03", "03", "04", "04", "05", "05", "06", "06", "07", "07",
            "08", "08", "09", "09", "10", "10", "11", "11", "12", "12"
        ]
    );
}

/// A call of `effect` with one input, `key`.
fn call(effect: &str, key: &'static str, value: GExpr) -> GExpr {
    GExpr::Effect(EffectCall {
        effect: EffectName::parse(effect).unwrap(),
        input: Box::new(GExpr::map([(key, value)])),
        options: None,
    })
}

#[test]
fn a_named_group_records_its_outcome_after_its_handler() {
    // A step that fetches an order and, when that fails, sends a message with the error's
    // code: the message's id is the step's value.
    let handler = GExpr::GetKey {
        key: "id".to_string(),
        target: Box::new(call(
            "mail/send",
            "subject",
            GExpr::GetKey {
                key: "code".to_string(),
                target: Box::new(GExpr::Local {
                    name: "e".to_string(),
                }),
                default: None,
            },
        )),
        default: None,
    };
    let body = GExpr::Group {
        step: Some(Step {
            id: "guarded".to_string(),
            kind: "Guarded".to_string(),
            name: None,
            named: true,
        }),
        handler: Some(Handler {
            error: "e".to_string(),
            body: Box::new(handler),
        }),
        body: Box::new(call("store/get-order", "id", GExpr::string("o1"))),
    };
    let effects = declarations(&["store/get-order", "mail/send"], &[]);
    let script = |host: &mut Host| {
        host.script("store/get-order", Answer::Error(json!({"code": "GONE"})));
        host.script("mail/send", Answer::Value(json!({"id": "m-1"})));
    };
    for runtime in [runtime_bytes(), durable_runtime_bytes()] {
        let compiled = compile_kernel(&body, "guarded", &effects, runtime).unwrap();
        wasmparser::Validator::new()
            .validate_all(&compiled.module)
            .unwrap();
        let mut host = Host::default();
        script(&mut host);
        let (ended, host) = run_once(&compiled, host, json!({}));
        assert_eq!(ended, Ended::Value(json!("m-1")));
        let called: Vec<&str> = host.calls.iter().map(|c| c.effect.as_str()).collect();
        assert_eq!(called, ["store/get-order", "mail/send"]);
        // Both effects belong to the step, the handler's too.
        assert_eq!(
            compiled
                .description
                .sites
                .iter()
                .map(|s| s.group)
                .collect::<Vec<_>>(),
            [Some(0), Some(0)]
        );
        if !compiled.description.has_plug {
            continue;
        }
        // The step's record is the handler's value, not the body's error: on replay the
        // step is skipped whole, and neither effect is looked up.
        assert_eq!(host.store.get(b"guarded".as_slice()).unwrap()[0], b'v');
        let gets = host.gets;
        let (again, host) = run_once(&compiled, host, json!({}));
        assert_eq!(again, ended);
        assert_eq!(host.calls.len(), 2);
        assert_eq!(host.gets - gets, 1);
    }
}

#[test]
fn a_named_group_whose_handler_fails_records_that_error() {
    let body = GExpr::Group {
        step: Some(Step {
            id: "guarded".to_string(),
            kind: "Guarded".to_string(),
            name: None,
            named: true,
        }),
        handler: Some(Handler {
            error: "e".to_string(),
            body: Box::new(GExpr::Call {
                op: runtara_lisp::pure_expr::PureExprOp::Fail,
                args: vec![GExpr::map([("code", GExpr::string("GAVE_UP"))])],
            }),
        }),
        body: Box::new(call("store/get-order", "id", GExpr::string("o1"))),
    };
    let effects = declarations(&["store/get-order"], &[]);
    let compiled = compile_kernel(&body, "guarded", &effects, durable_runtime_bytes()).unwrap();
    let mut host = Host::default();
    host.script("store/get-order", Answer::Error(json!({"code": "GONE"})));
    let (ended, host) = run_once(&compiled, host, json!({}));
    assert_eq!(ended, Ended::Error(json!({"code": "GAVE_UP"})));
    assert_eq!(host.store.get(b"guarded".as_slice()).unwrap()[0], b'e');
    let (again, host) = run_once(&compiled, host, json!({}));
    assert_eq!(again, ended);
    assert_eq!(host.calls.len(), 1);
}

#[test]
fn a_module_carries_the_embedders_text_to_its_runtime_module() {
    let effects = declarations(&["store/get-order"], &[]);
    let body = call("store/get-order", "id", GExpr::string("o1"));
    let runtime = durable_runtime_bytes();
    let plain = compile_kernel(&body, "carrying", &effects, runtime).unwrap();
    let carrying = compile_kernel_carrying(
        &body,
        "carrying",
        &effects,
        runtime,
        &[],
        Some("report-steps"),
    )
    .unwrap();

    // The tables the program hands its runtime module have the text, which is where
    // `runtara_lisp_rt::tables::carried` reads it; the description has it too.
    let in_tables = br#""carried":"report-steps""#;
    let has = |module: &[u8]| module.windows(in_tables.len()).any(|at| at == in_tables);
    assert!(has(&carrying.module));
    assert!(!has(&plain.module));
    assert_eq!(
        carrying.description.carried.as_deref(),
        Some("report-steps")
    );
    assert_eq!(carrying.description.to_json()["carried"], "report-steps");
    assert_eq!(plain.description.carried, None);
    assert!(plain.description.to_json().get("carried").is_none());
    // Two modules that carry different texts are different modules.
    assert_ne!(
        carrying.description.fingerprint,
        plain.description.fingerprint
    );

    // It changes nothing of what the program does.
    let mut host = Host::default();
    host.script("store/get-order", Answer::Value(json!({"id": "o1"})));
    let (ended, _) = run_once(&carrying, host, json!({}));
    assert_eq!(ended, Ended::Value(json!({"id": "o1"})));
}

const FUTURES: &str = r#"
(ns orders.both
  (:require [store :as store]
            [mail :as mail]))

(defn run [data]
  (let [order (future (let [o (store/get-order {:id 1})]
                        (:total (store/get-order {:id (:next o)}))))
        sent  (future (:id (mail/send {:to "a"})))]
    [@order @sent]))
"#;

#[test]
fn parallel_bodies_start_their_calls_before_any_is_waited_for() {
    let effects =
        runtara_test_host::declarations_that_start(&["store/get-order", "mail/send"], &[], true);
    let script = |host: &mut Host| {
        host.script("store/get-order", Answer::Value(json!({"next": 2})));
        host.script("store/get-order", Answer::Value(json!({"total": 9})));
        host.script("mail/send", Answer::Value(json!({"id": "m-1"})));
    };
    for runtime in [runtime_bytes(), durable_runtime_bytes()] {
        let compiled = compile(FUTURES, &effects, runtime).unwrap_or_else(|e| panic!("{e}"));
        wasmparser::Validator::new()
            .validate_all(&compiled.module)
            .unwrap();
        let mut host = Host::default();
        script(&mut host);
        let (ended, host) = run_once(&compiled, host, json!({}));
        assert_eq!(ended, Ended::Value(json!([9, "m-1"])), "{:?}", host.events);
        // The first wave starts each body's first call and waits for both; the second starts
        // the one call that is left. Nothing is called in its turn: every answer was taken.
        assert_eq!(
            host.events,
            [
                "start store/get-order",
                "start mail/send",
                "wait 2",
                "take store/get-order",
                "take mail/send",
                "start store/get-order",
                "wait 1",
                "take store/get-order",
            ]
        );
        assert_eq!(host.calls.len(), 3);
    }
}

#[test]
fn parallel_items_overlap_up_to_their_limit() {
    let source = r#"
(ns orders.many (:require [store :as store]))
(defn run [data]
  ^{:parallelism 2} (pmap (fn [id] (:total (store/get-order {:id id}))) (:ids data)))
"#;
    let effects = runtara_test_host::declarations_that_start(&["store/get-order"], &[], true);
    let compiled = compile(source, &effects, durable_runtime_bytes()).unwrap();
    let mut host = Host::default();
    for total in [10, 20, 30] {
        host.script("store/get-order", Answer::Value(json!({"total": total})));
    }
    let (ended, host) = run_once(&compiled, host, json!({"ids": [1, 2, 3]}));
    assert_eq!(ended, Ended::Value(json!([10, 20, 30])));
    // Two at a time: the third is started only once the first two were taken.
    assert_eq!(
        host.events,
        [
            "start store/get-order",
            "start store/get-order",
            "wait 2",
            "take store/get-order",
            "take store/get-order",
            "start store/get-order",
            "wait 1",
            "take store/get-order",
        ]
    );
    // The imports that wait and take are the compiler's own, and are in the description.
    let roles: Vec<(&str, &str)> = compiled
        .description
        .imports
        .iter()
        .filter(|i| i.effect.is_none() && i.module != "durable")
        .map(|i| (i.module.as_str(), i.name.as_str()))
        .collect();
    assert_eq!(roles, [("runtara", "wait"), ("runtara", "take")]);

    // Replayed, nothing is started: every outcome is the plug's.
    let (again, host) = run_once(&compiled, host, json!({"ids": [1, 2, 3]}));
    assert_eq!(again, ended);
    assert_eq!(host.events.len(), 8);
}

/// What a workflow that calls no effect gives for `data`.
fn pure_result(source: &str, data: Value) -> Value {
    let compiled =
        compile(source, &declarations(&[], &[]), runtime_bytes()).unwrap_or_else(|e| panic!("{e}"));
    match run_once(&compiled, Host::default(), data).0 {
        Ended::Value(value) => value,
        other => panic!("the workflow ended with {other:?}"),
    }
}

#[test]
fn a_helper_is_inlined_without_capturing_the_caller_s_names() {
    // The argument `x` is the caller's, and the helper's own `x` does not take its place.
    assert_eq!(
        pure_result(
            r#"(ns t.hygiene)
               (defn- wrap [y]
                 (let [x "inner"]
                   {:inner x :outer y}))
               (defn run [data]
                 (let [x (:val data)]
                   (wrap x)))"#,
            json!({"val": "caller"}),
        ),
        json!({"inner": "inner", "outer": "caller"})
    );
    // A helper that calls a helper, twice.
    assert_eq!(
        pure_result(
            r#"(ns t)
               (defn- double-x [x] (* x 2))
               (defn- quad-x [x] (+ (double-x x) (double-x x)))
               (defn run [data] (quad-x (:n data)))"#,
            json!({"n": 7}),
        ),
        json!(28)
    );
    // `#(...)` and a local named as its parameter is written.
    assert_eq!(
        pure_result(
            r#"(ns t)
               (defn run [data]
                 (let [p1 (:target data)]
                   (filter #(= (:id %) p1) (:items data))))"#,
            json!({"target": "b", "items": [{"id": "a"}, {"id": "b"}]}),
        ),
        json!([{"id": "b"}])
    );
}

#[test]
fn a_helper_s_parameter_destructures_as_a_let_does() {
    assert_eq!(
        pure_result(
            r#"(ns t)
               (defn- total [{:keys [qty price] :as line} rate]
                 (* qty price rate (count line)))
               (defn- swap [[a b & more]]
                 [b a (count more)])
               (defn- pick [{:keys [n] :or {n 7}} _]
                 n)
               (defn run [data]
                 {:total (total (:line data) 2)
                  :swap (swap [1 2 3 4])
                  :mapped (mapv swap [[1 2] [3 4 5]])
                  :pick [(pick {} 0) (pick {:n 1} 0)]})"#,
            json!({"line": {"qty": 3, "price": 5}}),
        ),
        json!({"total": 60, "swap": [2, 1, 2], "mapped": [[2, 1, 0], [4, 3, 1]], "pick": [7, 1]})
    );
}
