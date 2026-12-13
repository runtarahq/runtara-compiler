// Copyright (C) 2026 SyncMyOrders Sp. z o.o.
// SPDX-License-Identifier: AGPL-3.0-or-later
//! What a run's records do when its workflow is edited (`proptest`): a program is run, edited,
//! and the edit run again over the records the first left.
//!
//! Every call is of an `echo` effect, which answers with what it was given, and is given a
//! tag no other call has: a record says which call wrote it. Two things must hold for every
//! edit the compiler accepts:
//!
//! - no call is given another's record: each value the edited program gives carries its
//!   own call's tag;
//! - a call the edit leaves as it was is not made again, and one the edit adds or renames
//!   is: the new calls are exactly those.

mod common;

use std::collections::BTreeSet;
use std::sync::OnceLock;

use common::durable_runtime_bytes;
use proptest::prelude::*;
use runtara_compiler::workflow::{Compiled, compile};
use runtara_lisp::EffectDeclarations;
use runtara_test_host::{Ended, Host, declarations, run};
use serde_json::{Value, json};
use wasmtime::{Engine, Module};

const EFFECTS: [&str; 6] = ["a", "b", "c", "d", "e", "f"];
const NAMES: [&str; 6] = ["alpha", "beta", "gamma", "delta", "kappa", "omega"];
const ITEMS: [u32; 2] = [0, 1];

/// A place of a program: a call, or a mapping form over [`ITEMS`] with a call in its body.
/// Each is named by `name` where it has one; a call with none is named after its effect, a
/// mapping form with none `split`.
#[derive(Debug, Clone)]
enum Place {
    Call {
        effect: usize,
        name: Option<usize>,
        tag: u32,
    },
    Split {
        name: Option<usize>,
        body: (usize, Option<usize>),
        tag: u32,
    },
}

/// What is done to a program: `at` and `other` are taken modulo its length.
#[derive(Debug, Clone)]
enum Edit {
    Delete(usize),
    Insert(usize, Place),
    Swap(usize, usize),
    /// Give the place `name` in place of the one it has: the place is another then.
    Rename(usize, Option<usize>),
    /// Put the place in a `do`, which changes nothing it does.
    Wrap(usize),
}

fn call_text(effect: usize, name: Option<usize>, input: &str) -> String {
    let effect = EFFECTS[effect];
    match name {
        Some(name) => format!("(echo/{effect} {input} {{:id \"{}\"}})", NAMES[name]),
        None => format!("(echo/{effect} {input})"),
    }
}

impl Place {
    fn text(&self) -> String {
        match self {
            Place::Call { effect, name, tag } => {
                call_text(*effect, *name, &format!("{{:tag {tag}}}"))
            }
            Place::Split { name, body, tag } => {
                let items = ITEMS.map(|i| i.to_string()).join(" ");
                let call = call_text(body.0, body.1, &format!("{{:tag {tag} :i i}}"));
                let split = format!("(mapv (fn [i] {call}) [{items}])");
                match name {
                    // The body's call has its own name, the mapping form the one bound.
                    Some(name) => format!("(let [{n} {split}] {n})", n = NAMES[*name]),
                    None => split,
                }
            }
        }
    }

    /// What it gives when every call is made.
    fn value(&self) -> Value {
        match self {
            Place::Call { tag, .. } => json!({"echo": {"tag": tag}}),
            Place::Split { tag, .. } => Value::Array(
                ITEMS
                    .map(|i| json!({"echo": {"tag": tag, "i": i}}))
                    .to_vec(),
            ),
        }
    }

    /// The calls it makes: by tag, and item where it is in a mapping form.
    fn calls(&self) -> Vec<(u32, Option<u32>)> {
        match self {
            Place::Call { tag, .. } => vec![(*tag, None)],
            Place::Split { tag, .. } => ITEMS.iter().map(|i| (*tag, Some(*i))).collect(),
        }
    }

    fn renamed(&self, to: Option<usize>) -> Place {
        let mut place = self.clone();
        match &mut place {
            Place::Call { name, .. } | Place::Split { name, .. } => *name = to,
        }
        place
    }

    fn name(&self) -> Option<usize> {
        match self {
            Place::Call { name, .. } | Place::Split { name, .. } => *name,
        }
    }
}

struct Program {
    places: Vec<Place>,
    wrapped: BTreeSet<usize>,
}

impl Program {
    fn source(&self) -> String {
        let items: Vec<String> = self
            .places
            .iter()
            .enumerate()
            .map(|(at, place)| {
                if self.wrapped.contains(&at) {
                    format!("(do {})", place.text())
                } else {
                    place.text()
                }
            })
            .collect();
        format!(
            "(ns upgrade.props (:require [echo :as echo]))\n(defn run [data]\n  [{}])\n",
            items.join("\n   ")
        )
    }

    fn value(&self) -> Value {
        Value::Array(self.places.iter().map(Place::value).collect())
    }
}

/// The edited program, and the calls it adds: those of the places it adds or renames.
fn edited(places: &[Place], edit: &Edit) -> (Program, BTreeSet<(u32, Option<u32>)>) {
    let mut places = places.to_vec();
    let mut wrapped = BTreeSet::new();
    let mut added = BTreeSet::new();
    let len = places.len();
    match edit {
        Edit::Delete(at) => {
            places.remove(at % len);
        }
        Edit::Insert(at, place) => {
            added.extend(place.calls());
            places.insert(at % (len + 1), place.clone());
        }
        Edit::Swap(a, b) => places.swap(a % len, b % len),
        Edit::Rename(at, to) => {
            let at = at % len;
            if places[at].name() != *to {
                added.extend(places[at].calls());
                places[at] = places[at].renamed(*to);
            }
        }
        Edit::Wrap(at) => {
            wrapped.insert(at % len);
        }
    }
    (Program { places, wrapped }, added)
}

fn place() -> impl Strategy<Value = Place> {
    let name = prop::option::of(0..NAMES.len());
    prop_oneof![
        3 => (0..EFFECTS.len(), name.clone()).prop_map(|(effect, name)| Place::Call {
            effect,
            name,
            tag: 0
        }),
        1 => (name.clone(), (0..EFFECTS.len(), name)).prop_map(|(name, body)| Place::Split {
            name,
            body,
            tag: 0
        }),
    ]
}

/// Give each place a tag no other has, from `first`.
fn tagged(mut places: Vec<Place>, first: u32) -> Vec<Place> {
    for (n, place) in places.iter_mut().enumerate() {
        match place {
            Place::Call { tag, .. } | Place::Split { tag, .. } => *tag = first + n as u32,
        }
    }
    places
}

fn edit() -> impl Strategy<Value = Edit> {
    let at = 0..16usize;
    prop_oneof![
        at.clone().prop_map(Edit::Delete),
        (at.clone(), place())
            .prop_map(|(at, p)| Edit::Insert(at, tagged(vec![p], 1000)[0].clone())),
        (at.clone(), at.clone()).prop_map(|(a, b)| Edit::Swap(a, b)),
        (at.clone(), prop::option::of(0..NAMES.len())).prop_map(|(at, to)| Edit::Rename(at, to)),
        at.prop_map(Edit::Wrap),
    ]
}

fn engine() -> &'static Engine {
    static ENGINE: OnceLock<Engine> = OnceLock::new();
    ENGINE.get_or_init(Engine::default)
}

fn effects() -> &'static EffectDeclarations {
    static EFFECTS_DECLARED: OnceLock<EffectDeclarations> = OnceLock::new();
    EFFECTS_DECLARED.get_or_init(|| {
        let names: Vec<String> = EFFECTS.iter().map(|e| format!("echo/{e}")).collect();
        let names: Vec<&str> = names.iter().map(String::as_str).collect();
        declarations(&names, &[])
    })
}

fn run_over(compiled: &Compiled, host: Host) -> (Ended, Host) {
    let module = Module::new(engine(), &compiled.module).expect("wasmtime compiles the module");
    run(
        engine(),
        &module,
        &compiled.description,
        host,
        &json!({"data": {}}),
    )
}

/// The calls made since the first `since`, by tag and item.
fn calls_since(host: &Host, since: usize) -> BTreeSet<(u32, Option<u32>)> {
    host.calls[since..]
        .iter()
        .map(|call| {
            let input = &call.arguments["input"];
            let tag = input["tag"].as_u64().expect("an echo call has a tag") as u32;
            (tag, input["i"].as_u64().map(|i| i as u32))
        })
        .collect()
}

proptest! {
    #![proptest_config(ProptestConfig {
        cases: 128,
        failure_persistence: None,
        ..ProptestConfig::default()
    })]

    #[test]
    fn an_edit_gives_no_call_another_s_record_and_keeps_the_records_of_what_it_leaves(
        places in prop::collection::vec(place(), 1..6),
        edit in edit(),
    ) {
        let places = tagged(places, 1);
        let before = Program { places: places.clone(), wrapped: BTreeSet::new() };
        let (after, added) = edited(&places, &edit);
        // A program whose steps ask for one id is refused: no records are kept for it.
        let (Ok(v1), Ok(v2)) = (
            compile(&before.source(), effects(), durable_runtime_bytes()),
            compile(&after.source(), effects(), durable_runtime_bytes()),
        ) else {
            return Ok(());
        };

        let (ended, host) = run_over(&v1, Host::default());
        prop_assert_eq!(ended, Ended::Value(before.value()), "{}", before.source());
        let made = host.calls.len();

        let (ended, host) = run_over(&v2, host);
        prop_assert_eq!(
            ended,
            Ended::Value(after.value()),
            "a call was given another's record\n--- before\n{}--- after\n{}",
            before.source(),
            after.source()
        );
        prop_assert_eq!(
            calls_since(&host, made),
            added,
            "the calls made again are not those the edit adds\n--- before\n{}--- after\n{}",
            before.source(),
            after.source()
        );
    }
}

/// The edit the property's first counterexample was: the first of three calls of one effect
/// deleted. Its steps would be numbered by where they are (`call-1`, `call-2`, `call-3`), and
/// the third would be given the second's record. It is refused instead: the calls have no
/// names of their own.
#[test]
fn calls_of_one_effect_with_no_names_are_refused() {
    let source = "(ns upgrade.props (:require [echo :as echo]))\n(defn run [data]\n  \
                  [(echo/a {:tag 1}) (echo/a {:tag 2})])\n";
    let error = compile(source, effects(), durable_runtime_bytes()).unwrap_err();
    assert!(
        error.to_string().contains("another step has the ID `a`"),
        "{error}"
    );
}
