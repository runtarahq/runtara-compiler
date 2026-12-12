// Copyright (C) 2026 SyncMyOrders Sp. z o.o.
// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
use proptest::prelude::*;

fn frame(step_id: &str, passes: &[u32]) -> Frame {
    Frame::new(step_id, passes.to_vec()).unwrap()
}

fn key(frames: &[(&str, &[u32])], record: Option<Record>) -> String {
    let frames = frames
        .iter()
        .map(|(id, passes)| frame(id, passes))
        .collect();
    Key::new(frames, record).unwrap().to_string()
}

fn record(kind: Kind, number: Option<u32>) -> Option<Record> {
    Some(Record::new(kind, number).unwrap())
}

#[test]
fn keys_are_written_as_the_grammar_says() {
    assert_eq!(key(&[("charge", &[])], None), "charge");
    assert_eq!(
        key(&[("charge", &[])], record(Kind::Attempt, Some(2))),
        "charge_a2"
    );
    assert_eq!(
        key(&[("charge", &[])], record(Kind::RetrySleep, Some(1))),
        "charge_z1"
    );
    assert_eq!(
        key(&[("each-order", &[3]), ("charge", &[])], None),
        "each-order~3.charge"
    );
    assert_eq!(
        key(
            &[("each-order", &[3]), ("lines", &[0]), ("charge", &[])],
            Some(Record::effect(7))
        ),
        "each-order~3.lines~0.charge_e7"
    );
    assert_eq!(key(&[], Some(Record::effect(4))), "_e4");
    assert_eq!(key(&[("notify", &[]), ("send", &[])], None), "notify.send");
    assert_eq!(
        key(&[("each-order", &[])], record(Kind::Deadline, None)),
        "each-order_d"
    );
    assert_eq!(
        key(&[("approve", &[])], record(Kind::Wait, None)),
        "approve_w"
    );
    assert_eq!(
        key(&[("approve", &[])], record(Kind::Wait, Some(2))),
        "approve_w2"
    );
    assert_eq!(key(&[("save", &[])], record(Kind::State, None)), "save_s");
    assert_eq!(key(&[("pause", &[])], record(Kind::Delay, None)), "pause_l");
    assert_eq!(
        key(&[("assistant", &[])], record(Kind::Turn, Some(4))),
        "assistant_t4"
    );
    assert_eq!(
        key(&[("assistant", &[])], record(Kind::Response, Some(4))),
        "assistant_p4"
    );
    assert_eq!(
        key(&[("assistant", &[])], record(Kind::Memory, None)),
        "assistant_m"
    );
    assert_eq!(key(&[("x", &[3, 1]), ("c", &[])], None), "x~3~1.c");
}

#[test]
fn a_record_has_a_number_where_its_kind_says() {
    assert!(Record::new(Kind::Effect, None).is_err());
    assert!(Record::new(Kind::Deadline, Some(1)).is_err());
    assert!(Record::new(Kind::Wait, None).is_ok());
    assert!(Record::new(Kind::Wait, Some(0)).is_ok());
    assert!(Key::new(Vec::new(), None).is_err());
}

#[test]
fn every_kind_has_letters_of_its_own() {
    for (i, kind) in Kind::ALL.iter().enumerate() {
        let letters = kind.letters();
        assert!((1..=2).contains(&letters.len()), "{kind:?}");
        assert!(letters.bytes().all(|b| b.is_ascii_lowercase()), "{kind:?}");
        assert_eq!(Kind::from_letters(letters), Some(*kind));
        assert!(Kind::ALL[i + 1..].iter().all(|k| k.letters() != letters));
    }
}

#[test]
fn keys_read_back() {
    for text in [
        "charge",
        "charge_a2",
        "each-order~3.lines~0.charge_e7",
        "_e4",
        "notify.send",
        "approve_w",
        "approve_w10",
        "x~0~12.c",
    ] {
        assert_eq!(parse(text).unwrap().to_string(), text);
    }
    let read: Key = "a~1.b_e0".parse().unwrap();
    assert_eq!(read.frames()[0].step_id(), "a");
    assert_eq!(read.frames()[0].passes(), [1]);
    assert_eq!(read.frame_path(), "a~1.b");
    assert_eq!(read.record(), Some(Record::effect(0)));
}

#[test]
fn texts_that_are_no_keys_are_refused() {
    for text in [
        "",
        "_",
        "Charge",
        "a/b",
        "a..b",
        ".a",
        "a.",
        "a~",
        "a~01",
        "a~x",
        "a_",
        "a_e",
        "a_e07",
        "a_d1",
        "a_q1",
        "a_abc1",
        "a_e1_e2",
        "a_E1",
        "a~4294967296",
        "a b",
        "λ",
        "a%2Fb",
    ] {
        assert!(parse(text).is_err(), "{text:?}");
    }
    let long = "a".repeat(65);
    assert!(parse(&long).is_err());
    assert!(parse(&"a".repeat(64)).is_ok());
}

#[test]
fn step_ids_are_checked() {
    assert_eq!(validate_step_id("order-2"), Ok(()));
    assert_eq!(validate_step_id(""), Err(StepIdError::Empty));
    assert_eq!(
        validate_step_id("Order"),
        Err(StepIdError::Character { at: 0, found: 'O' })
    );
    assert_eq!(
        validate_step_id("a_b"),
        Err(StepIdError::Character { at: 1, found: '_' })
    );
    assert_eq!(
        validate_step_id(&"a".repeat(65)),
        Err(StepIdError::TooLong(65))
    );
}

#[test]
fn names_are_made_into_step_ids() {
    let normalized = |name: &str| normalize_step_id(name);
    assert_eq!(normalized("valid?").as_deref(), Some("valid"));
    assert_eq!(normalized("order_total").as_deref(), Some("order-total"));
    assert_eq!(normalized("Order Total!!").as_deref(), Some("order-total"));
    assert_eq!(normalized("a::b").as_deref(), Some("a-b"));
    assert_eq!(normalized("*x*").as_deref(), Some("x"));
    assert_eq!(normalized("λx").as_deref(), Some("x"));
    assert_eq!(normalized("a-b").as_deref(), Some("a-b"));
    assert_eq!(normalized("??"), None);
    assert_eq!(normalized(""), None);
    // Cut to the longest ID, with no `-` left at the end.
    let long = format!("{}_b", "a".repeat(63));
    assert_eq!(normalized(&long), Some("a".repeat(63)));
}

#[test]
fn numbered_ids_stay_within_the_length() {
    assert_eq!(numbered_step_id("call", 1), "call-1");
    assert_eq!(numbered_step_id("order", 2), "order-2");
    let long = "a".repeat(64);
    let numbered = numbered_step_id(&long, 12);
    assert_eq!(numbered.len(), 64);
    assert!(numbered.ends_with("a-12"));
    assert_eq!(validate_step_id(&numbered), Ok(()));
}

/// A group as a plain tuple: its step ID, parent and path owners.
type Entry = (&'static str, Option<u32>, Vec<Option<u32>>);

/// Tables as plain lists: the groups, and each site's group and per-group ordinal.
struct Fixed {
    groups: Vec<Entry>,
    sites: Vec<(Option<u32>, u32)>,
}

impl Tables for Fixed {
    fn group(&self, id: u32) -> Option<Group<'_>> {
        self.groups
            .get(id as usize)
            .map(|(step_id, parent, path)| Group {
                step_id,
                parent: *parent,
                path,
            })
    }

    fn site(&self, site: u32) -> Option<Site> {
        self.sites
            .get(site as usize)
            .map(|&(group, ordinal)| Site { group, ordinal })
    }
}

fn fixed() -> Fixed {
    Fixed {
        groups: vec![
            // 0: a loop at the root.
            ("each-order", None, vec![]),
            // 1: a loop in its body.
            ("lines", Some(0), vec![Some(0)]),
            // 2: a call in that one's body.
            ("charge", Some(1), vec![Some(0), Some(1)]),
            // 3: a call in a parallel form's body, outside every step.
            ("a", None, vec![None]),
            // 4: a call retried in a loop of its own.
            ("x", None, vec![]),
            // 5: a call inside a loop step whose body holds a parallel form.
            ("c", Some(0), vec![Some(0), None]),
        ],
        sites: vec![
            (Some(2), 0),
            (None, 0),
            (Some(4), 0),
            (Some(3), 0),
            (None, 1),
        ],
    }
}

#[test]
fn a_place_is_keyed_by_the_steps_around_it() {
    let tables = fixed();
    let text = |key: Result<Key, KeyError>| key.unwrap().to_string();
    assert_eq!(text(group_key(0, &[], &tables, None)), "each-order");
    assert_eq!(
        text(group_key(0, &[], &tables, record(Kind::Deadline, None))),
        "each-order_d"
    );
    assert_eq!(
        text(group_key(1, &[3], &tables, None)),
        "each-order~3.lines"
    );
    assert_eq!(
        text(group_key(2, &[3, 0], &tables, None)),
        "each-order~3.lines~0.charge"
    );
    assert_eq!(
        text(site_key(0, &[3, 0], &tables)),
        "each-order~3.lines~0.charge_e0"
    );
    assert_eq!(text(site_key(1, &[], &tables)), "_e0");
    assert_eq!(text(site_key(4, &[], &tables)), "_e1");
    // A parallel form outside every step counts nothing a key holds.
    assert_eq!(text(group_key(3, &[1], &tables, None)), "a");
    assert_eq!(text(site_key(3, &[1], &tables)), "a_e0");
    // An entry past the group's own path is its own form's.
    assert_eq!(text(site_key(2, &[2], &tables)), "x~2_e0");
    // A parallel form inside a loop step also counts nothing a key holds.
    assert_eq!(text(group_key(5, &[3, 1], &tables, None)), "each-order~3.c");

    assert!(matches!(
        group_key(9, &[], &tables, None),
        Err(KeyError::Tables(_))
    ));
    assert!(matches!(
        site_key(9, &[], &tables),
        Err(KeyError::Tables(_))
    ));
    assert!(matches!(
        group_key(2, &[3], &tables, None),
        Err(KeyError::Tables(_))
    ));
}

#[test]
fn tables_that_break_the_rules_give_no_key() {
    let tables = Fixed {
        groups: vec![
            ("Bad", None, vec![]),
            ("a", Some(2), vec![]),
            ("b", Some(1), vec![]),
            ("c", None, vec![Some(3)]),
        ],
        sites: vec![],
    };
    assert!(matches!(
        group_key(0, &[], &tables, None),
        Err(KeyError::StepId(_))
    ));
    assert!(matches!(
        group_key(1, &[], &tables, None),
        Err(KeyError::Tables(_))
    ));
    assert!(matches!(
        group_key(3, &[0], &tables, None),
        Err(KeyError::Tables(_))
    ));
}

#[test]
fn prefixes_cut_out_a_step_s_records() {
    assert_eq!(own_records("each-order").as_str(), "each-order_");
    assert_eq!(own_records("each-order").end(), "each-order`");
    let [children, passes] = inside("each-order");
    assert_eq!(
        (children.as_str(), passes.as_str()),
        ("each-order.", "each-order~")
    );
    assert_eq!(children.end(), "each-order/");
    let [frames, deeper, records] = pass("each-order", 3);
    assert_eq!(
        [frames.as_str(), deeper.as_str(), records.as_str()],
        ["each-order~3.", "each-order~3~", "each-order~3_"]
    );
    assert!(frames.contains("each-order~3.charge"));
    assert!(!frames.contains("each-order~30.charge"));
    assert!(!passes.contains("each-order-2~3.charge"));
    assert!(own_records("each-order").contains("each-order_d"));
    assert!(!own_records("each-order").contains("each-order-2_d"));
}

/// Step IDs from a small set, so that siblings that share a beginning are common.
fn step_id() -> impl Strategy<Value = String> {
    prop_oneof![
        Just("a".to_string()),
        Just("a-2".to_string()),
        Just("a2".to_string()),
        Just("ab".to_string()),
        Just("b".to_string()),
        "[a-z0-9-]{1,64}",
    ]
}

fn frames() -> impl Strategy<Value = Vec<Frame>> {
    prop::collection::vec(
        (step_id(), prop::collection::vec(0u32..40, 0..3))
            .prop_map(|(id, passes)| Frame::new(id, passes).unwrap()),
        0..4,
    )
}

fn any_record() -> impl Strategy<Value = Option<Record>> {
    prop::option::of(
        (prop::sample::select(Kind::ALL), any::<u32>()).prop_map(|(kind, n)| {
            let number = match kind.number() {
                Number::Never => None,
                Number::Optional if n % 2 == 0 => None,
                _ => Some(n),
            };
            Record::new(kind, number).unwrap()
        }),
    )
}

fn any_key() -> impl Strategy<Value = Key> {
    (frames(), any_record())
        .prop_filter("a key has a frame or a record", |(f, r)| {
            !f.is_empty() || r.is_some()
        })
        .prop_map(|(f, r)| Key::new(f, r).unwrap())
}

/// Whether `inner`'s frames are `outer`'s, with more after: in its passes or in frames.
fn strictly_inside(inner: &[Frame], outer: &[Frame]) -> bool {
    let Some((last, before)) = outer.split_last() else {
        return false;
    };
    if inner.len() < outer.len() || inner[..before.len()] != *before {
        return false;
    }
    let at = &inner[before.len()];
    at.step_id == last.step_id
        && at.passes.starts_with(&last.passes)
        && (at.passes.len() > last.passes.len() || inner.len() > outer.len())
}

proptest! {
    #[test]
    fn a_key_reads_back_as_it_was_built(key in any_key()) {
        prop_assert_eq!(parse(&key.to_string()), Ok(key));
    }

    #[test]
    fn a_key_never_needs_encoding(key in any_key()) {
        let text = key.to_string();
        prop_assert!(text.bytes().all(|b| b.is_ascii_lowercase()
            || b.is_ascii_digit()
            || matches!(b, b'-' | b'.' | b'_' | b'~')), "{}", text);
    }

    #[test]
    fn ranges_cover_only_what_is_inside(
        outer in frames().prop_filter("a step", |f| !f.is_empty()),
        key in any_key(),
        n in 0u32..40,
    ) {
        let path = Key::new(outer.clone(), None).unwrap().frame_path();
        let text = key.to_string();
        let own = key.frames() == outer.as_slice() && key.record().is_some();
        prop_assert_eq!(own_records(&path).contains(&text), own);
        let within = strictly_inside(key.frames(), &outer);
        prop_assert_eq!(inside(&path).iter().any(|p| p.contains(&text)), within);
        let mut on_pass = outer.clone();
        on_pass.last_mut().unwrap().passes.push(n);
        let in_pass = key.frames() == on_pass.as_slice() && key.record().is_some()
            || strictly_inside(key.frames(), &on_pass);
        prop_assert_eq!(pass(&path, n).iter().any(|p| p.contains(&text)), in_pass);
        // A range scan between a prefix and its end finds the same keys.
        for prefix in inside(&path) {
            let scanned = prefix.as_str() <= text.as_str() && text < prefix.end();
            prop_assert_eq!(scanned, prefix.contains(&text));
        }
    }

    #[test]
    fn a_normalized_name_is_a_step_id(name in ".{0,80}") {
        if let Some(id) = normalize_step_id(&name) {
            prop_assert_eq!(validate_step_id(&id), Ok(()));
            prop_assert_eq!(normalize_step_id(&id), Some(id.clone()));
            prop_assert_eq!(validate_step_id(&numbered_step_id(&id, 1000)), Ok(()));
        }
    }
}
