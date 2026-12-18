// Copyright (C) 2026 SyncMyOrders Sp. z o.o.
// SPDX-License-Identifier: AGPL-3.0-or-later
//! The values a snapshot holds (`runtara_lisp_rt::snapshot`): every value with an exact form
//! comes back as it was, through the bytes a store keeps; a deferred error comes back one
//! value wherever it was held, with whether it was raised; and what the exact form would
//! change is refused.

use std::rc::Rc;

use num_bigint::BigInt;
use proptest::prelude::*;
use runtara_lisp_rt::snapshot::{Unencodable, decode, encode};
use runtara_lisp_rt::value::{RMap, RSet, RValue, RVector};

/// Whether `a` and `b` are the same value, with every deferred error the same one.
fn same(a: &RValue, b: &RValue) -> bool {
    match (a, b) {
        (RValue::Nil, RValue::Nil) => true,
        (RValue::Bool(x), RValue::Bool(y)) => x == y,
        (RValue::Long(x), RValue::Long(y)) => x == y,
        (RValue::BigInt(x), RValue::BigInt(y)) => x == y,
        (RValue::Double(x), RValue::Double(y)) => x.to_bits() == y.to_bits(),
        (RValue::Str(x), RValue::Str(y)) => x == y,
        (RValue::Vector(x), RValue::Vector(y)) => {
            x.len() == y.len() && x.iter().zip(y.iter()).all(|(l, r)| same(l, r))
        }
        (RValue::Set(x), RValue::Set(y)) => {
            let (xs, ys) = (x.iter(), y.iter());
            xs.len() == ys.len() && xs.into_iter().zip(ys).all(|(l, r)| same(l, r))
        }
        (RValue::Map(x), RValue::Map(y)) => {
            let (xs, ys) = (x.iter(), y.iter());
            xs.len() == ys.len()
                && xs
                    .into_iter()
                    .zip(ys)
                    .all(|((lk, lv), (rk, rv))| same(lk, rk) && same(lv, rv))
        }
        (RValue::DeferredError(x), RValue::DeferredError(y)) => {
            x.was_raised() == y.was_raised() && same(x.error(), y.error())
        }
        _ => false,
    }
}

/// Through the bytes a store would keep.
fn round_trip(values: &[RValue]) -> Vec<RValue> {
    let bytes = serde_json::to_vec(&encode(values).expect("encodable")).unwrap();
    decode(&serde_json::from_slice(&bytes).unwrap()).expect("decodes")
}

fn arb_rvalue() -> impl Strategy<Value = RValue> {
    let leaf = prop_oneof![
        Just(RValue::Nil),
        any::<bool>().prop_map(RValue::Bool),
        any::<i64>().prop_map(RValue::Long),
        (any::<i128>(), any::<i64>()).prop_map(|(a, b)| {
            RValue::BigInt(BigInt::from(a) * BigInt::from(1_000_000_000_000_000_000i64) + b)
        }),
        (-1000i64..=1000).prop_map(|n| RValue::BigInt(BigInt::from(n))),
        prop_oneof![
            Just(RValue::Double(-0.0)),
            Just(RValue::Double(3.0)),
            Just(RValue::Double(1e20)),
            (-1e12f64..1e12f64).prop_map(RValue::Double),
        ],
        "[a-zA-Z0-9_ :~-]{0,16}".prop_map(|s| RValue::Str(s.into())),
    ];
    leaf.prop_recursive(3, 32, 6, |inner| {
        prop_oneof![
            prop::collection::vec(inner.clone(), 0..6)
                .prop_map(|v| RValue::Vector(RVector::from(v))),
            prop::collection::vec(inner.clone(), 0..6).prop_map(|items| {
                let mut set = RSet::new();
                for item in items {
                    set.conj(item);
                }
                RValue::Set(set)
            }),
            prop::collection::vec((inner.clone(), inner.clone()), 0..6).prop_map(|pairs| {
                let mut map = RMap::new();
                for (k, v) in pairs {
                    map.assoc(k, v);
                }
                RValue::Map(map)
            }),
            inner.prop_map(RValue::deferred),
        ]
    })
}

proptest! {
    #![proptest_config(ProptestConfig {
        cases: 256,
        failure_persistence: None,
        ..ProptestConfig::default()
    })]

    #[test]
    fn every_encodable_value_comes_back_as_it_was(values in prop::collection::vec(arb_rvalue(), 0..5)) {
        let back = round_trip(&values);
        prop_assert_eq!(back.len(), values.len());
        for (before, after) in values.iter().zip(&back) {
            prop_assert!(same(before, after), "{before:?}\n  came back as\n{after:?}");
        }
    }
}

#[test]
fn a_deferred_error_held_twice_comes_back_one_value() {
    let error = RValue::deferred(RValue::Str("GONE".into()));
    let in_vector = RValue::Vector(RVector::from(vec![error.clone(), RValue::Long(1)]));
    let back = round_trip(&[error.clone(), in_vector, error]);
    let RValue::DeferredError(first) = &back[0] else {
        panic!("{back:?}")
    };
    let RValue::Vector(items) = &back[1] else {
        panic!("{back:?}")
    };
    let RValue::DeferredError(inside) = items.iter().next().unwrap() else {
        panic!("{back:?}")
    };
    let RValue::DeferredError(third) = &back[2] else {
        panic!("{back:?}")
    };
    assert!(Rc::ptr_eq(first, inside) && Rc::ptr_eq(first, third));
    // Raising one copy raises them all, as before the snapshot.
    assert!(!third.was_raised());
    first.raise();
    assert!(inside.was_raised() && third.was_raised());
}

#[test]
fn two_deferred_errors_alike_stay_two() {
    let a = RValue::deferred(RValue::Long(1));
    let b = RValue::deferred(RValue::Long(1));
    let back = round_trip(&[a, b]);
    let (RValue::DeferredError(a), RValue::DeferredError(b)) = (&back[0], &back[1]) else {
        panic!("{back:?}")
    };
    assert!(!Rc::ptr_eq(a, b));
}

#[test]
fn whether_a_deferred_error_was_raised_is_kept() {
    let error = RValue::deferred(RValue::Nil);
    let RValue::DeferredError(d) = &error else {
        unreachable!()
    };
    d.raise();
    let back = round_trip(&[error]);
    let RValue::DeferredError(d) = &back[0] else {
        panic!("{back:?}")
    };
    assert!(d.was_raised());
}

#[test]
fn a_deferred_error_inside_another_is_written_first() {
    let inner = RValue::deferred(RValue::Long(7));
    let outer = RValue::deferred(RValue::Vector(RVector::from(vec![inner.clone()])));
    let encoded = encode(&[outer.clone(), inner.clone()]).unwrap();
    assert_eq!(encoded["deferred"][0][0], serde_json::json!(7));
    let back = round_trip(&[outer, inner]);
    let RValue::DeferredError(outer) = &back[0] else {
        panic!("{back:?}")
    };
    let RValue::Vector(items) = outer.error() else {
        panic!("{back:?}")
    };
    let (RValue::DeferredError(held), RValue::DeferredError(inner)) =
        (items.iter().next().unwrap(), &back[1])
    else {
        panic!("{back:?}")
    };
    assert!(Rc::ptr_eq(held, inner));
}

#[test]
fn nan_and_the_infinities_have_no_snapshot() {
    for f in [f64::NAN, f64::INFINITY, f64::NEG_INFINITY] {
        let nested = RValue::Vector(RVector::from(vec![RValue::Long(1), RValue::Double(f)]));
        assert_eq!(encode(&[nested]), Err(Unencodable::NonFinite));
        assert_eq!(
            encode(&[RValue::deferred(RValue::Double(f))]),
            Err(Unencodable::NonFinite)
        );
    }
}

#[test]
fn a_damaged_snapshot_is_refused() {
    for bad in [
        serde_json::json!({}),
        serde_json::json!({"values": [], "deferred": [[1]]}),
        serde_json::json!({"values": [{"~d": 0}], "deferred": []}),
        serde_json::json!({"values": [{"~m": [[1]]}], "deferred": []}),
    ] {
        assert!(decode(&bad).is_err(), "{bad}");
    }
}
