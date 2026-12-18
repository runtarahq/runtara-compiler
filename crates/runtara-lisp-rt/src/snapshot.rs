// Copyright (C) 2026 SyncMyOrders Sp. z o.o.
// SPDX-License-Identifier: AGPL-3.0-or-later
//! The values a snapshot holds: the encoding of the values live where a program suspended.
//!
//! A value is in its exact encoding ([`crate::value::encode_exact`]), with two differences:
//!
//! - **A deferred error is carried, with its identity.** Its copies share whether an `@` has
//!   raised it, and a failure no `@` raised fails the `let` that holds it: two copies must
//!   be one after decoding, as they were before. Each deferred error is written once, in a
//!   table, and every place that holds it is `{"~d": index}`.
//! - **What the exact encoding would change is refused.** It writes NaN and the infinities
//!   as `null`, which a record may accept and a snapshot may not: a program restored from
//!   one must hold what it held. Such a value has no snapshot, and the program is replayed.
//!
//! ```json
//! {"values": [1, {"~d": 0}, [{"~d": 0}]], "deferred": [[{"~m": [["code", "GONE"]]}, false]]}
//! ```
//!
//! A deferred error's own error may hold another; the one inside is written first, so an
//! entry refers only to entries before it.

use std::collections::HashMap;
use std::rc::Rc;

use num_bigint::BigInt;
use serde_json::{Map, Number, Value};

use crate::value::{Deferred, RMap, RSet, RValue, ValueError};

/// Why values have no snapshot.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Unencodable {
    /// NaN or an infinity: the exact encoding has no form for it.
    NonFinite,
}

impl std::fmt::Display for Unencodable {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::NonFinite => f.write_str("NaN and infinity have no exact form"),
        }
    }
}

/// `values`, in order, as a snapshot holds them.
pub fn encode(values: &[RValue]) -> Result<Value, Unencodable> {
    let mut encoder = Encoder::default();
    let values = values
        .iter()
        .map(|v| encoder.value(v))
        .collect::<Result<Vec<_>, _>>()?;
    let mut out = Map::new();
    out.insert("values".into(), Value::Array(values));
    out.insert("deferred".into(), Value::Array(encoder.deferred));
    Ok(Value::Object(out))
}

/// The values [`encode`] wrote, with each deferred error shared where it was.
pub fn decode(snapshot: &Value) -> Result<Vec<RValue>, ValueError> {
    let refuse = |why: &str| ValueError(format!("a snapshot's values: {why}"));
    let entries = snapshot
        .get("deferred")
        .and_then(Value::as_array)
        .ok_or_else(|| refuse("no `deferred` table"))?;
    let mut deferred: Vec<Rc<Deferred>> = Vec::with_capacity(entries.len());
    for entry in entries {
        let [error, raised] = entry.as_array().map(Vec::as_slice).unwrap_or_default() else {
            return Err(refuse("a deferred error is [error, raised]"));
        };
        let raised = raised
            .as_bool()
            .ok_or_else(|| refuse("a deferred error's `raised` is a boolean"))?;
        let error = decode_value(error, &deferred)?;
        deferred.push(Deferred::shared(error, raised));
    }
    snapshot
        .get("values")
        .and_then(Value::as_array)
        .ok_or_else(|| refuse("no `values`"))?
        .iter()
        .map(|v| decode_value(v, &deferred))
        .collect()
}

#[derive(Default)]
struct Encoder {
    /// Each deferred error written, by its address: its index in `deferred`.
    seen: HashMap<*const Deferred, usize>,
    deferred: Vec<Value>,
}

fn tagged(tag: &str, x: Value) -> Value {
    let mut obj = Map::new();
    obj.insert(tag.to_string(), x);
    Value::Object(obj)
}

impl Encoder {
    fn value(&mut self, v: &RValue) -> Result<Value, Unencodable> {
        Ok(match v {
            RValue::Nil => Value::Null,
            RValue::Bool(b) => Value::Bool(*b),
            RValue::Long(n) => Value::from(*n),
            RValue::BigInt(n) => tagged("~n", Value::String(n.to_string())),
            RValue::Double(f) => {
                let n = Number::from_f64(*f).ok_or(Unencodable::NonFinite)?;
                if f.fract() == 0.0 && f.abs() >= (1i64 << 53) as f64 {
                    tagged("~f", Value::Number(n))
                } else {
                    Value::Number(n)
                }
            }
            RValue::Str(s) => Value::String(s.to_string()),
            RValue::Vector(items) => Value::Array(
                items
                    .iter()
                    .map(|x| self.value(x))
                    .collect::<Result<_, _>>()?,
            ),
            RValue::Set(set) => tagged(
                "~s",
                Value::Array(
                    set.iter()
                        .into_iter()
                        .map(|x| self.value(x))
                        .collect::<Result<_, _>>()?,
                ),
            ),
            RValue::Map(map) => tagged(
                "~m",
                Value::Array(
                    map.iter()
                        .into_iter()
                        .map(|(k, x)| Ok(Value::Array(vec![self.value(k)?, self.value(x)?])))
                        .collect::<Result<_, _>>()?,
                ),
            ),
            RValue::DeferredError(d) => {
                let key = Rc::as_ptr(d);
                let index = match self.seen.get(&key) {
                    Some(index) => *index,
                    None => {
                        // Its error first: an entry refers only to entries before it.
                        let error = self.value(d.error())?;
                        let index = self.deferred.len();
                        self.deferred
                            .push(Value::Array(vec![error, Value::Bool(d.was_raised())]));
                        self.seen.insert(key, index);
                        index
                    }
                };
                tagged("~d", Value::from(index))
            }
        })
    }
}

fn decode_value(v: &Value, deferred: &[Rc<Deferred>]) -> Result<RValue, ValueError> {
    let refuse = |why: &str| ValueError(format!("a snapshot's values: {why}"));
    let all = |x: &Value| -> Result<Vec<RValue>, ValueError> {
        x.as_array()
            .ok_or_else(|| refuse("a sequence is an array"))?
            .iter()
            .map(|x| decode_value(x, deferred))
            .collect()
    };
    Ok(match v {
        Value::Array(_) => RValue::Vector(all(v)?.into()),
        Value::Object(obj) if obj.len() == 1 => {
            let (tag, x) = obj.iter().next().expect("one entry");
            match tag.as_str() {
                "~d" => {
                    let index = x
                        .as_u64()
                        .and_then(|i| usize::try_from(i).ok())
                        .ok_or_else(|| refuse("a deferred error's index is a number"))?;
                    let d = deferred
                        .get(index)
                        .ok_or_else(|| refuse("a deferred error's index is past the table"))?;
                    RValue::DeferredError(Rc::clone(d))
                }
                "~s" => {
                    let items = all(x)?;
                    let len = items.len();
                    RValue::Set(RSet::from_items(items, len))
                }
                "~m" => {
                    let entries = x.as_array().ok_or_else(|| refuse("a map is an array"))?;
                    let mut pairs = Vec::with_capacity(entries.len());
                    for entry in entries {
                        let [key, value] = entry.as_array().map(Vec::as_slice).unwrap_or_default()
                        else {
                            return Err(refuse("a map entry is [key, value]"));
                        };
                        pairs.push((decode_value(key, deferred)?, decode_value(value, deferred)?));
                    }
                    let len = pairs.len();
                    RValue::Map(RMap::from_pairs(pairs, len))
                }
                "~n" => {
                    let digits = x.as_str().ok_or_else(|| refuse("a bigint is a string"))?;
                    RValue::BigInt(
                        digits
                            .parse::<BigInt>()
                            .map_err(|_| refuse("a bigint is digits"))?,
                    )
                }
                // A whole double past 2^53, and every scalar: as the exact encoding has them.
                _ => crate::value::decode_exact(v)?,
            }
        }
        other => crate::value::decode_exact(other)?,
    })
}
