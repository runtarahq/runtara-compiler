// Copyright (C) 2025 SyncMyOrders Sp. z o.o.
// SPDX-License-Identifier: AGPL-3.0-or-later
//! The language's values, for the pure evaluator.
//!
//! Pure expressions compute on [`RValue`], which has the language's types (long, double, big
//! integer, string, vector, set, map), equality, hashing, iteration order and printing.
//! Values cross into and out of an evaluation as JSON, through [`decode`] and [`encode`]: the
//! boundary rule.

use std::cell::{OnceCell, RefCell};
use std::cmp::Ordering;
use std::collections::HashMap;
use std::hash::{Hash, Hasher};
use std::rc::Rc;

use num_bigint::{BigInt, Sign};
use num_traits::{Signed, ToPrimitive};
use serde_json::{Map, Number, Value};

/// A value of the language.
#[derive(Debug, Clone)]
pub enum RValue {
    Nil,
    Bool(bool),
    Long(i64),
    Double(f64),
    BigInt(BigInt),
    /// A string; a keyword literal `:a` is the string `"a"`. A copy shares the text.
    Str(Rc<str>),
    /// Every sequence: a literal vector, and what `map`, `filter`, `range`, `keys`… give.
    Vector(RVector),
    Set(RSet),
    Map(RMap),
}

/// An error a value operation reports; the evaluator wraps it with the operation's name.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ValueError(pub String);

impl std::fmt::Display for ValueError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.0)
    }
}

type VResult<T> = Result<T, ValueError>;

fn err<T>(message: impl Into<String>) -> VResult<T> {
    Err(ValueError(message.into()))
}

// ============================================================================
// Vectors
// ============================================================================

/// A vector.
///
/// A copy shares its items with what it was copied from, and costs the same however many
/// there are. So does a part of one: [`RVector::slice`] is a view. An item added to the end
/// goes into the shared items in place when nothing was added there before, so building a
/// vector an item at a time costs each item once; otherwise the items are copied first.
/// Nothing a vector holds ever changes under another that shares it: a place is written
/// once. An item put where the vector already has one is kept beside the places, in a map
/// from the place to the item, until there are half as many of those as items: then the
/// vector takes places of its own.
#[derive(Clone, Default)]
pub struct RVector {
    /// The places: those of this vector, any before `start` that a longer one it was cut
    /// from has, and any after its end, written or not.
    cells: Rc<[OnceCell<RValue>]>,
    start: usize,
    len: usize,
    /// The items that stand in for what a place holds, by the place's number.
    replaced: Option<Box<RMap>>,
}

impl RVector {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn len(&self) -> usize {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    pub fn get(&self, index: usize) -> Option<&RValue> {
        if index >= self.len {
            return None;
        }
        let place = self.start + index;
        if let Some(replaced) = &self.replaced
            && let Some(item) = replaced.get(&RValue::Long(place as i64))
        {
            return Some(item);
        }
        self.cells[place].get()
    }

    /// Put `value` where the item at `index` is, which must be within the vector.
    pub fn set(&mut self, index: usize, value: RValue) {
        assert!(index < self.len, "an index within the vector");
        let replaced = self.replaced.get_or_insert_with(Box::default);
        replaced.assoc(RValue::Long((self.start + index) as i64), value);
        if replaced.len() * 2 > self.len.max(8) {
            *self = self.to_vec().into();
        }
    }

    pub fn first(&self) -> Option<&RValue> {
        self.get(0)
    }

    pub fn last(&self) -> Option<&RValue> {
        self.len.checked_sub(1).and_then(|at| self.get(at))
    }

    pub fn iter(&self) -> Items<'_> {
        Items {
            vector: self,
            next: 0,
            end: self.len,
        }
    }

    pub fn to_vec(&self) -> Vec<RValue> {
        self.iter().cloned().collect()
    }

    /// The items from `from` up to `to`, which are held to this vector's length: a view.
    pub fn slice(&self, from: usize, to: usize) -> Self {
        let to = to.min(self.len);
        let from = from.min(to);
        Self {
            cells: Rc::clone(&self.cells),
            start: self.start + from,
            len: to - from,
            replaced: self.replaced.clone(),
        }
    }

    /// Add `value` to the end.
    pub fn push(&mut self, value: RValue) {
        let end = self.start + self.len;
        let value = match self.cells.get(end) {
            // The place after the end is free, unless a vector that shares the places
            // wrote it first.
            Some(cell) => match cell.set(value) {
                Ok(()) => {
                    self.len += 1;
                    return;
                }
                Err(value) => value,
            },
            None => value,
        };
        // No room, or the place is taken: the items go to places of their own, with as
        // many again free.
        let mut cells: Vec<OnceCell<RValue>> = Vec::with_capacity((self.len * 2).max(4));
        cells.extend(self.iter().cloned().map(OnceCell::from));
        cells.push(OnceCell::from(value));
        cells.resize_with(cells.capacity(), OnceCell::new);
        self.cells = cells.into();
        self.start = 0;
        self.len += 1;
        self.replaced = None;
    }
}

/// A vector's items, in order.
pub struct Items<'a> {
    vector: &'a RVector,
    next: usize,
    end: usize,
}

impl<'a> Iterator for Items<'a> {
    type Item = &'a RValue;

    fn next(&mut self) -> Option<&'a RValue> {
        if self.next >= self.end {
            return None;
        }
        self.next += 1;
        self.vector.get(self.next - 1)
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        let left = self.end - self.next;
        (left, Some(left))
    }
}

impl DoubleEndedIterator for Items<'_> {
    fn next_back(&mut self) -> Option<Self::Item> {
        if self.next >= self.end {
            return None;
        }
        self.end -= 1;
        self.vector.get(self.end)
    }
}

impl ExactSizeIterator for Items<'_> {}

impl<'a> IntoIterator for &'a RVector {
    type Item = &'a RValue;
    type IntoIter = Items<'a>;

    fn into_iter(self) -> Items<'a> {
        self.iter()
    }
}

impl From<Vec<RValue>> for RVector {
    fn from(items: Vec<RValue>) -> Self {
        let len = items.len();
        Self {
            cells: items.into_iter().map(OnceCell::from).collect(),
            start: 0,
            len,
            replaced: None,
        }
    }
}

impl FromIterator<RValue> for RVector {
    fn from_iter<I: IntoIterator<Item = RValue>>(items: I) -> Self {
        items.into_iter().collect::<Vec<_>>().into()
    }
}

impl std::ops::Index<usize> for RVector {
    type Output = RValue;

    fn index(&self, index: usize) -> &RValue {
        self.get(index).expect("an index within the vector")
    }
}

impl std::fmt::Debug for RVector {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_list().entries(self.iter()).finish()
    }
}

// ============================================================================
// Keys: hashing (`hasheq`) and equality (`=`)
// ============================================================================

/// A value used as a map key or set member: hashed by [`hasheq`], compared by [`equiv`].
#[derive(Debug, Clone)]
pub struct RKey(pub RValue);

impl PartialEq for RKey {
    fn eq(&self, other: &Self) -> bool {
        equiv(&self.0, &other.0)
    }
}

impl Eq for RKey {}

impl Hash for RKey {
    fn hash<H: Hasher>(&self, state: &mut H) {
        state.write_i32(hasheq(&self.0));
    }
}

/// A map: it iterates in insertion order (a new key goes last; an existing key keeps its place).
///
/// A copy shares its entries with what it was copied from, and costs the same whatever the
/// map holds. The entries are a log that is only added to: `assoc` writes an entry after the
/// last, for a new key or for one the map has, and a map sees the log up to where it was
/// when the map was made. So a map built an entry at a time costs each entry once, and
/// nothing changes under a map that shares the log. Where the log is full, or another map
/// wrote the next place first, the entries a map sees are copied to a log of its own.
#[derive(Clone, Default)]
pub struct RMap {
    log: Rc<Log>,
    /// How much of the log this map sees.
    upto: usize,
    /// How many keys it has.
    count: usize,
}

/// A key, and its value from there on: none where the key was taken out.
type Entry = (RKey, Option<RValue>);

// A key is hashed by what it holds, and what a value holds is written once: a vector's
// places are cells only so that a longer vector can share them.
#[allow(clippy::mutable_key_type)]
#[derive(Default)]
struct Log {
    /// The entries, in the order they were written. A place is written once.
    /// An entry with no value says the key was taken out there.
    cells: Box<[OnceCell<Entry>]>,
    /// Where each key's entries are, in order. Of those a map sees, the last gives the key
    /// its value, and the first since the key was last taken out its place among the keys.
    index: RefCell<HashMap<RKey, Vec<u32>>>,
}

#[allow(clippy::mutable_key_type)]
impl RMap {
    pub fn new() -> Self {
        Self::default()
    }

    /// A map of `entries`, whose keys differ, with room for as many again.
    fn of(entries: Vec<(RKey, RValue)>) -> Self {
        let count = entries.len();
        let mut index: HashMap<RKey, Vec<u32>> = HashMap::with_capacity(count * 2);
        for (at, (key, _)) in entries.iter().enumerate() {
            index.insert(key.clone(), vec![at as u32]);
        }
        let mut cells: Vec<OnceCell<Entry>> = Vec::with_capacity((count + 1) * 2);
        cells.extend(
            entries
                .into_iter()
                .map(|(key, value)| OnceCell::from((key, Some(value)))),
        );
        cells.resize_with(cells.capacity(), OnceCell::new);
        Self {
            log: Rc::new(Log {
                cells: cells.into(),
                index: RefCell::new(index),
            }),
            upto: count,
            count,
        }
    }

    pub fn len(&self) -> usize {
        self.count
    }

    pub fn is_empty(&self) -> bool {
        self.count == 0
    }

    fn entry(&self, at: usize) -> &Entry {
        self.log.cells[at]
            .get()
            .expect("a place of the log a map sees is written")
    }

    /// Of a key's `positions`, where this map has the key among its keys and where its
    /// value is; or `None` when the map does not have the key.
    fn seen(&self, positions: &[u32]) -> Option<(usize, usize)> {
        let mut found = None;
        for at in positions.iter().map(|at| *at as usize) {
            if at >= self.upto {
                break;
            }
            found = match (&self.entry(at).1, found) {
                (None, _) => None,
                (Some(_), None) => Some((at, at)),
                (Some(_), Some((place, _))) => Some((place, at)),
            };
        }
        found
    }

    pub fn get(&self, key: &RValue) -> Option<&RValue> {
        let (_, at) = {
            let index = self.log.index.borrow();
            self.seen(index.get(&RKey(key.clone()))?)?
        };
        self.entry(at).1.as_ref()
    }

    pub fn contains(&self, key: &RValue) -> bool {
        self.get(key).is_some()
    }

    /// Write `entry` after the last this map sees, when that place is free. It is not when
    /// the log is full or another map wrote there first: then the entry is given back.
    fn write(&mut self, entry: Entry) -> Option<Entry> {
        let Some(cell) = self.log.cells.get(self.upto) else {
            return Some(entry);
        };
        if let Err(entry) = cell.set(entry) {
            return Some(entry);
        }
        self.log
            .index
            .borrow_mut()
            .entry(self.entry(self.upto).0.clone())
            .or_default()
            .push(self.upto as u32);
        self.upto += 1;
        None
    }

    /// `assoc`: an existing key keeps its place; a new one is added last.
    pub fn assoc(&mut self, key: RValue, value: RValue) {
        let new = !self.contains(&key);
        if let Some(entry) = self.write((RKey(key), Some(value))) {
            // The entries this map sees go to a log of its own, which has room.
            *self = Self::of(self.owned());
            let left = self.write(entry);
            debug_assert!(left.is_none(), "a new log has room");
        }
        self.count += usize::from(new);
    }

    /// `dissoc`: the rest keep their order.
    pub fn dissoc(&mut self, key: &RValue) {
        if !self.contains(key) {
            return;
        }
        match self.write((RKey(key.clone()), None)) {
            None => self.count -= 1,
            Some((gone, _)) => {
                let mut entries = self.owned();
                entries.retain(|(key, _)| *key != gone);
                *self = Self::of(entries);
            }
        }
    }

    fn owned(&self) -> Vec<(RKey, RValue)> {
        self.iter()
            .into_iter()
            .map(|(key, value)| (RKey(key.clone()), value.clone()))
            .collect()
    }

    /// The entries in insertion order.
    pub fn iter(&self) -> Vec<(&RValue, &RValue)> {
        // With an entry for each key, the log is the entries.
        if self.upto == self.count {
            return (0..self.upto)
                .filter_map(|at| {
                    let (key, value) = self.entry(at);
                    Some((&key.0, value.as_ref()?))
                })
                .collect();
        }
        let index = self.log.index.borrow();
        let mut out = Vec::with_capacity(self.count);
        for at in 0..self.upto {
            let (key, _) = self.entry(at);
            let Some((place, latest)) = self.seen(&index[key]) else {
                continue;
            };
            if place != at {
                continue;
            }
            if let Some(value) = &self.entry(latest).1 {
                out.push((&key.0, value));
            }
        }
        out
    }
}

impl std::fmt::Debug for RMap {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_map().entries(self.iter()).finish()
    }
}

/// A set: it iterates in insertion order. It is a map's keys, and shares them with its
/// copies as a map does: a member is added without copying the rest.
#[derive(Debug, Clone, Default)]
pub struct RSet {
    members: RMap,
}

impl RSet {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn len(&self) -> usize {
        self.members.len()
    }

    pub fn is_empty(&self) -> bool {
        self.members.is_empty()
    }

    pub fn contains(&self, value: &RValue) -> bool {
        self.members.contains(value)
    }

    pub fn conj(&mut self, value: RValue) {
        if !self.members.contains(&value) {
            self.members.assoc(value, RValue::Nil);
        }
    }

    pub fn disj(&mut self, value: &RValue) {
        self.members.dissoc(value);
    }

    pub fn iter(&self) -> Vec<&RValue> {
        self.members
            .iter()
            .into_iter()
            .map(|(member, _)| member)
            .collect()
    }
}

// ============================================================================
// `=`
// ============================================================================

/// `=`: numbers compare by value (`(= 1 1.0)` holds), vectors with equal elements are equal,
/// and sets and maps compare without regard to order.
pub fn equiv(a: &RValue, b: &RValue) -> bool {
    use RValue::*;
    match (a, b) {
        (Nil, Nil) => true,
        (Bool(x), Bool(y)) => x == y,
        (Long(x), Long(y)) => x == y,
        (Long(x), BigInt(y)) | (BigInt(y), Long(x)) => y == &num_bigint::BigInt::from(*x),
        (BigInt(x), BigInt(y)) => x == y,
        (Double(x), Double(y)) => x == y,
        // Numbers compare by value: `(= 1 1.0)` holds.
        (Long(x), Double(y)) | (Double(y), Long(x)) => {
            whole_double(*y).is_some_and(|w| w == num_bigint::BigInt::from(*x))
        }
        (BigInt(x), Double(y)) | (Double(y), BigInt(x)) => {
            whole_double(*y).is_some_and(|w| &w == x)
        }
        (Str(x), Str(y)) => x == y,
        (Vector(x), Vector(y)) => x.len() == y.len() && x.iter().zip(y).all(|(p, q)| equiv(p, q)),
        (Map(x), Map(y)) => {
            x.len() == y.len()
                && x.iter()
                    .into_iter()
                    .all(|(k, v)| y.get(k).is_some_and(|w| equiv(v, w)))
        }
        (Set(x), Set(y)) => x.len() == y.len() && x.iter().into_iter().all(|k| y.contains(k)),
        _ => false,
    }
}

/// The integer a finite whole double is, for comparing it with an integer by value.
fn whole_double(f: f64) -> Option<num_bigint::BigInt> {
    use num_traits::FromPrimitive;
    (f.is_finite() && f.fract() == 0.0)
        .then(|| num_bigint::BigInt::from_f64(f))
        .flatten()
}

// ============================================================================
// `hasheq` (Murmur3): the hash of a map key or set member, consistent with `=`
// ============================================================================

const C1: u32 = 0xcc9e_2d51;
const C2: u32 = 0x1b87_3593;

fn mix_k1(k1: u32) -> u32 {
    k1.wrapping_mul(C1).rotate_left(15).wrapping_mul(C2)
}

fn mix_h1(h1: u32, k1: u32) -> u32 {
    (h1 ^ k1)
        .rotate_left(13)
        .wrapping_mul(5)
        .wrapping_add(0xe654_6b64)
}

fn fmix(mut h1: u32, length: u32) -> u32 {
    h1 ^= length;
    h1 ^= h1 >> 16;
    h1 = h1.wrapping_mul(0x85eb_ca6b);
    h1 ^= h1 >> 13;
    h1 = h1.wrapping_mul(0xc2b2_ae35);
    h1 ^= h1 >> 16;
    h1
}

fn hash_int(input: i32) -> i32 {
    if input == 0 {
        return 0;
    }
    fmix(mix_h1(0, mix_k1(input as u32)), 4) as i32
}

fn hash_long(input: i64) -> i32 {
    if input == 0 {
        return 0;
    }
    let low = input as u32;
    let high = ((input as u64) >> 32) as u32;
    let h1 = mix_h1(mix_h1(0, mix_k1(low)), mix_k1(high));
    fmix(h1, 8) as i32
}

/// Java's `String.hashCode`, over UTF-16 code units.
fn java_string_hash(s: &str) -> i32 {
    s.encode_utf16().fold(0i32, |h, unit| {
        h.wrapping_mul(31).wrapping_add(i32::from(unit))
    })
}

fn mix_coll_hash(hash: i32, count: u32) -> i32 {
    fmix(mix_h1(0, mix_k1(hash as u32)), count) as i32
}

fn hash_ordered<'a>(items: impl Iterator<Item = &'a RValue>) -> i32 {
    let mut hash = 1i32;
    let mut n = 0u32;
    for item in items {
        hash = hash.wrapping_mul(31).wrapping_add(hasheq(item));
        n += 1;
    }
    mix_coll_hash(hash, n)
}

fn hash_unordered(hashes: impl Iterator<Item = i32>) -> i32 {
    let mut hash = 0i32;
    let mut n = 0u32;
    for h in hashes {
        hash = hash.wrapping_add(h);
        n += 1;
    }
    mix_coll_hash(hash, n)
}

/// Java's `BigInteger.hashCode`.
fn big_integer_hash(n: &BigInt) -> i32 {
    let (sign, digits) = n.to_u32_digits();
    // Java's magnitude array is big-endian ints.
    let mut h: i32 = 0;
    for d in digits.iter().rev() {
        h = (i64::from(h).wrapping_mul(31).wrapping_add(i64::from(*d))) as i32;
    }
    match sign {
        Sign::Minus => h.wrapping_neg(),
        _ => h,
    }
}

/// `hash`.
pub fn hasheq(v: &RValue) -> i32 {
    match v {
        RValue::Nil => 0,
        RValue::Bool(true) => 1231,
        RValue::Bool(false) => 1237,
        RValue::Long(n) => hash_long(*n),
        RValue::BigInt(n) => match n.to_i64() {
            Some(small) => hash_long(small),
            None => big_integer_hash(n),
        },
        // A whole double hashes as the integer it equals (`=` compares numbers by value).
        RValue::Double(f) => match whole_double(*f) {
            Some(n) => match n.to_i64() {
                Some(small) => hash_long(small),
                None => big_integer_hash(&n),
            },
            None => {
                let bits = f.to_bits();
                (bits ^ (bits >> 32)) as i32
            }
        },
        RValue::Str(s) => hash_int(java_string_hash(s)),
        RValue::Vector(items) => hash_ordered(items.iter()),
        RValue::Set(set) => hash_unordered(set.iter().into_iter().map(hasheq)),
        RValue::Map(map) => hash_unordered(
            map.iter()
                .into_iter()
                .map(|(k, v)| hash_ordered([k, v].into_iter())),
        ),
    }
}

// ============================================================================
// `compare`
// ============================================================================

fn type_name(v: &RValue) -> &'static str {
    match v {
        RValue::Nil => "nil",
        RValue::Bool(_) => "boolean",
        RValue::Long(_) | RValue::BigInt(_) => "integer",
        RValue::Double(_) => "double",
        RValue::Str(_) => "string",
        RValue::Vector(_) => "vector",
        RValue::Set(_) => "set",
        RValue::Map(_) => "map",
    }
}

impl RValue {
    pub fn type_name(&self) -> &'static str {
        type_name(self)
    }

    /// truthiness: only `nil` and `false` are falsy.
    pub fn truthy(&self) -> bool {
        !matches!(self, RValue::Nil | RValue::Bool(false))
    }

    pub fn is_number(&self) -> bool {
        matches!(
            self,
            RValue::Long(_) | RValue::Double(_) | RValue::BigInt(_)
        )
    }
}

/// Numeric comparison across longs, doubles and big integers (`Numbers.compare`).
pub fn compare_numbers(a: &RValue, b: &RValue) -> VResult<Ordering> {
    use RValue::*;
    Ok(match (a, b) {
        (Long(x), Long(y)) => x.cmp(y),
        (Long(x), BigInt(y)) => num_bigint::BigInt::from(*x).cmp(y),
        (BigInt(x), Long(y)) => x.cmp(&num_bigint::BigInt::from(*y)),
        (BigInt(x), BigInt(y)) => x.cmp(y),
        (x, y) if x.is_number() && y.is_number() => {
            let (p, q) = (to_f64(x), to_f64(y));
            p.partial_cmp(&q).unwrap_or(Ordering::Equal)
        }
        _ => {
            return err(format!(
                "cannot compare {} with {}",
                type_name(a),
                type_name(b)
            ));
        }
    })
}

pub fn to_f64(v: &RValue) -> f64 {
    match v {
        RValue::Long(n) => *n as f64,
        RValue::Double(f) => *f,
        RValue::BigInt(n) => n.to_f64().unwrap_or(f64::NAN),
        _ => f64::NAN,
    }
}

fn compare_utf16(a: &str, b: &str) -> Ordering {
    a.encode_utf16().cmp(b.encode_utf16())
}

/// `compare`: numbers, strings (by UTF-16 code units), booleans,
/// `nil` (lowest) and vectors (by length, then element by element). Anything else, or two
/// values of different types, cannot be compared.
pub fn compare(a: &RValue, b: &RValue) -> VResult<Ordering> {
    use RValue::*;
    match (a, b) {
        (Nil, Nil) => Ok(Ordering::Equal),
        (Nil, _) => Ok(Ordering::Less),
        (_, Nil) => Ok(Ordering::Greater),
        (x, y) if x.is_number() => compare_numbers(x, y),
        (Str(x), Str(y)) => Ok(compare_utf16(x, y)),
        (Bool(x), Bool(y)) => Ok(x.cmp(y)),
        (Vector(x), Vector(y)) => {
            if x.len() != y.len() {
                return Ok(x.len().cmp(&y.len()));
            }
            for (p, q) in x.iter().zip(y) {
                let o = compare(p, q)?;
                if o != Ordering::Equal {
                    return Ok(o);
                }
            }
            Ok(Ordering::Equal)
        }
        _ => err(format!(
            "cannot compare {} with {}",
            type_name(a),
            type_name(b)
        )),
    }
}

// ============================================================================
// Printing: `str` and `pr-str`
// ============================================================================

/// A double as Java's `Double.toString` writes it: plain for 10⁻³ ≤ |x| < 10⁷, otherwise
/// `d.dddE±n`, always with a fractional digit.
pub fn java_double(f: f64) -> String {
    if f == 0.0 {
        return if f.is_sign_negative() { "-0.0" } else { "0.0" }.to_string();
    }
    let abs = f.abs();
    if (1e-3..1e7).contains(&abs) {
        let s = format!("{f}");
        return if s.contains('.') { s } else { format!("{s}.0") };
    }
    let s = format!("{f:e}");
    let (mantissa, exponent) = s.split_once('e').unwrap_or((&s, "0"));
    let mantissa = if mantissa.contains('.') {
        mantissa.to_string()
    } else {
        format!("{mantissa}.0")
    };
    format!("{mantissa}E{exponent}")
}

fn pr_string_into(out: &mut String, s: &str) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\t' => out.push_str("\\t"),
            '\r' => out.push_str("\\r"),
            '\u{c}' => out.push_str("\\f"),
            '\u{8}' => out.push_str("\\b"),
            c => out.push(c),
        }
    }
    out.push('"');
}

/// `pr-str`: the readable form.
pub fn pr_str(v: &RValue) -> String {
    let mut out = String::new();
    pr_into(&mut out, v);
    out
}

fn pr_into(out: &mut String, v: &RValue) {
    match v {
        RValue::Nil => out.push_str("nil"),
        RValue::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
        RValue::Long(n) => out.push_str(&n.to_string()),
        RValue::BigInt(n) => {
            out.push_str(&n.to_string());
            out.push('N');
        }
        RValue::Double(f) => out.push_str(&java_double(*f)),
        RValue::Str(s) => pr_string_into(out, s),
        RValue::Vector(items) => pr_seq(out, "[", items.iter(), "]"),
        RValue::Set(set) => pr_seq(out, "#{", set.iter().into_iter(), "}"),
        RValue::Map(map) => {
            out.push('{');
            for (i, (k, val)) in map.iter().into_iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                pr_into(out, k);
                out.push(' ');
                pr_into(out, val);
            }
            out.push('}');
        }
    }
}

fn pr_seq<'a>(out: &mut String, open: &str, items: impl Iterator<Item = &'a RValue>, close: &str) {
    out.push_str(open);
    for (i, item) in items.enumerate() {
        if i > 0 {
            out.push(' ');
        }
        pr_into(out, item);
    }
    out.push_str(close);
}

/// `str` of one value: strings as they are, `nil` as nothing, big
/// integers without `N`, collections in their readable form.
pub fn str_of(v: &RValue) -> VResult<String> {
    Ok(match v {
        RValue::Nil => String::new(),
        RValue::Str(s) => s.clone().to_string(),
        RValue::BigInt(n) => n.to_string(),
        other => pr_str(other),
    })
}

// ============================================================================
// The JSON boundary
// ============================================================================

/// JSON → value: object keys become string keys, inserted in code-point order (`serde_json`'s
/// map order), whole numbers become
/// longs (big integers when they don't fit), other numbers doubles, arrays vectors.
pub fn decode(v: &Value) -> VResult<RValue> {
    decode_with(v, true)
}

/// [`decode`] for a literal the compiler wrote: its doubles are doubles, never damaged integers.
pub fn decode_literal(v: &Value) -> VResult<RValue> {
    decode_with(v, false)
}

fn decode_with(v: &Value, from_input: bool) -> VResult<RValue> {
    Ok(match v {
        Value::Null => RValue::Nil,
        Value::Bool(b) => RValue::Bool(*b),
        Value::Number(n) if from_input => decode_number(n)?,
        Value::Number(n) => match (n.as_i64(), n.as_u64()) {
            (Some(i), _) => RValue::Long(i),
            (None, Some(u)) => RValue::BigInt(BigInt::from(u)),
            _ => RValue::Double(n.as_f64().unwrap_or(f64::NAN)),
        },
        Value::String(s) => RValue::Str(s.clone().into()),
        Value::Array(items) => RValue::Vector(
            items
                .iter()
                .map(|i| decode_with(i, from_input))
                .collect::<VResult<_>>()?,
        ),
        Value::Object(obj) if carried_exact(v).is_some() => {
            decode_exact(carried_exact(v).expect("checked"))?
        }
        Value::Object(obj) => {
            let mut map = RMap::new();
            for (k, val) in obj {
                map.assoc(RValue::Str(k.clone().into()), decode_with(val, from_input)?);
            }
            RValue::Map(map)
        }
    })
}

/// 2⁶³: the first magnitude a long cannot hold.
const LONG_LIMIT: f64 = 9_223_372_036_854_775_808.0;

fn decode_number(n: &Number) -> VResult<RValue> {
    if let Some(i) = n.as_i64() {
        return Ok(RValue::Long(i));
    }
    if let Some(u) = n.as_u64() {
        return Ok(RValue::BigInt(BigInt::from(u)));
    }
    match n.as_f64() {
        // The platform parses JSON without arbitrary precision: an integer beyond 64 bits arrives
        // as a double, already rounded. Such a double cannot be told from one written as a
        // double, and the integer it stood for is lost, so it is refused.
        Some(f) if f.fract() == 0.0 && f.abs() >= LONG_LIMIT => err(format!(
            "the number {} may be an integer too large to arrive intact (beyond 64 bits)",
            java_double(f)
        )),
        Some(f) => Ok(RValue::Double(f)),
        None => Ok(RValue::Nil),
    }
}

/// The JSON text of a map key: a string as it is, `nil` as `""`, anything else as `str` does.
fn key_text(k: &RValue) -> VResult<String> {
    Ok(match k {
        RValue::Str(s) => s.clone().to_string(),
        RValue::Nil => String::new(),
        other => str_of(other)?,
    })
}

/// Value → JSON: sets as arrays, map keys as [`key_text`]. Two keys that write the same text are
/// refused rather than letting the last one win.
pub fn encode(v: &RValue) -> VResult<Value> {
    Ok(match v {
        RValue::Nil => Value::Null,
        RValue::Bool(b) => Value::Bool(*b),
        RValue::Long(n) => Value::from(*n),
        RValue::BigInt(n) => {
            if let Some(i) = n.to_i64() {
                Value::from(i)
            } else if let Some(u) = n.to_u64() {
                Value::from(u)
            } else {
                return err(format!(
                    "the integer {n} is too large to pass on as JSON here (beyond 64 bits)"
                ));
            }
        }
        RValue::Double(f) => match Number::from_f64(*f) {
            Some(n) => Value::Number(n),
            None => return err("NaN and infinity have no JSON form"),
        },
        RValue::Str(s) => Value::String(s.clone().to_string()),
        RValue::Vector(items) => Value::Array(items.iter().map(encode).collect::<VResult<_>>()?),
        RValue::Set(set) => {
            Value::Array(set.iter().into_iter().map(encode).collect::<VResult<_>>()?)
        }
        RValue::Map(map) => {
            let mut obj = Map::new();
            for (k, val) in map.iter() {
                let text = key_text(k)?;
                if obj.insert(text.clone(), encode(val)?).is_some() {
                    return err(format!(
                        "two keys of this map both write the JSON key \"{text}\""
                    ));
                }
            }
            Value::Object(obj)
        }
    })
}

/// A big integer, narrowed to a long when it fits (results of mixed arithmetic stay big).
pub fn big(n: BigInt) -> RValue {
    RValue::BigInt(n)
}

/// `n` as an exact integer (a long or a big integer that fits), if it is one.
pub fn as_i64(v: &RValue) -> Option<i64> {
    match v {
        RValue::Long(n) => Some(*n),
        RValue::BigInt(n) => n.to_i64(),
        _ => None,
    }
}

/// A whole number as an `i64`, for a function that takes an instant or a count: an integer, or
/// a double with no fraction. A magnitude an `i64` cannot hold saturates, and is then out of
/// range for whatever takes it.
pub fn whole_i64(v: &RValue) -> Option<i64> {
    match v {
        RValue::Long(n) => Some(*n),
        RValue::BigInt(n) => {
            Some(
                n.to_i64()
                    .unwrap_or(if n.is_negative() { i64::MIN } else { i64::MAX }),
            )
        }
        RValue::Double(f) if f.is_finite() && f.fract() == 0.0 => Some(*f as i64),
        _ => None,
    }
}

pub fn is_integer(v: &RValue) -> bool {
    matches!(v, RValue::Long(_) | RValue::BigInt(_))
}

pub fn bigint_of(v: &RValue) -> Option<BigInt> {
    match v {
        RValue::Long(n) => Some(BigInt::from(*n)),
        RValue::BigInt(n) => Some(n.clone()),
        _ => None,
    }
}

/// Most decimal places `(math/round x places)` takes: a double holds about 15 significant
/// digits.
pub const MAX_ROUND_PLACES: i64 = 15;

/// `x` rounded to `places` decimal places, halves toward +inf as `(math/round x)` does. It
/// rounds the digits `x` prints as (its shortest exact form), so `1.005` to 2 places is `1.01`,
/// though the double nearest 1.005 is a little below it.
pub fn round_to_places(x: f64, places: u32) -> f64 {
    if !x.is_finite() {
        return x;
    }
    let text = format!("{}", x.abs());
    let (whole, frac) = text.split_once('.').unwrap_or((text.as_str(), ""));
    let places = places as usize;
    if frac.len() <= places {
        return x;
    }
    let mut kept: BigInt = format!("{whole}{}", &frac[..places])
        .parse()
        .expect("decimal digits");
    let next = frac.as_bytes()[places] - b'0';
    let rest = frac[places + 1..].bytes().any(|b| b != b'0');
    // Toward +inf: a positive half goes up, a negative half goes toward zero.
    if (x >= 0.0 && next >= 5) || (x < 0.0 && (next > 5 || (next == 5 && rest))) {
        kept += 1;
    }
    let magnitude: f64 = format!("{kept}e-{places}").parse().expect("a decimal");
    if x < 0.0 && magnitude != 0.0 {
        -magnitude
    } else {
        magnitude
    }
}

pub fn big_abs(n: &BigInt) -> BigInt {
    n.abs()
}

// ============================================================================
// Carrying a value between steps
// ============================================================================
//
// A value a workflow computes is handed from one compiled step to the next, and kept in
// checkpoints, as JSON. JSON has no sets, sorts an object's keys and has only string keys, so
// a value holding a set, or a map whose keys are out of that order or not strings, would come
// back different from what the step computed.
// [`carry`] writes such a value as a wrapper that also holds it exactly:
// `{"$runtara:exact": <exact>, "$runtara:json": <the JSON>}`. [`decode`] reads the exact form
// wherever it meets a wrapper; whatever reads plain JSON (a path into it, an agent's input, the
// run's output) reads the `"$runtara:json"` side, or [`plain`] strips the wrappers.

/// The key of a carried value's exact form.
pub const CARRIED_EXACT_KEY: &str = "$runtara:exact";
/// The key of a carried value's JSON form.
pub const CARRIED_JSON_KEY: &str = "$runtara:json";

/// The exact form, if `v` is a carried-value wrapper.
pub fn carried_exact(v: &Value) -> Option<&Value> {
    let obj = v.as_object()?;
    if obj.len() != 2 || !obj.contains_key(CARRIED_JSON_KEY) {
        return None;
    }
    obj.get(CARRIED_EXACT_KEY)
}

/// The JSON form, if `v` is a carried-value wrapper.
pub fn carried_json(v: &Value) -> Option<&Value> {
    carried_exact(v)?;
    v.get(CARRIED_JSON_KEY)
}

/// `v` as JSON to hand to the next step: its plain JSON when that decodes back to the same
/// value, else a wrapper that also holds it exactly.
pub fn carry(v: &RValue) -> VResult<Value> {
    let json = encode(v)?;
    if decode(&json).is_ok_and(|back| identical(&back, v)) {
        return Ok(json);
    }
    let mut wrapper = Map::new();
    wrapper.insert(CARRIED_EXACT_KEY.to_string(), encode_exact(v));
    wrapper.insert(CARRIED_JSON_KEY.to_string(), json);
    Ok(Value::Object(wrapper))
}

/// `v` with every carried-value wrapper replaced by its JSON form: what leaves the workflow.
pub fn plain(v: Value) -> Value {
    if let Some(json) = carried_json(&v) {
        return plain(json.clone());
    }
    match v {
        Value::Array(items) => Value::Array(items.into_iter().map(plain).collect()),
        Value::Object(obj) => Value::Object(obj.into_iter().map(|(k, x)| (k, plain(x))).collect()),
        other => other,
    }
}

/// The child a path segment names in a carried value: a wrapper again when the child needs
/// one. `None` when the segment names nothing.
pub fn carried_child(v: &Value, segment: &str) -> Option<Value> {
    let exact = decode_exact(carried_exact(v)?).ok()?;
    let child = match &exact {
        RValue::Map(map) => map
            .iter()
            .into_iter()
            .find(|(k, _)| key_text(k).is_ok_and(|t| t == segment))
            .map(|(_, x)| x.clone()),
        RValue::Vector(items) => items.get(segment.parse::<usize>().ok()?).cloned(),
        RValue::Set(set) => set
            .iter()
            .get(segment.parse::<usize>().ok()?)
            .map(|x| (*x).clone()),
        _ => None,
    }?;
    carry(&child).ok()
}

/// The elements of a carried collection (a vector or set), each carried; `None` when `v` is not
/// a carried collection.
pub fn carried_items(v: &Value) -> Option<Vec<Value>> {
    let items = match decode_exact(carried_exact(v)?).ok()? {
        RValue::Vector(items) => items,
        RValue::Set(set) => set.iter().into_iter().cloned().collect(),
        _ => return None,
    };
    items.iter().map(|i| carry(i).ok()).collect()
}

/// Whether `a` and `b` are the same value, collection kind and order included. Stricter than
/// `=` on collections; integers compare by value (a big integer that fits comes back a long).
fn identical(a: &RValue, b: &RValue) -> bool {
    use RValue::*;
    match (a, b) {
        (Nil, Nil) => true,
        (Bool(x), Bool(y)) => x == y,
        (Long(_) | BigInt(_), Long(_) | BigInt(_)) => equiv(a, b),
        (Double(x), Double(y)) => x.to_bits() == y.to_bits(),
        (Str(x), Str(y)) => x == y,
        (Vector(x), Vector(y)) => {
            x.len() == y.len() && x.iter().zip(y).all(|(p, q)| identical(p, q))
        }
        (Set(x), Set(y)) => {
            let (x, y) = (x.iter(), y.iter());
            x.len() == y.len() && x.iter().zip(&y).all(|(p, q)| identical(p, q))
        }
        (Map(x), Map(y)) => {
            let (xs, ys) = (x.iter(), y.iter());
            xs.len() == ys.len()
                && xs
                    .iter()
                    .zip(&ys)
                    .all(|((k1, v1), (k2, v2))| identical(k1, k2) && identical(v1, v2))
        }
        _ => false,
    }
}

/// A value's exact form. Strings, numbers, booleans and `nil` are their JSON; a vector is an
/// array; a set is `{"~s": [...]}` and a map `{"~m": [[k, v], ...]}` in insertion order. Only
/// what [`encode`] accepts is carried, so a number here always has a JSON form.
pub fn encode_exact(v: &RValue) -> Value {
    let tagged = |tag: &str, x: Value| {
        let mut obj = Map::new();
        obj.insert(tag.to_string(), x);
        Value::Object(obj)
    };
    let all = |items: &RVector| Value::Array(items.iter().map(encode_exact).collect());
    match v {
        RValue::Nil => Value::Null,
        RValue::Bool(b) => Value::Bool(*b),
        RValue::Long(n) => Value::from(*n),
        RValue::BigInt(n) => tagged("~n", Value::String(n.to_string())),
        RValue::Double(f) => {
            if !f.is_finite() {
                Value::Null
            } else if f.fract() == 0.0 && f.abs() >= (1i64 << 53) as f64 {
                Number::from_f64(*f).map_or(Value::Null, |n| tagged("~f", Value::Number(n)))
            } else {
                Number::from_f64(*f).map_or(Value::Null, Value::Number)
            }
        }
        RValue::Str(s) => Value::String(s.clone().to_string()),
        RValue::Vector(items) => all(items),
        RValue::Set(set) => tagged(
            "~s",
            Value::Array(set.iter().into_iter().map(encode_exact).collect()),
        ),
        RValue::Map(map) => {
            let entries = map
                .iter()
                .into_iter()
                .map(|(k, x)| Value::Array(vec![encode_exact(k), encode_exact(x)]))
                .collect();
            let mut obj = Map::new();
            obj.insert("~m".to_string(), Value::Array(entries));
            Value::Object(obj)
        }
    }
}

/// The value [`encode_exact`] wrote.
pub fn decode_exact(v: &Value) -> VResult<RValue> {
    let items = |x: &Value| -> VResult<Vec<RValue>> {
        x.as_array()
            .ok_or_else(|| ValueError("a carried sequence must be an array".into()))?
            .iter()
            .map(decode_exact)
            .collect()
    };
    Ok(match v {
        Value::Null => RValue::Nil,
        Value::Bool(b) => RValue::Bool(*b),
        Value::Number(n) => decode_number(n)?,
        Value::String(s) => RValue::Str(s.clone().into()),
        Value::Array(_) => RValue::Vector(items(v)?.into()),
        Value::Object(obj) => {
            if obj.len() == 1
                && let Some(s) = obj.get("~n").and_then(Value::as_str)
            {
                let big = s
                    .parse::<BigInt>()
                    .map_err(|_| ValueError(format!("invalid carried bigint `{s}`")))?;
                return Ok(RValue::BigInt(big));
            }
            if obj.len() == 1
                && let Some(f) = obj.get("~f").and_then(Value::as_f64)
            {
                return Ok(RValue::Double(f));
            }
            if let Some(entries) = obj.get("~m") {
                let mut map = RMap::new();
                for entry in entries
                    .as_array()
                    .ok_or_else(|| ValueError("a carried map must be an array".into()))?
                {
                    let [k, x] = entry.as_array().map(Vec::as_slice).unwrap_or_default() else {
                        return err("a carried map entry must be [key, value]");
                    };
                    map.assoc(decode_exact(k)?, decode_exact(x)?);
                }
                return Ok(RValue::Map(map));
            }
            let Some(x) = obj.get("~s").filter(|_| obj.len() == 1) else {
                return err(
                    "a carried object is a set (`~s`), a map (`~m`), a bigint (`~n`), or a float (`~f`)",
                );
            };
            let mut set = RSet::new();
            for item in items(x)? {
                set.conj(item);
            }
            RValue::Set(set)
        }
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn long(n: i64) -> RValue {
        RValue::Long(n)
    }

    #[test]
    fn hashes_are_stable() {
        // The hashes of (hash 1) (hash "a") (hash 1.5)
        // (hash true) (hash [1 2]) (hash #{1 2}) (hash {"a" 1}) (hash -0.0)
        // (hash 12345678901234567890N) (hash "héllo👍") (hash nil).
        let kw = |s: &str| RValue::Str(s.to_string().into());
        let mut set = RSet::new();
        set.conj(long(1));
        set.conj(long(2));
        let mut map = RMap::new();
        map.assoc(kw("a"), long(1));
        let cases: [(RValue, i32); 11] = [
            (long(1), 1_392_991_556),
            (RValue::Str("a".into()), 1_455_541_201),
            (RValue::Double(1.5), 1_073_217_536),
            (RValue::Bool(true), 1231),
            (RValue::Vector(vec![long(1), long(2)].into()), 156_247_261),
            (RValue::Set(set), 460_223_544),
            (RValue::Map(map), -206_765_979),
            (RValue::Double(-0.0), 0),
            (
                RValue::BigInt("12345678901234567890".parse().unwrap()),
                -1_436_577_082,
            ),
            (RValue::Str("héllo👍".into()), 1_075_213_704),
            (RValue::Nil, 0),
        ];
        for (v, want) in cases {
            assert_eq!(hasheq(&v), want, "{}", pr_str(&v));
        }
    }

    #[test]
    fn sets_and_maps_iterate_in_insertion_order() {
        let mut set = RSet::new();
        for v in [long(3), long(1), long(2), long(1)] {
            set.conj(v);
        }
        let items: Vec<i64> = set.iter().into_iter().filter_map(as_i64).collect();
        assert_eq!(items, vec![3, 1, 2]);
        let mut map = RMap::new();
        for i in (0..12).rev() {
            map.assoc(long(i), long(i));
        }
        map.assoc(long(5), long(50));
        let keys: Vec<i64> = map
            .iter()
            .into_iter()
            .filter_map(|(k, _)| as_i64(k))
            .collect();
        assert_eq!(keys, (0..12).rev().collect::<Vec<_>>());
    }

    #[test]
    fn the_json_boundary_keeps_integers_exact_or_refuses() {
        // Up to 2^64 an integer arrives exactly (a big integer past the long range).
        let big: Value = serde_json::from_str("12345678901234567890").unwrap();
        assert_eq!(pr_str(&decode(&big).unwrap()), "12345678901234567890N");
        // Past it the platform's JSON parser has already rounded it to a double, which cannot be
        // told from a double: refused, not passed on changed.
        let damaged: Value = serde_json::from_str("123456789012345678901234567890").unwrap();
        assert!(decode(&damaged).is_err());
        // A literal the compiler wrote is a double, as written.
        assert_eq!(
            pr_str(&decode_literal(&damaged).unwrap()),
            "1.2345678901234568E29"
        );
        // Every double from 2^63 up is integral, so every one of them is refused; below, doubles
        // pass.
        assert!(decode(&serde_json::json!(1.5e300)).is_err());
        assert_eq!(
            pr_str(&decode(&serde_json::json!(1.5e18)).unwrap()),
            "1.5E18"
        );
    }

    #[test]
    fn doubles_print_as_java() {
        assert_eq!(java_double(1.0), "1.0");
        assert_eq!(java_double(1e20), "1.0E20");
        assert_eq!(java_double(1e-6), "1.0E-6");
        assert_eq!(java_double(0.001), "0.001");
        assert_eq!(java_double(1234567.5), "1234567.5");
        assert_eq!(java_double(1e7), "1.0E7");
        assert_eq!(java_double(9999999.0), "9999999.0");
        assert_eq!(java_double(1.2345678901234567e19), "1.2345678901234567E19");
        assert_eq!(java_double(-0.0), "-0.0");
    }

    #[test]
    fn a_carried_value_comes_back_as_it_was() {
        let kw = |s: &str| RValue::Str(s.to_string().into());
        let mut small = RMap::new();
        small.assoc(kw("z"), RValue::Long(1));
        small.assoc(RValue::Str("a".into()), kw("x/y"));
        let mut big = RMap::new();
        for i in 0..10 {
            big.assoc(kw(&format!("k{i}")), RValue::Long(i));
        }
        big.dissoc(&kw("k0"));
        big.dissoc(&kw("k1"));
        let mut set = RSet::new();
        for i in [3, 1, 2] {
            set.conj(RValue::Long(i));
        }
        for v in [
            RValue::Map(small),
            RValue::Map(big),
            RValue::Set(set),
            RValue::Vector(vec![RValue::Long(1)].into()),
            RValue::Vector(vec![kw("a")].into()),
            RValue::Vector(vec![RValue::Double(1.0), RValue::Long(1), RValue::Nil].into()),
            RValue::Set({
                let mut s = RSet::new();
                s.conj(RValue::BigInt(5.into()));
                s.conj(RValue::Double(-0.0));
                s
            }),
        ] {
            let carried = carry(&v).unwrap();
            assert!(identical(&decode(&carried).unwrap(), &v), "{carried}");
            let json = encode(&v).unwrap();
            assert_eq!(plain(carried), json);
        }
    }

    #[test]
    fn a_number_without_a_json_form_is_not_carried() {
        assert!(
            carry(&RValue::BigInt(
                "123456789012345678901234567890".parse().unwrap()
            ))
            .is_err()
        );
        assert!(carry(&RValue::Double(f64::NAN)).is_err());
    }

    #[test]
    fn plain_json_is_carried_as_it_is() {
        let v = decode(&serde_json::json!({"a": [1, 2.5, "x", null], "b": {"c": true}})).unwrap();
        let carried = carry(&v).unwrap();
        assert!(carried_exact(&carried).is_none(), "{carried}");
    }

    #[test]
    fn a_path_reads_through_a_carried_value() {
        let mut inner = RSet::new();
        inner.conj(RValue::Long(1));
        let mut map = RMap::new();
        map.assoc(RValue::Str("z".into()), RValue::Set(inner));
        map.assoc(RValue::Str("a".into()), RValue::Long(2));
        let carried = carry(&RValue::Map(map)).unwrap();
        let z = carried_child(&carried, "z").unwrap();
        assert!(matches!(decode(&z).unwrap(), RValue::Set(_)), "{z}");
        assert_eq!(carried_child(&carried, "a").unwrap(), serde_json::json!(2));
        assert!(carried_child(&carried, "missing").is_none());
    }
}
