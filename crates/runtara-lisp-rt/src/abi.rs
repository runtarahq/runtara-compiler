// Copyright (C) 2026 SyncMyOrders Sp. z o.o.
// SPDX-License-Identifier: AGPL-3.0-or-later
//! What a runtime module exports: the functions compiled code calls.
//!
//! Every function here is `extern "C"` and, in a wasm build, exported under its own name. A
//! value crosses as a [`Handle`]; text and bytes cross as a pointer and a length into the
//! module's memory, which compiled code and the runtime share.
//!
//! A function that gives a value gives [`NO_HANDLE`] when it refuses, and keeps the reason
//! for [`rt_error`] to hand over.
//!
//! Not yet stable: the shape of these calls is settled with the compiler.
//!
//! # Safety
//!
//! Every pointer and length passed in must describe memory of the module that is readable
//! for that length; a pointer may be null only with a length of 0. Compiled code is the only
//! caller, and the compiler emits calls that keep this.

// One contract holds for every export and is stated above, not on each.
#![allow(clippy::missing_safety_doc)]

use std::cell::RefCell;
use std::collections::HashMap;

use num_bigint::BigInt;

use serde_json::Value;

use crate::error::OpError;
use crate::handles::{Handle, Handles, NO_HANDLE};
use crate::hook::{After, Before, GroupEnter, GroupOutcome, Outcome, Place, Settled};
use crate::ops::{self, for_each_operator};
use crate::value::{self, RMap, RSet, RValue, RVector};
use crate::{plug, required, tables};

/// What is unwinding a program: an error on its way to the nearest `try`, a suspension on
/// its way to the entry point, or an uncatchable plug abort.
enum Raised {
    Error(RValue),
    /// With what would wake the program, as the effects' imports gave it: one for each
    /// effect that is waiting.
    Suspended(Vec<Vec<u8>>),
    /// An uncatchable abort raised by a plug (`Hook::Abort`), bypassing `try` and parallel
    /// wave-ahead and ending `run` with status 3.
    Aborted(Vec<u8>),
    /// A body run ahead of its turn reached an effect whose outcome is not known yet. It
    /// stops there; nothing catches this but the parallel form that is running it.
    Ahead,
}

/// What the ticket table holds for an effect site on one path: how far a run ahead of the
/// ordered one took it. An entry means "before effect" was already called there.
enum Ticketed {
    /// The plug gave the outcome.
    Outcome(Outcome),
    /// The plug skipped the effect (`Before::Skipped`).
    Skipped,
    /// The plug said to call the import, and the call was not started: the effect has no
    /// way to start, so it is called when its turn comes.
    Deferred,
    /// The call was started, under this ticket.
    Started(u32),
    /// The started call was answered.
    Settled(Answer),
}

/// What an effect's import answered.
#[derive(Clone)]
enum Answer {
    Outcome(Outcome),
    Skipped,
    NotYet(Vec<u8>),
}

/// The effect call under way: between "begin" and "end".
struct Call {
    site: u32,
    path: Vec<u32>,
    arguments: Vec<u8>,
    answer: Option<Answer>,
}

/// The state of one runtime: what compiled code holds, and why the last call refused.
#[derive(Default)]
struct Runtime {
    handles: Handles,
    error: Option<String>,
    raised: Option<Raised>,
    call: Option<Call>,
    /// The recorded outcome of the group a plug said to skip.
    skipped: Option<Result<RValue, RValue>>,
    /// What would wake the bodies of a parallel form that suspended, while its other bodies
    /// still run, each tagged with the handle scope depth where it was held so an aborting
    /// inner parallel form discards only its own wakes.
    held: Vec<(usize, Vec<u8>)>,
    /// Memory owned by a scope, each with how many scopes were open when it was taken: it is
    /// given back when that scope is left or unwound.
    buffers: Vec<(usize, usize, u32)>,
    /// The ticket table: what a run ahead learned of each effect site, by site and path.
    tickets: HashMap<(u32, Vec<u32>), Ticketed>,
    /// For each parallel form running its bodies ahead, innermost last: the tickets started in
    /// its current wave, so an inner parallel form waits only for its own tickets.
    ahead: Vec<Vec<u32>>,
    /// What "group enter" answered for a group entered ahead of its turn, by group and path,
    /// so that the plug is asked once.
    entered: HashMap<(u32, Vec<u32>), GroupEnter>,
    /// The tickets a wait is for, and how many of them were handed out by
    /// [`rt_ticket_next`].
    waited: Vec<u32>,
    taken: usize,
    /// When each deadline around the code running expires, innermost last: the clock's
    /// milliseconds. An inner one is never later than the one around it.
    deadlines: Vec<i64>,
}

impl Runtime {
    /// Give back the memory owned by scopes deeper than `depth`.
    fn free_buffers(&mut self, depth: usize) {
        self.buffers.retain(|(owner, address, len)| {
            if *owner <= depth {
                return true;
            }
            // SAFETY: the memory came from `rt_alloc(len)`.
            unsafe { rt_free(*address as *mut u8, *len) };
            false
        });
    }
}

thread_local! {
    // A wasm module has one thread, so this is the module's one runtime. On a host, each
    // thread has its own.
    static RUNTIME: RefCell<Runtime> = RefCell::new(Runtime::default());
}

fn with<T>(f: impl FnOnce(&mut Runtime) -> T) -> T {
    RUNTIME.with(|runtime| f(&mut runtime.borrow_mut()))
}

/// Give `result` to compiled code: a handle, or [`NO_HANDLE`] with the reason kept.
fn give(result: Result<RValue, String>) -> Handle {
    with(|runtime| match result {
        Ok(value) => runtime.handles.put(value),
        Err(reason) => {
            runtime.error = Some(reason);
            NO_HANDLE
        }
    })
}

/// The values of `handles`, or the reason one of them is not live.
fn values(handles: &[Handle]) -> Result<Vec<RValue>, String> {
    with(|runtime| {
        handles
            .iter()
            .map(|h| match runtime.handles.get(*h) {
                Some(value) => Ok(RValue::clone(value)),
                None => Err(format!("handle {h} is not live")),
            })
            .collect()
    })
}

fn value_of(handle: Handle) -> Result<RValue, String> {
    values(&[handle]).map(|mut v| v.remove(0))
}

/// # Safety
/// See the module: `ptr` is readable for `len` items, or `len` is 0.
unsafe fn slice<'a, T>(ptr: *const T, len: u32) -> &'a [T] {
    if len == 0 {
        &[]
    } else {
        // SAFETY: the caller's promise, as the module states it.
        unsafe { std::slice::from_raw_parts(ptr, len as usize) }
    }
}

/// # Safety
/// See the module.
unsafe fn text<'a>(ptr: *const u8, len: u32) -> Result<&'a str, String> {
    // SAFETY: the caller's promise.
    std::str::from_utf8(unsafe { slice(ptr, len) }).map_err(|e| format!("text is not UTF-8: {e}"))
}

/// Apply an operator's function. Generic and inlined, so that each export calls its operator
/// directly: a function passed as a pointer would sit in the module's table, where a linker
/// cannot tell whether a program reaches it.
#[inline(always)]
fn apply(function: impl FnOnce(Vec<RValue>) -> ops::Res, handles: &[Handle]) -> Handle {
    let result = values(handles).map(function);
    match result {
        Ok(result) => give(result.map_err(|e| e.to_string())),
        Err(reason) => give(Err(reason)),
    }
}

macro_rules! export {
    ($(#[$meta:meta])* fn $name:ident($($arg:ident: $ty:ty),*) $(-> $ret:ty)? $body:block) => {
        $(#[$meta])*
        #[cfg_attr(target_arch = "wasm32", unsafe(no_mangle))]
        pub unsafe extern "C" fn $name($($arg: $ty),*) $(-> $ret)? $body
    };
}

// ============================================================================
// Memory
// ============================================================================

export! {
    /// Memory for `len` bytes, for compiled code to write text or handles into before a call.
    /// Null when `len` is 0.
    fn rt_alloc(len: u32) -> *mut u8 {
        if len == 0 {
            return std::ptr::null_mut();
        }
        let layout = std::alloc::Layout::from_size_align(len as usize, 8).expect("a valid layout");
        // SAFETY: the layout has a size above zero.
        unsafe { std::alloc::alloc(layout) }
    }
}

export! {
    /// Give back memory from [`rt_alloc`], with the length it was asked for.
    fn rt_free(ptr: *mut u8, len: u32) {
        if len == 0 || ptr.is_null() {
            return;
        }
        let layout = std::alloc::Layout::from_size_align(len as usize, 8).expect("a valid layout");
        // SAFETY: `ptr` came from `rt_alloc(len)`, which used this layout.
        unsafe { std::alloc::dealloc(ptr, layout) }
    }
}

// ============================================================================
// Scopes and refusals
// ============================================================================

export! {
    /// Open a handle scope.
    fn rt_scope_enter() {
        with(|runtime| runtime.handles.enter());
    }
}

export! {
    /// Close the innermost handle scope, keeping the `len` handles at `survivors`. Gives 1,
    /// or 0 with the reason kept when no scope is open or a survivor is not live.
    fn rt_scope_leave(survivors: *const Handle, len: u32) -> i32 {
        // SAFETY: the caller's promise.
        let survivors = unsafe { slice(survivors, len) };
        with(|runtime| match runtime.handles.leave(survivors) {
            Ok(()) => {
                let depth = runtime.handles.depth();
                runtime.free_buffers(depth);
                1
            }
            Err(e) => {
                runtime.error = Some(e.to_string());
                0
            }
        })
    }
}

export! {
    /// Release one handle ahead of its scope: the value a loop's iteration replaced.
    fn rt_release(handle: Handle) {
        with(|runtime| runtime.handles.release(handle));
    }
}

export! {
    /// Why the last call refused, as a string value, and forget it. [`NO_HANDLE`] when
    /// nothing refused since the last call of this.
    fn rt_error() -> Handle {
        with(|runtime| match (runtime.error.take(), runtime.raised.take()) {
            (Some(reason), _) => runtime.handles.put(RValue::Str(reason.into())),
            // An error the program raised with `fail`, where nothing caught it.
            (None, Some(Raised::Error(error))) => {
                let text = String::from_utf8_lossy(&bytes_of_error(&error)).into_owned();
                runtime.handles.put(RValue::Str(text.into()))
            }
            (None, raised) => {
                runtime.raised = raised;
                NO_HANDLE
            }
        })
    }
}

// ============================================================================
// Literals and collections
// ============================================================================

export! {
    /// A boolean: `false` for 0, `true` otherwise.
    fn rt_bool(truth: i32) -> Handle {
        give(Ok(RValue::Bool(truth != 0)))
    }
}

export! {
    /// An integer.
    fn rt_long(n: i64) -> Handle {
        give(Ok(RValue::Long(n)))
    }
}

export! {
    /// A double.
    fn rt_double(f: f64) -> Handle {
        give(Ok(RValue::Double(f)))
    }
}

export! {
    /// A string, or a keyword, which is its name as a string.
    fn rt_str(ptr: *const u8, len: u32) -> Handle {
        // SAFETY: the caller's promise.
        give(unsafe { text(ptr, len) }.map(|s| RValue::Str(s.to_string().into())))
    }
}

export! {
    /// An integer of any size, from its decimal digits.
    fn rt_big(ptr: *const u8, len: u32) -> Handle {
        // SAFETY: the caller's promise.
        give(unsafe { text(ptr, len) }.and_then(|digits| {
            digits
                .parse::<BigInt>()
                .map(RValue::BigInt)
                .map_err(|_| format!("invalid integer `{digits}`"))
        }))
    }
}

export! {
    /// A vector of the `len` values at `items`.
    fn rt_vector(items: *const Handle, len: u32) -> Handle {
        // SAFETY: the caller's promise.
        give(values(unsafe { slice(items, len) }).map(|items| RValue::Vector(items.into())))
    }
}

export! {
    /// A set of the `len` values at `items`.
    fn rt_set(items: *const Handle, len: u32) -> Handle {
        // SAFETY: the caller's promise.
        give(values(unsafe { slice(items, len) }).map(|items| {
            let mut set = RSet::new();
            for item in items {
                set.conj(item);
            }
            RValue::Set(set)
        }))
    }
}

export! {
    /// A map of the `pairs` entries at `entries`: each a key's handle, then its value's.
    fn rt_map(entries: *const Handle, pairs: u32) -> Handle {
        // SAFETY: the caller's promise; an entry is two handles.
        give(values(unsafe { slice(entries, pairs.saturating_mul(2)) }).map(|flat| {
            let mut map = RMap::new();
            let mut flat = flat.into_iter();
            while let (Some(k), Some(v)) = (flat.next(), flat.next()) {
                map.assoc(k, v);
            }
            RValue::Map(map)
        }))
    }
}

// ============================================================================
// Reading values
// ============================================================================

export! {
    /// Truthiness, to branch on: 0 for `nil` and `false`, 1 for any other value. A handle
    /// that is not live is 0, with the reason kept.
    fn rt_truthy(handle: Handle) -> i32 {
        with(|runtime| match runtime.handles.get(handle) {
            Some(value) => i32::from(value.truthy()),
            None => {
                runtime.error = Some(format!("handle {handle} is not live"));
                0
            }
        })
    }
}

export! {
    /// Where a string value's bytes are. They stay there while the handle is live. Null for
    /// anything but a string.
    fn rt_str_ptr(handle: Handle) -> *const u8 {
        with(|runtime| match runtime.handles.get(handle).map(|v| &**v) {
            Some(RValue::Str(s)) => s.as_ptr(),
            _ => std::ptr::null(),
        })
    }
}

export! {
    /// A string value's length in bytes; 0 for anything but a string.
    fn rt_str_len(handle: Handle) -> u32 {
        with(|runtime| match runtime.handles.get(handle).map(|v| &**v) {
            Some(RValue::Str(s)) => s.len() as u32,
            _ => 0,
        })
    }
}

export! {
    /// The items a collection form walks, as a vector: a vector's or a set's items, a map's
    /// entries, nothing for `nil`. Refuses anything else. A vector is shared, not copied.
    fn rt_seq_items(collection: Handle) -> Handle {
        let shared = with(|runtime| match runtime.handles.get(collection).cloned() {
            Some(value) if matches!(*value, RValue::Vector(_)) => {
                Some(runtime.handles.put_shared(value))
            }
            _ => None,
        });
        if let Some(handle) = shared {
            return handle;
        }
        give(value_of(collection).and_then(|v| {
            ops::seq_items(&v, "seq")
                .map(|items| RValue::Vector(items.into()))
                .map_err(|e| e.to_string())
        }))
    }
}

export! {
    /// How many items a vector has; 0 for anything but a vector.
    fn rt_len(vector: Handle) -> u32 {
        with(|runtime| match runtime.handles.get(vector).map(|v| &**v) {
            Some(RValue::Vector(items)) => items.len() as u32,
            _ => 0,
        })
    }
}

export! {
    /// The item of a vector at `index`; `nil` when there is none, or for anything but a
    /// vector. The vector is not copied.
    fn rt_item(vector: Handle, index: u32) -> Handle {
        with(|runtime| {
            let item = match runtime.handles.get(vector).map(|v| &**v) {
                Some(RValue::Vector(items)) => items.get(index as usize).cloned(),
                _ => None,
            };
            runtime.handles.put(item.unwrap_or(RValue::Nil))
        })
    }
}

export! {
    /// A vector's items from `from` on, as a vector; `nil` when there are none, or for
    /// anything but a vector. What `& rest` binds.
    fn rt_tail(vector: Handle, from: u32) -> Handle {
        with(|runtime| {
            let tail = match runtime.handles.get(vector).map(|v| &**v) {
                Some(RValue::Vector(items)) if items.len() > from as usize => {
                    RValue::Vector(items.slice(from as usize, items.len()))
                }
                _ => RValue::Nil,
            };
            runtime.handles.put(tail)
        })
    }
}

export! {
    /// `value` itself when a vector pattern can bind it: a vector or `nil`. Refuses anything
    /// else.
    fn rt_positional(value: Handle) -> Handle {
        let refusal = with(|runtime| match runtime.handles.get(value).map(|v| &**v) {
            Some(RValue::Vector(_) | RValue::Nil) => None,
            Some(other) => Some(
                OpError::TypeError {
                    op: "let",
                    expected: "a vector, a sequence or nil",
                    got: other.type_name(),
                }
                .to_string(),
            ),
            None => Some(format!("handle {value} is not live")),
        });
        match refusal {
            None => value,
            Some(reason) => give(Err(reason)),
        }
    }
}

export! {
    /// A map's value under the string key at `ptr`, or `missing` when the map has no such
    /// key or the value is not a map. Never refuses: a reference into the input and a `:keys`
    /// pattern both read this way.
    fn rt_field(map: Handle, ptr: *const u8, len: u32, missing: Handle) -> Handle {
        // SAFETY: the caller's promise.
        let Ok(key) = (unsafe { text(ptr, len) }) else {
            return missing;
        };
        with(|runtime| {
            let found = match runtime.handles.get(map).map(|v| &**v) {
                Some(RValue::Map(m)) => m.get(&RValue::Str(key.to_string().into())).cloned(),
                _ => None,
            };
            match found {
                Some(value) => runtime.handles.put(value),
                None => missing,
            }
        })
    }
}

export! {
    /// Another handle to the same value, noted in the innermost scope. A loop that carries a
    /// value from one iteration to the next carries a handle of its own, which it can release
    /// whatever else holds the value.
    fn rt_dup(handle: Handle) -> Handle {
        with(|runtime| match runtime.handles.get(handle).cloned() {
            Some(_) if handle < 4 => handle,
            Some(value) => runtime.handles.put_shared(value),
            None => {
                runtime.error = Some(format!("handle {handle} is not live"));
                NO_HANDLE
            }
        })
    }
}

export! {
    /// Refuse, with the text at `ptr` as the reason. Always gives [`NO_HANDLE`].
    fn rt_refuse(ptr: *const u8, len: u32) -> Handle {
        // SAFETY: the caller's promise.
        let reason = unsafe { text(ptr, len) }.map(str::to_string);
        give(Err(reason.unwrap_or_else(|e| e)))
    }
}

// ============================================================================
// What collection forms finish with
// ============================================================================

export! {
    /// `mapcat`'s result: the items of each of the `len` collections at `chunks`, in order,
    /// as one vector.
    fn rt_concat_items(chunks: *const Handle, len: u32) -> Handle {
        // SAFETY: the caller's promise.
        give(values(unsafe { slice(chunks, len) }).and_then(|chunks| {
            let mut out = Vec::new();
            for chunk in &chunks {
                out.extend(ops::seq_items(chunk, "mapcat").map_err(|e| e.to_string())?);
            }
            Ok(RValue::Vector(out.into()))
        }))
    }
}

export! {
    /// `group-by`'s result, from the `pairs` entries at `entries`: each a key's handle, then
    /// an item's. A map from each key to the vector of its items, keys in first-seen order.
    fn rt_group(entries: *const Handle, pairs: u32) -> Handle {
        // SAFETY: the caller's promise; an entry is two handles.
        give(values(unsafe { slice(entries, pairs.saturating_mul(2)) }).map(|flat| {
            let mut groups = RMap::new();
            let mut flat = flat.into_iter();
            while let (Some(key), Some(item)) = (flat.next(), flat.next()) {
                let mut members = match groups.get(&key) {
                    Some(RValue::Vector(v)) => v.clone(),
                    _ => RVector::new(),
                };
                members.push(item);
                groups.assoc(key, RValue::Vector(members));
            }
            RValue::Map(groups)
        }))
    }
}

export! {
    /// `sort-by`'s result, from the `pairs` entries at `entries`: each a key's handle, then
    /// an item's. The items in the order of their keys; items with equal keys keep their
    /// order. Refuses keys that do not compare.
    fn rt_sort_by(entries: *const Handle, pairs: u32) -> Handle {
        // SAFETY: the caller's promise; an entry is two handles.
        give(values(unsafe { slice(entries, pairs.saturating_mul(2)) }).and_then(|flat| {
            let mut keyed = Vec::with_capacity(flat.len() / 2);
            let mut flat = flat.into_iter();
            while let (Some(key), Some(item)) = (flat.next(), flat.next()) {
                keyed.push((key, item));
            }
            ops::sort_keyed(&mut keyed).map_err(|e| e.to_string())?;
            Ok(RValue::Vector(keyed.into_iter().map(|(_, item)| item).collect()))
        }))
    }
}

export! {
    /// What `get` finds in `collection` under `key`, or `missing` when there is nothing.
    fn rt_lookup(collection: Handle, key: Handle, missing: Handle) -> Handle {
        let found = values(&[collection, key]).and_then(|v| {
            ops::lookup(&v[0], &v[1]).map_err(|e| e.to_string())
        });
        match found {
            Ok(Some(value)) => give(Ok(value)),
            Ok(None) => missing,
            Err(reason) => give(Err(reason)),
        }
    }
}

// ============================================================================
// Effects, groups and failures
// ============================================================================

/// An error as a value: a map with the fields an effect's error has.
fn error_value(code: &str, message: &str) -> RValue {
    let mut map = RMap::new();
    for (key, text) in [
        ("category", "permanent"),
        ("code", code),
        ("message", message),
        ("severity", "error"),
    ] {
        map.assoc(
            RValue::Str(key.to_string().into()),
            RValue::Str(text.to_string().into()),
        );
    }
    RValue::Map(map)
}

/// An error that is only a text, as a value: the text as `message`, no `code`, and the
/// category `unknown`. A refusal is one, once something catches it or it ends the program.
fn refusal_error(reason: &str) -> RValue {
    let mut map = RMap::new();
    let text = |text: &str| RValue::Str(text.to_string().into());
    for (key, value) in [
        ("message", text(reason)),
        ("code", RValue::Nil),
        ("category", text("unknown")),
        ("severity", text("error")),
    ] {
        map.assoc(text(key), value);
    }
    RValue::Map(map)
}

/// An error an effect returned, as a value. An object is the error as it is. Anything else
/// is only a text.
fn error_of_bytes(bytes: &[u8]) -> RValue {
    match serde_json::from_slice::<Value>(bytes) {
        Ok(json @ Value::Object(_)) => value::decode(&json).unwrap_or_else(|e| refusal_error(&e.0)),
        Ok(Value::String(text)) => refusal_error(&text),
        _ => refusal_error(&String::from_utf8_lossy(bytes)),
    }
}

/// `error` with the id of the step it came from as `stepId`, where it is a map that has
/// none: a handler can always ask which step failed.
fn with_step_id(error: RValue, site: u32) -> RValue {
    let step = tables::site(site)
        .and_then(|facts| facts.group)
        .and_then(tables::group);
    match (error, step) {
        (RValue::Map(mut map), Some(step)) => {
            let key = RValue::Str("stepId".to_string().into());
            if map.get(&key).is_none() {
                map.assoc(key, RValue::Str(step.step_id.into()));
            }
            RValue::Map(map)
        }
        (error, _) => error,
    }
}

/// An error value as the bytes a plug or the embedder is given: its JSON.
fn bytes_of_error(error: &RValue) -> Vec<u8> {
    match value::encode(error) {
        Ok(json) => json.to_string().into_bytes(),
        Err(e) => value::encode(&refusal_error(&e.0))
            .expect("an error of strings encodes")
            .to_string()
            .into_bytes(),
    }
}

/// # Safety
/// See the module.
unsafe fn place_path(path: *const u32, len: u32) -> Vec<u32> {
    // SAFETY: the caller's promise.
    unsafe { slice(path, len) }.to_vec()
}

export! {
    /// The running program's site and group tables, as the JSON text the compiler wrote.
    /// Gives 1, or 0 with the reason kept.
    fn rt_tables(ptr: *const u8, len: u32) -> i32 {
        // SAFETY: the caller's promise.
        match tables::Tables::parse(unsafe { slice(ptr, len) }) {
            Ok(parsed) => {
                tables::set(parsed);
                1
            }
            Err(reason) => {
                with(|runtime| runtime.error = Some(reason));
                0
            }
        }
    }
}

export! {
    /// Begin an effect call at `site`: check its required inputs, encode its arguments, and
    /// ask the plug. `options` is [`NO_HANDLE`] for a call with none.
    ///
    /// Gives 1 when compiled code must call the effect's import, with the arguments at
    /// [`rt_effect_args_ptr`], and then [`rt_effect_settle`]. Gives 0 when it must not: the
    /// outcome is known, or the call failed before it was made. Gives 2 when the body is
    /// running ahead of its turn and the call is to be started: compiled code calls the
    /// effect's start import and then [`rt_effect_started`], or [`rt_effect_deferred`] when
    /// the effect has none. In every case [`rt_effect_end`] follows.
    fn rt_effect_begin(
        site: u32,
        path: *const u32,
        path_len: u32,
        input: Handle,
        options: Handle
    ) -> i32 {
        if with(|runtime| matches!(runtime.raised, Some(Raised::Aborted(_)))) {
            with(|runtime| runtime.call = None);
            return 0;
        }
        // SAFETY: the caller's promise.
        let path = unsafe { place_path(path, path_len) };
        let prepared = (|| -> Result<(RValue, Vec<u8>), RValue> {
            let refused = |reason: String| refusal_error(&reason);
            let input_val = value_of(input).map_err(refused)?;
            let mut envelope = serde_json::Map::new();
            envelope.insert(
                "input".to_string(),
                value::encode(&input_val).map_err(|e| refused(e.0))?,
            );
            if options != NO_HANDLE {
                let options = value_of(options).map_err(refused)?;
                envelope.insert(
                    "options".to_string(),
                    value::encode(&options).map_err(|e| refused(e.0))?,
                );
            }
            Ok((input_val, Value::Object(envelope).to_string().into_bytes()))
        })();
        let (input_val, arguments) = match prepared {
            Ok(pair) => pair,
            Err(error) => {
                with(|runtime| {
                    runtime.raised = Some(Raised::Error(error));
                    runtime.call = None;
                });
                return 0;
            }
        };
        // What a run ahead of this one learned of the site: the plug is not asked again.
        let key = (site, path.clone());
        let ahead = with(|runtime| !runtime.ahead.is_empty());
        let known = with(|runtime| {
            if ahead {
                runtime.tickets.get(&key).map(|entry| match entry {
                    Ticketed::Outcome(outcome) => (Some(Answer::Outcome(outcome.clone())), 0),
                    Ticketed::Skipped => (Some(Answer::Skipped), 0),
                    Ticketed::Settled(Answer::Outcome(outcome)) => {
                        (Some(Answer::Outcome(outcome.clone())), 0)
                    }
                    // Not answered yet, or only after a suspension: the body stops here.
                    Ticketed::Deferred | Ticketed::Started(_) | Ticketed::Settled(_) => (None, 0),
                })
            } else {
                runtime.tickets.remove(&key).map(|entry| match entry {
                    Ticketed::Outcome(outcome) => (Some(Answer::Outcome(outcome)), 0),
                    Ticketed::Skipped => (Some(Answer::Skipped), 0),
                    Ticketed::Settled(answer) => (Some(answer), 0),
                    // The call was not made: it is made now, in its turn.
                    Ticketed::Deferred | Ticketed::Started(_) => (None, 1),
                })
            }
        });
        if let Some((answer, run)) = known {
            with(|runtime| runtime.call = Some(Call { site, path, arguments, answer }));
            return run;
        }
        let before = plug::with_hook(|hook| match hook {
            Some(hook) => {
                let expiry = with(|runtime| runtime.deadlines.last().copied());
                hook.before_effect(Place { id: site, path: &path }, expiry, &arguments)
            }
            None => Before::Run,
        });
        let (answer, run) = match before {
            // Check required inputs only when the call is actually going to run, so a
            // recorded outcome, skip, or abort is served before validating new inputs.
            Before::Run => {
                if let Some(facts) = tables::site(site).filter(|facts| !facts.required.is_empty()) {
                    let group = facts.group.and_then(tables::group);
                    let (namespace, member) =
                        facts.effect.split_once('/').unwrap_or((&facts.effect, ""));
                    let step = required::Step {
                        id: group.as_ref().map_or("", |g| &g.step_id),
                        name: group.as_ref().and_then(|g| g.name.as_deref()),
                        kind: group.as_ref().map_or("Effect", |g| &g.kind),
                        namespace,
                        member,
                    };
                    if let Some(error) = required::check(step, &input_val, &facts.required) {
                        let error = value::decode(&error).unwrap_or_else(|e| refusal_error(&e.0));
                        with(|runtime| {
                            runtime.raised = Some(Raised::Error(error));
                            runtime.call = None;
                        });
                        return 0;
                    }
                }
                // Ahead of its turn a call is started, not made: 2.
                (None, if ahead { 2 } else { 1 })
            }
            Before::Use(outcome) => {
                if ahead {
                    with(|runtime| {
                        runtime.tickets.insert(key, Ticketed::Outcome(outcome.clone()));
                    });
                }
                (Some(Answer::Outcome(outcome)), 0)
            }
            Before::Skipped => {
                if ahead {
                    with(|runtime| {
                        runtime.tickets.insert(key, Ticketed::Skipped);
                    });
                }
                (Some(Answer::Skipped), 0)
            }
            Before::Abort(bytes) => {
                with(|runtime| {
                    runtime.raised = Some(Raised::Aborted(bytes));
                    runtime.call = None;
                });
                return 0;
            }
        };
        with(|runtime| runtime.call = Some(Call { site, path, arguments, answer }));
        run
    }
}

export! {
    /// Where the encoded arguments of the call under way are: JSON text, an object with
    /// `input` and, when the call has them, `options`. Null when no call is under way.
    fn rt_effect_args_ptr() -> *const u8 {
        with(|runtime| runtime.call.as_ref().map_or(std::ptr::null(), |c| c.arguments.as_ptr()))
    }
}

export! {
    /// The length of the encoded arguments, in bytes.
    fn rt_effect_args_len() -> u32 {
        with(|runtime| runtime.call.as_ref().map_or(0, |c| c.arguments.len() as u32))
    }
}

export! {
    /// What the import answered: `status` 0 with a value's bytes, 1 with an error's, 2 for
    /// "not yet" with what would wake the program. The bytes are memory from [`rt_alloc`],
    /// which this gives back.
    fn rt_effect_settle(status: i32, ptr: *mut u8, len: u32) {
        // SAFETY: the caller's promise.
        let bytes = unsafe { slice(ptr.cast_const(), len) }.to_vec();
        // SAFETY: the bytes came from `rt_alloc(len)`.
        unsafe { rt_free(ptr, len) };
        let answer = match status {
            0 => Answer::Outcome(Outcome::Value(bytes)),
            1 => Answer::Outcome(Outcome::Error(bytes)),
            2 => Answer::NotYet(bytes),
            other => Answer::Outcome(Outcome::Error(bytes_of_error(&error_value(
                "EFFECT_STATUS",
                &format!("an effect's import returned the status {other}"),
            )))),
        };
        with(|runtime| {
            if let Some(call) = runtime.call.as_mut() {
                call.answer = Some(answer);
            }
        });
    }
}

export! {
    /// End the effect call under way: tell the plug what was answered, and give the value to
    /// continue with. Gives [`NO_HANDLE`] when the call failed or the program suspends; the
    /// failure is then on its way to [`rt_catch`] or [`rt_failure_status`].
    fn rt_effect_end() -> Handle {
        let Some(call) = with(|runtime| runtime.call.take()) else {
            return NO_HANDLE;
        };
        if matches!(call.answer, Some(Answer::Skipped)) {
            return with(|runtime| runtime.handles.put(RValue::Nil));
        }
        // Ahead of its turn the plug is not told: "after effect" is called in order.
        if with(|runtime| !runtime.ahead.is_empty()) {
            let raised = match call.answer {
                Some(Answer::Outcome(Outcome::Value(bytes))) => {
                    let decoded = serde_json::from_slice::<Value>(&bytes)
                        .ok()
                        .and_then(|json| value::decode(&json).ok());
                    match decoded {
                        Some(value) => return with(|runtime| runtime.handles.put(value)),
                        None => Raised::Ahead,
                    }
                }
                Some(Answer::Outcome(Outcome::Error(bytes))) => {
                    Raised::Error(with_step_id(error_of_bytes(&bytes), call.site))
                }
                _ => Raised::Ahead,
            };
            with(|runtime| runtime.raised = Some(raised));
            return NO_HANDLE;
        }
        let place = Place { id: call.site, path: &call.path };
        let after = plug::with_hook(|hook| match (hook, &call.answer) {
            (_, None) => After::Continue(Outcome::Error(bytes_of_error(&error_value(
                "EFFECT_NOT_CALLED",
                "an effect's import was not called",
            )))),
            (_, Some(Answer::Skipped)) => unreachable!("handled above"),
            (Some(hook), Some(Answer::Outcome(outcome))) => {
                hook.after_effect(place, Settled::Outcome(outcome))
            }
            (Some(hook), Some(Answer::NotYet(wake))) => {
                hook.after_effect(place, Settled::NotYet { wake })
            }
            (None, Some(Answer::Outcome(outcome))) => After::Continue(outcome.clone()),
            // With no plug nothing could resume the program.
            (None, Some(Answer::NotYet(_))) => After::Continue(Outcome::Error(bytes_of_error(
                &error_value(
                    "CANNOT_SUSPEND",
                    "an effect asked to suspend, and this program has no plug to resume it",
                ),
            ))),
        });
        let raised = match after {
            After::Continue(Outcome::Value(bytes)) => {
                let decoded = serde_json::from_slice::<Value>(&bytes)
                    .map_err(|e| format!("an effect's value is not JSON: {e}"))
                    .and_then(|json| value::decode(&json).map_err(|e| e.0));
                match decoded {
                    Ok(value) => return with(|runtime| runtime.handles.put(value)),
                    Err(reason) => Raised::Error(refusal_error(&reason)),
                }
            }
            After::Continue(Outcome::Error(bytes)) => {
                Raised::Error(with_step_id(error_of_bytes(&bytes), call.site))
            }
            After::Suspend => Raised::Suspended(match call.answer {
                Some(Answer::NotYet(wake)) => vec![wake],
                _ => Vec::new(),
            }),
            After::Abort(bytes) => Raised::Aborted(bytes),
        };
        with(|runtime| runtime.raised = Some(raised));
        NO_HANDLE
    }
}

export! {
    /// When the call under way must have answered by: the expiry of the innermost deadline
    /// around it, in the clock's milliseconds, or -1 under none.
    fn rt_effect_expiry() -> i64 {
        with(|runtime| runtime.deadlines.last().copied().unwrap_or(-1))
    }
}

export! {
    /// Enter a deadline: `now` is what the clock gave and `millis` how long the body has.
    /// Its expiry is their sum, or the expiry of the deadline around it if that is sooner.
    /// Gives 1, or 0 with the reason kept when either is not a whole number.
    fn rt_deadline_enter(now: Handle, millis: Handle) -> i32 {
        with(|runtime| {
            let whole = |handle: Handle| match runtime.handles.get(handle).map(|v| &**v) {
                Some(RValue::Long(n)) => Some(*n),
                _ => None,
            };
            match (whole(now), whole(millis)) {
                (Some(now), Some(millis)) if millis >= 0 => {
                    let expiry = now.saturating_add(millis);
                    let expiry = runtime.deadlines.last().map_or(expiry, |outer| expiry.min(*outer));
                    runtime.deadlines.push(expiry);
                    1
                }
                _ => {
                    runtime.error = Some(
                        "a deadline needs the clock's time as a whole number and its own length \
                         as a non-negative whole number of milliseconds"
                            .to_string(),
                    );
                    0
                }
            }
        })
    }
}

export! {
    /// Leave the innermost deadline, however its body ended.
    fn rt_deadline_leave() {
        with(|runtime| {
            runtime.deadlines.pop();
        });
    }
}

export! {
    /// The call under way was started by its start import, under `ticket`.
    fn rt_effect_started(ticket: u32) {
        with(|runtime| {
            if let Some(call) = &runtime.call {
                runtime.tickets.insert((call.site, call.path.clone()), Ticketed::Started(ticket));
                if let Some(wave) = runtime.ahead.last_mut() {
                    wave.push(ticket);
                }
            }
        });
    }
}

export! {
    /// The call under way cannot be started ahead of its turn: it is made when that comes.
    fn rt_effect_deferred() {
        with(|runtime| {
            if let Some(call) = &runtime.call {
                runtime.tickets.insert((call.site, call.path.clone()), Ticketed::Deferred);
            }
        });
    }
}

export! {
    /// A parallel form begins a wave: its bodies run ahead of their turn, each as far as the
    /// first effect whose outcome is not known, which is started there.
    fn rt_ahead_begin() {
        with(|runtime| runtime.ahead.push(Vec::new()));
    }
}

export! {
    /// A body run ahead stopped. Whatever stopped it is forgotten (except an uncatchable
    /// plug abort, which halts the wave immediately): the ordered run meets it again in its
    /// turn.
    fn rt_ahead_stopped() {
        with(|runtime| {
            if !matches!(runtime.raised, Some(Raised::Aborted(_))) {
                runtime.raised = None;
            }
            runtime.error = None;
            runtime.call = None;
        });
    }
}

export! {
    /// The wave ends. Gives how many calls it started and that are not answered: the
    /// tickets to wait for, from [`rt_ticket_next`]. With 0 the form runs its bodies in
    /// order.
    fn rt_ahead_end() -> u32 {
        with(|runtime| {
            let wave = runtime.ahead.pop().unwrap_or_default();
            if matches!(runtime.raised, Some(Raised::Aborted(_))) {
                runtime.waited.clear();
                runtime.taken = 0;
                return 0;
            }
            runtime.waited = wave
                .into_iter()
                .filter(|ticket| {
                    runtime
                        .tickets
                        .values()
                        .any(|entry| matches!(entry, Ticketed::Started(t) if t == ticket))
                })
                .collect();
            runtime.waited.sort_unstable();
            runtime.waited.dedup();
            runtime.taken = 0;
            runtime.waited.len() as u32
        })
    }
}

export! {
    /// Where the tickets to wait for are: 32-bit integers, as many as [`rt_ahead_end`] gave.
    fn rt_tickets_ptr() -> *const u32 {
        with(|runtime| runtime.waited.as_ptr())
    }
}

export! {
    /// The next ticket to take the answer of, or -1 when all were taken.
    fn rt_ticket_next() -> i32 {
        with(|runtime| match runtime.waited.get(runtime.taken) {
            Some(ticket) => {
                runtime.taken += 1;
                *ticket as i32
            }
            None => -1,
        })
    }
}

export! {
    /// What the call started under `ticket` answered, as [`rt_effect_settle`] takes it.
    fn rt_ticket_settle(ticket: u32, status: i32, ptr: *mut u8, len: u32) {
        // SAFETY: the caller's promise.
        let bytes = unsafe { slice(ptr.cast_const(), len) }.to_vec();
        // SAFETY: the bytes came from `rt_alloc(len)`.
        unsafe { rt_free(ptr, len) };
        let answer = match status {
            0 => Answer::Outcome(Outcome::Value(bytes)),
            1 => Answer::Outcome(Outcome::Error(bytes)),
            2 => Answer::NotYet(bytes),
            other => Answer::Outcome(Outcome::Error(bytes_of_error(&error_value(
                "EFFECT_STATUS",
                &format!("an effect's import returned the status {other}"),
            )))),
        };
        with(|runtime| {
            for entry in runtime.tickets.values_mut() {
                if matches!(entry, Ticketed::Started(started) if *started == ticket) {
                    *entry = Ticketed::Settled(answer);
                    break;
                }
            }
        });
    }
}

export! {
    /// Catch what is unwinding: the error as a value, for a `try`'s handler. A refusal is an
    /// error too. Gives [`NO_HANDLE`] for a suspension, which nothing catches, and when
    /// nothing is unwinding.
    fn rt_catch() -> Handle {
        with(|runtime| match runtime.raised.take() {
            Some(Raised::Error(error)) => {
                runtime.error = None;
                runtime.handles.put(error)
            }
            Some(suspended) => {
                runtime.raised = Some(suspended);
                NO_HANDLE
            }
            None => match runtime.error.take() {
                Some(reason) => runtime.handles.put(refusal_error(&reason)),
                None => NO_HANDLE,
            },
        })
    }
}

export! {
    /// How the program ended when it gave no value: 2 for a suspension, 3 for an uncatchable
    /// plug abort, 0 for an error.
    fn rt_failure_status() -> i32 {
        with(|runtime| match runtime.raised {
            Some(Raised::Suspended(_)) => 2,
            Some(Raised::Aborted(_)) => 3,
            _ => 0,
        })
    }
}

export! {
    /// What the program ended with when it gave no value, as a string value, and forget it.
    /// For an error, the error as JSON. For a suspension, a JSON array of what would wake
    /// the program: each as the import gave it when that was JSON, else as a string. For an
    /// abort, its payload as JSON (or wrapped as a refusal error when not valid JSON).
    fn rt_failure_text() -> Handle {
        with(|runtime| {
            let text = match (runtime.raised.take(), runtime.error.take()) {
                (Some(Raised::Suspended(wakes)), _) => {
                    let wakes = wakes
                        .iter()
                        .map(|wake| {
                            serde_json::from_slice::<Value>(wake).unwrap_or_else(|_| {
                                Value::String(String::from_utf8_lossy(wake).into_owned())
                            })
                        })
                        .collect();
                    Value::Array(wakes).to_string().into_bytes()
                }
                (Some(Raised::Aborted(bytes)), _) => {
                    if serde_json::from_slice::<Value>(&bytes).is_ok() {
                        bytes
                    } else {
                        bytes_of_error(&refusal_error(&String::from_utf8_lossy(&bytes)))
                    }
                }
                (Some(Raised::Error(error)), _) => bytes_of_error(&error),
                (None, Some(reason)) => bytes_of_error(&refusal_error(&reason)),
                (Some(Raised::Ahead), _) | (None, None) => {
                    bytes_of_error(&refusal_error("the program gave no value"))
                }
            };
            runtime.handles.put(RValue::Str(String::from_utf8_lossy(&text).into_owned().into()))
        })
    }
}

export! {
    /// A body of a parallel form did not finish. When it suspended, keep what would wake it
    /// and give 1: the form's other bodies still run. When it failed, give 0 and leave the
    /// error unwinding.
    fn rt_suspension_hold() -> i32 {
        with(|runtime| {
            let depth = runtime.handles.depth();
            match runtime.raised.take() {
                Some(Raised::Suspended(wakes)) => {
                    runtime.held.extend(wakes.into_iter().map(|w| (depth, w)));
                    1
                }
                other => {
                    runtime.raised = other;
                    0
                }
            }
        })
    }
}

export! {
    /// A parallel form has run all its bodies and some suspended: the program suspends, with
    /// what would wake each of them.
    fn rt_suspension_release() {
        with(|runtime| {
            let depth = runtime.handles.depth();
            let mut wakes = Vec::new();
            runtime.held.retain(|(owner, wake)| {
                if *owner >= depth {
                    wakes.push(wake.clone());
                    false
                } else {
                    true
                }
            });
            runtime.raised = Some(Raised::Suspended(wakes));
        });
    }
}

export! {
    /// Memory for `len` bytes that the innermost handle scope owns: it is given back when
    /// that scope is left, or unwound by a failure. Null when `len` is 0.
    fn rt_scope_alloc(len: u32) -> *mut u8 {
        // SAFETY: no pointer is read.
        let ptr = unsafe { rt_alloc(len) };
        if !ptr.is_null() {
            with(|runtime| {
                let depth = runtime.handles.depth();
                runtime.buffers.push((depth, ptr as usize, len));
            });
        }
        ptr
    }
}

export! {
    /// How many handle scopes are open, for [`rt_scope_unwind`].
    fn rt_scope_depth() -> u32 {
        with(|runtime| runtime.handles.depth() as u32)
    }
}

export! {
    /// Close the scopes opened since [`rt_scope_depth`] gave `depth`, releasing what they
    /// hold: a failure passed them by.
    fn rt_scope_unwind(depth: u32) {
        with(|runtime| {
            runtime.handles.unwind(depth as usize);
            runtime.free_buffers(depth as usize);
            runtime.held.retain(|(owner, _)| *owner <= depth as usize);
        });
    }
}

export! {
    /// Before a group's body: ask the plug. Gives 0 to run the body, and 1 to skip it and
    /// take its recorded outcome from [`rt_group_skipped`]. With no plug it gives 0.
    fn rt_group_enter(group: u32, path: *const u32, path_len: u32) -> i32 {
        if with(|runtime| matches!(runtime.raised, Some(Raised::Aborted(_)))) {
            return 1;
        }
        // SAFETY: the caller's promise.
        let path = unsafe { place_path(path, path_len) };
        // A group entered ahead of its turn is entered again in order: the plug is asked
        // once, and its answer kept for the second time.
        let key = (group, path.clone());
        let ahead = with(|runtime| !runtime.ahead.is_empty());
        let kept = with(|runtime| match ahead {
            true => runtime.entered.get(&key).cloned(),
            false => runtime.entered.remove(&key),
        });
        let entered = kept.unwrap_or_else(|| {
            let entered = plug::with_hook(|hook| match hook {
                Some(hook) => hook.group_enter(Place { id: group, path: &path }),
                None => GroupEnter::Run,
            });
            if ahead {
                with(|runtime| runtime.entered.insert(key, entered.clone()));
            }
            entered
        });
        let skipped = match entered {
            GroupEnter::Run => return 0,
            GroupEnter::Skipped => Ok(RValue::Nil),
            GroupEnter::Abort(bytes) => {
                with(|runtime| {
                    runtime.raised = Some(Raised::Aborted(bytes));
                    runtime.skipped = None;
                });
                return 1;
            }
            GroupEnter::Skip(GroupOutcome::Value(bytes)) => serde_json::from_slice::<Value>(&bytes)
                .map_err(|e| e.to_string())
                .and_then(|stored| value::decode_exact(&stored).map_err(|e| e.0))
                .map_err(|reason| {
                    refusal_error(&format!("a group's recorded value does not read: {reason}"))
                }),
            GroupEnter::Skip(GroupOutcome::Error(bytes)) => Err(error_of_bytes(&bytes)),
        };
        with(|runtime| runtime.skipped = Some(skipped));
        1
    }
}

export! {
    /// The recorded outcome of the group being skipped: its value, or [`NO_HANDLE`] with its
    /// error or abort unwinding.
    fn rt_group_skipped() -> Handle {
        with(|runtime| {
            if matches!(runtime.raised, Some(Raised::Aborted(_))) {
                return NO_HANDLE;
            }
            match runtime.skipped.take() {
                Some(Ok(value)) => runtime.handles.put(value),
                Some(Err(error)) => {
                    runtime.raised = Some(Raised::Error(error));
                    NO_HANDLE
                }
                None => {
                    runtime.error = Some("no group is being skipped".to_string());
                    NO_HANDLE
                }
            }
        })
    }
}

export! {
    /// After a group's body: tell the plug its outcome. `value` is the body's value, or
    /// [`NO_HANDLE`] when the body failed, in which case the error unwinding is the outcome
    /// and goes on unwinding. A body that suspended has no outcome and the plug is not told.
    fn rt_group_exit(group: u32, path: *const u32, path_len: u32, value: Handle) {
        // SAFETY: the caller's promise.
        let path = unsafe { place_path(path, path_len) };
        // Ahead of its turn a group has no outcome yet: it ends when its turn comes.
        if with(|runtime| !runtime.ahead.is_empty()) {
            return;
        }
        let outcome = with(|runtime| {
            if value != NO_HANDLE {
                return runtime
                    .handles
                    .get(value)
                    .map(|v| GroupOutcome::Value(value::encode_exact(v).to_string().into_bytes()));
            }
            // A refusal becomes the error it would be caught as.
            if runtime.raised.is_none()
                && let Some(reason) = runtime.error.take()
            {
                runtime.raised = Some(Raised::Error(refusal_error(&reason)));
            }
            match &runtime.raised {
                Some(Raised::Error(error)) => Some(GroupOutcome::Error(bytes_of_error(error))),
                _ => None,
            }
        });
        if let Some(outcome) = outcome {
            plug::with_hook(|hook| {
                if let Some(hook) = hook {
                    hook.group_exit(Place { id: group, path: &path }, &outcome);
                }
            });
        }
    }
}

// ============================================================================
// JSON and the exact encoding
// ============================================================================

export! {
    /// JSON text arriving from outside, as a value: the boundary rule.
    fn rt_json_decode(ptr: *const u8, len: u32) -> Handle {
        // SAFETY: the caller's promise.
        give(unsafe { text(ptr, len) }.and_then(|json| {
            let parsed = serde_json::from_str(json).map_err(|e| format!("invalid JSON: {e}"))?;
            value::decode(&parsed).map_err(|e| e.0)
        }))
    }
}

export! {
    /// JSON text the compiler wrote for a literal, as a value: its doubles stay doubles.
    fn rt_json_literal(ptr: *const u8, len: u32) -> Handle {
        // SAFETY: the caller's promise.
        give(unsafe { text(ptr, len) }.and_then(|json| {
            let parsed = serde_json::from_str(json).map_err(|e| format!("invalid JSON: {e}"))?;
            value::decode_literal(&parsed).map_err(|e| e.0)
        }))
    }
}

export! {
    /// A value leaving the program, as a string value of its JSON text.
    fn rt_json_encode(handle: Handle) -> Handle {
        give(value_of(handle).and_then(|v| {
            value::encode(&v).map(|json| RValue::Str(json.to_string().into())).map_err(|e| e.0)
        }))
    }
}

export! {
    /// A value to store, as a string value of its exact encoding: what JSON would change (a
    /// set, a map's key order, a key that is not a string) is kept.
    fn rt_exact_encode(handle: Handle) -> Handle {
        give(value_of(handle).map(|v| RValue::Str(value::encode_exact(&v).to_string().into())))
    }
}

export! {
    /// A stored value read back from its exact encoding.
    fn rt_exact_decode(ptr: *const u8, len: u32) -> Handle {
        // SAFETY: the caller's promise.
        give(unsafe { text(ptr, len) }.and_then(|stored| {
            let parsed = serde_json::from_str(stored).map_err(|e| format!("invalid store: {e}"))?;
            value::decode_exact(&parsed).map_err(|e| e.0)
        }))
    }
}

// ============================================================================
// Operators
// ============================================================================

macro_rules! export_operator {
    (fail, $name:literal) => {
        #[doc = concat!("`", $name, "`.")]
        #[cfg_attr(target_arch = "wasm32", unsafe(export_name = "rt_op_fail"))]
        pub unsafe extern "C" fn fail(args: *const Handle, len: u32) -> Handle {
            // SAFETY: the caller's promise, as the module states it.
            match values(unsafe { slice(args, len) }) {
                Ok(mut vals) => {
                    let error = if vals.is_empty() {
                        RValue::Nil
                    } else {
                        vals.swap_remove(0)
                    };
                    with(|runtime| runtime.raised = Some(Raised::Error(error)));
                    NO_HANDLE
                }
                Err(reason) => give(Err(reason)),
            }
        }
    };
    (time_parse, $name:literal) => {
        export_operator!(@time time_parse, $name);
    };
    (time_format_iso, $name:literal) => {
        export_operator!(@time time_format_iso, $name);
    };
    (time_format, $name:literal) => {
        export_operator!(@time time_format, $name);
    };
    (time_plus, $name:literal) => {
        export_operator!(@time time_plus, $name);
    };
    (time_between, $name:literal) => {
        export_operator!(@time time_between, $name);
    };
    (time_round, $name:literal) => {
        export_operator!(@time time_round, $name);
    };
    (time_field, $name:literal) => {
        export_operator!(@time time_field, $name);
    };
    (@time $function:ident, $name:literal) => {
        #[cfg(feature = "time")]
        #[doc = concat!("`", $name, "`.")]
        #[cfg_attr(
            target_arch = "wasm32",
            unsafe(export_name = concat!("rt_op_", stringify!($function)))
        )]
        pub unsafe extern "C" fn $function(args: *const Handle, len: u32) -> Handle {
            // SAFETY: the caller's promise, as the module states it.
            apply(ops::$function, unsafe { slice(args, len) })
        }
    };
    ($function:ident, $name:literal) => {
        #[doc = concat!("`", $name, "`.")]
        #[cfg_attr(
                            target_arch = "wasm32",
                            unsafe(export_name = concat!("rt_op_", stringify!($function)))
                        )]
        pub unsafe extern "C" fn $function(args: *const Handle, len: u32) -> Handle {
            // SAFETY: the caller's promise, as the module states it.
            apply(ops::$function, unsafe { slice(args, len) })
        }
    };
}

macro_rules! export_operators {
    ($($variant:ident $name:literal => $function:ident,)*) => {
        /// One export for each operator, `rt_op_` and the operator's function name, taking
        /// the handles of its `len` arguments at `args`.
        pub mod op {
            use super::*;

            $(
                export_operator!($function, $name);
            )*
        }

        /// The name of every operator export, in the operators' order.
        pub const OPERATOR_EXPORTS: &[&str] = &[$(concat!("rt_op_", stringify!($function)),)*];
    };
}

for_each_operator!(export_operators);

/// The name of every export that is not an operator.
pub const RUNTIME_EXPORTS: &[&str] = &[
    "rt_alloc",
    "rt_free",
    "rt_scope_enter",
    "rt_scope_leave",
    "rt_release",
    "rt_error",
    "rt_bool",
    "rt_long",
    "rt_double",
    "rt_str",
    "rt_big",
    "rt_vector",
    "rt_set",
    "rt_map",
    "rt_truthy",
    "rt_str_ptr",
    "rt_str_len",
    "rt_seq_items",
    "rt_len",
    "rt_item",
    "rt_tail",
    "rt_positional",
    "rt_field",
    "rt_dup",
    "rt_refuse",
    "rt_concat_items",
    "rt_group",
    "rt_sort_by",
    "rt_lookup",
    "rt_tables",
    "rt_effect_begin",
    "rt_effect_args_ptr",
    "rt_effect_args_len",
    "rt_effect_settle",
    "rt_effect_end",
    "rt_effect_expiry",
    "rt_deadline_enter",
    "rt_deadline_leave",
    "rt_effect_started",
    "rt_effect_deferred",
    "rt_ahead_begin",
    "rt_ahead_stopped",
    "rt_ahead_end",
    "rt_tickets_ptr",
    "rt_ticket_next",
    "rt_ticket_settle",
    "rt_catch",
    "rt_failure_status",
    "rt_failure_text",
    "rt_suspension_hold",
    "rt_suspension_release",
    "rt_scope_alloc",
    "rt_scope_depth",
    "rt_scope_unwind",
    "rt_group_enter",
    "rt_group_skipped",
    "rt_group_exit",
    "rt_json_decode",
    "rt_json_literal",
    "rt_json_encode",
    "rt_exact_encode",
    "rt_exact_decode",
];

#[cfg(test)]
mod tests {
    //! The exports called as compiled code calls them. Each test runs on its own thread, so
    //! each has a runtime of its own.

    use super::*;
    use crate::handles::{FALSE, NIL, TRUE};
    use crate::ops::Op;

    fn str_handle(s: &str) -> Handle {
        unsafe { rt_str(s.as_ptr(), s.len() as u32) }
    }

    /// The text of a string value.
    fn read(handle: Handle) -> String {
        assert_ne!(handle, NO_HANDLE, "refused: {:?}", error());
        let bytes = unsafe { slice(rt_str_ptr(handle), rt_str_len(handle)) };
        String::from_utf8(bytes.to_vec()).unwrap()
    }

    fn json(handle: Handle) -> String {
        assert_ne!(handle, NO_HANDLE, "refused: {:?}", error());
        read(unsafe { rt_json_encode(handle) })
    }

    fn error() -> Option<String> {
        match unsafe { rt_error() } {
            NO_HANDLE => None,
            handle => Some(read(handle)),
        }
    }

    fn call(
        function: unsafe extern "C" fn(*const Handle, u32) -> Handle,
        args: &[Handle],
    ) -> Handle {
        unsafe { function(args.as_ptr(), args.len() as u32) }
    }

    #[test]
    fn an_operator_takes_handles_and_gives_one() {
        let (two, three) = unsafe { (rt_long(2), rt_long(3)) };
        assert_eq!(json(call(op::add, &[two, three])), "5");
        assert_eq!(
            json(call(op::str, &[two, str_handle("x"), three])),
            "\"2x3\""
        );
        assert_eq!(call(op::lt, &[two, three]), TRUE);
        assert_eq!(call(op::not, &[two]), FALSE);
        // No arguments: a null pointer with a length of 0.
        assert_eq!(json(unsafe { op::add(std::ptr::null(), 0) }), "0");
    }

    #[test]
    fn a_refusal_gives_no_handle_and_keeps_the_reason_once() {
        let (one, zero) = unsafe { (rt_long(1), rt_long(0)) };
        assert_eq!(call(op::div, &[one, zero]), NO_HANDLE);
        assert_eq!(error().as_deref(), Some("division by zero"));
        assert_eq!(error(), None);
        assert_eq!(call(op::inc, &[str_handle("a")]), NO_HANDLE);
        assert!(error().unwrap().contains("inc"));
    }

    #[test]
    fn a_handle_that_is_not_live_is_refused() {
        assert_eq!(call(op::inc, &[4242]), NO_HANDLE);
        assert_eq!(error().as_deref(), Some("handle 4242 is not live"));
        assert_eq!(unsafe { rt_truthy(4242) }, 0);
        assert!(error().is_some());
    }

    #[test]
    fn literals_of_every_kind() {
        unsafe {
            assert_eq!(rt_bool(0), FALSE);
            assert_eq!(rt_bool(7), TRUE);
            assert_eq!(json(rt_long(-9)), "-9");
            assert_eq!(json(rt_double(1.5)), "1.5");
        }
        assert_eq!(read(str_handle("héllo")), "héllo");
        let big = "123456789012345678901234567890";
        let handle = unsafe { rt_big(big.as_ptr(), big.len() as u32) };
        assert_eq!(read(call(op::str, &[handle])), big);
        assert_eq!(unsafe { rt_big("12x".as_ptr(), 3) }, NO_HANDLE);
        assert_eq!(error().as_deref(), Some("invalid integer `12x`"));
        assert_eq!(unsafe { rt_str([0xff_u8].as_ptr(), 1) }, NO_HANDLE);
        assert!(error().unwrap().contains("UTF-8"));
    }

    #[test]
    fn collections_are_built_from_handles() {
        let (a, one, two) = (str_handle("a"), unsafe { rt_long(1) }, unsafe {
            rt_long(2)
        });
        assert_eq!(json(call(rt_vector, &[one, two, one])), "[1,2,1]");
        assert_eq!(json(call(rt_set, &[one, two, one])), "[1,2]");
        let entries = [a, one, str_handle("b"), two];
        assert_eq!(
            json(unsafe { rt_map(entries.as_ptr(), 2) }),
            "{\"a\":1,\"b\":2}"
        );
        assert_eq!(json(unsafe { rt_vector(std::ptr::null(), 0) }), "[]");
    }

    #[test]
    fn truthiness_is_an_integer_to_branch_on() {
        unsafe {
            assert_eq!(rt_truthy(NIL), 0);
            assert_eq!(rt_truthy(FALSE), 0);
            assert_eq!(rt_truthy(TRUE), 1);
            assert_eq!(rt_truthy(rt_long(0)), 1);
        }
        assert_eq!(unsafe { rt_truthy(str_handle("")) }, 1);
    }

    #[test]
    fn a_scope_releases_all_but_its_survivors() {
        unsafe {
            let outer = rt_long(1);
            rt_scope_enter();
            let kept = rt_long(2);
            let dropped = rt_long(3);
            assert_eq!(rt_scope_leave([kept].as_ptr(), 1), 1);
            assert_eq!(rt_truthy(dropped), 0);
            assert!(error().is_some());
            assert_eq!(json(kept), "2");
            assert_eq!(json(outer), "1");
            rt_release(kept);
            assert_eq!(rt_truthy(kept), 0);
            assert!(error().is_some());
            // Leaving with nothing entered is refused.
            assert_eq!(rt_scope_leave(std::ptr::null(), 0), 0);
            assert!(error().unwrap().contains("never entered"));
        }
    }

    #[test]
    fn json_arrives_by_the_boundary_rule_and_leaves_as_text() {
        let text = r#"{"b": [1, 2.5, null], "a": "x"}"#;
        let value = unsafe { rt_json_decode(text.as_ptr(), text.len() as u32) };
        assert_eq!(json(value), r#"{"a":"x","b":[1,2.5,null]}"#);
        assert_eq!(unsafe { rt_json_decode("{".as_ptr(), 1) }, NO_HANDLE);
        assert!(error().unwrap().starts_with("invalid JSON"));
        // A literal's whole double stays a double; an input's becomes an integer only if
        // it was written as one.
        let literal = unsafe { rt_json_literal("2.0".as_ptr(), 3) };
        assert_eq!(read(call(op::pr_str, &[literal])), "2.0");
    }

    #[test]
    fn the_exact_encoding_keeps_what_json_would_change() {
        let set = call(rt_set, &[unsafe { rt_long(2) }, unsafe { rt_long(1) }]);
        let stored = read(unsafe { rt_exact_encode(set) });
        let back = unsafe { rt_exact_decode(stored.as_ptr(), stored.len() as u32) };
        assert_eq!(call(op::set_pred, &[back]), TRUE);
        assert_eq!(call(op::eq, &[set, back]), TRUE);
        // Through JSON it would come back a vector.
        let as_json = json(set);
        let through_json = unsafe { rt_json_decode(as_json.as_ptr(), as_json.len() as u32) };
        assert_eq!(call(op::set_pred, &[through_json]), FALSE);
    }

    #[test]
    fn lookup_gives_the_default_only_when_there_is_nothing() {
        let entries = [str_handle("a"), unsafe { rt_long(1) }];
        let map = unsafe { rt_map(entries.as_ptr(), 1) };
        let missing = str_handle("none");
        unsafe {
            assert_eq!(json(rt_lookup(map, str_handle("a"), missing)), "1");
            assert_eq!(rt_lookup(map, str_handle("z"), missing), missing);
            assert_eq!(rt_lookup(NIL, str_handle("z"), NIL), NIL);
            // A number key on a string is refused, not missing.
            assert_eq!(rt_lookup(str_handle("abc"), rt_long(0), missing), NO_HANDLE);
        }
        assert!(error().is_some());
    }

    #[test]
    fn seq_items_gives_what_a_collection_form_walks() {
        let entries = [str_handle("a"), unsafe { rt_long(1) }];
        let map = unsafe { rt_map(entries.as_ptr(), 1) };
        unsafe {
            assert_eq!(json(rt_seq_items(map)), "[[\"a\",1]]");
            assert_eq!(json(rt_seq_items(NIL)), "[]");
            assert_eq!(rt_seq_items(rt_long(1)), NO_HANDLE);
        }
        assert!(error().is_some());
    }

    #[test]
    fn memory_from_alloc_carries_text_and_handles_in() {
        unsafe {
            let text = b"written by compiled code";
            let ptr = rt_alloc(text.len() as u32);
            std::ptr::copy_nonoverlapping(text.as_ptr(), ptr, text.len());
            let handle = rt_str(ptr, text.len() as u32);
            rt_free(ptr, text.len() as u32);
            assert_eq!(read(handle), "written by compiled code");

            // Handles are written as 32-bit integers.
            let args = rt_alloc(8).cast::<Handle>();
            args.write(rt_long(20));
            args.add(1).write(rt_long(22));
            assert_eq!(json(op::add(args, 2)), "42");
            rt_free(args.cast(), 8);

            assert!(rt_alloc(0).is_null());
            rt_free(std::ptr::null_mut(), 0);
        }
    }

    #[test]
    fn a_vector_is_walked_without_copying_it() {
        let (one, two) = unsafe { (rt_long(1), rt_long(2)) };
        let vector = call(rt_vector, &[one, two]);
        unsafe {
            let items = rt_seq_items(vector);
            assert_ne!(items, vector);
            assert_eq!(rt_len(items), 2);
            assert_eq!(json(rt_item(items, 1)), "2");
            assert_eq!(rt_item(items, 2), NIL);
            assert_eq!(rt_item(one, 0), NIL);
            assert_eq!(rt_len(one), 0);
            assert_eq!(json(rt_tail(items, 1)), "[2]");
            assert_eq!(rt_tail(items, 2), NIL);
            assert_eq!(rt_tail(NIL, 0), NIL);
        }
    }

    #[test]
    fn a_vector_pattern_binds_a_vector_or_nil_only() {
        let vector = call(rt_vector, &[]);
        unsafe {
            assert_eq!(rt_positional(vector), vector);
            assert_eq!(rt_positional(NIL), NIL);
            assert_eq!(rt_positional(rt_long(1)), NO_HANDLE);
        }
        assert!(error().unwrap().contains("let"));
    }

    #[test]
    fn a_field_is_read_by_its_name_or_is_missing() {
        let entries = [str_handle("a"), NIL];
        let map = unsafe { rt_map(entries.as_ptr(), 1) };
        unsafe {
            // A key that is there with `nil` is found; one that is not there is missing.
            assert_eq!(rt_field(map, "a".as_ptr(), 1, NO_HANDLE), NIL);
            assert_eq!(rt_field(map, "b".as_ptr(), 1, NO_HANDLE), NO_HANDLE);
            assert_eq!(rt_field(map, "b".as_ptr(), 1, TRUE), TRUE);
            assert_eq!(rt_field(rt_long(1), "a".as_ptr(), 1, NIL), NIL);
        }
        assert_eq!(error(), None);
    }

    #[test]
    fn a_duplicate_outlives_the_release_of_the_other_handle() {
        unsafe {
            let first = rt_long(7);
            let second = rt_dup(first);
            assert_ne!(first, second);
            rt_release(first);
            assert_eq!(json(second), "7");
            assert_eq!(rt_dup(NIL), NIL);
            assert_eq!(rt_dup(4242), NO_HANDLE);
        }
        assert!(error().is_some());
    }

    #[test]
    fn a_refusal_can_be_asked_for() {
        assert_eq!(unsafe { rt_refuse("no".as_ptr(), 2) }, NO_HANDLE);
        assert_eq!(error().as_deref(), Some("no"));
    }

    #[test]
    fn collection_forms_finish_in_the_runtime() {
        let (one, two, three) = unsafe { (rt_long(1), rt_long(2), rt_long(3)) };
        let (a, b) = (str_handle("a"), str_handle("b"));
        let chunks = [call(rt_vector, &[one, two]), NIL, call(rt_set, &[three])];
        assert_eq!(json(call(rt_concat_items, &chunks)), "[1,2,3]");
        assert_eq!(call(rt_concat_items, &[one]), NO_HANDLE);
        assert!(error().unwrap().contains("mapcat"));

        let pairs = [b, one, a, two, b, three];
        unsafe {
            assert_eq!(json(rt_group(pairs.as_ptr(), 3)), r#"{"a":[2],"b":[1,3]}"#);
            assert_eq!(json(rt_sort_by(pairs.as_ptr(), 3)), "[2,1,3]");
            let mixed = [a, one, one, two];
            assert_eq!(rt_sort_by(mixed.as_ptr(), 2), NO_HANDLE);
        }
        assert!(error().is_some());
    }

    // ------------------------------------------------------------------------
    // Effects, groups and failures
    // ------------------------------------------------------------------------

    use crate::hook::Hook;
    use std::collections::HashMap;
    use std::rc::Rc;

    /// A plug that records outcomes under site and path, and what it was called with.
    #[derive(Default)]
    struct Recording {
        effects: HashMap<(u32, Vec<u32>), Outcome>,
        groups: HashMap<(u32, Vec<u32>), GroupOutcome>,
        calls: Rc<RefCell<Vec<String>>>,
    }

    impl Hook for Recording {
        fn before_effect(&mut self, site: Place<'_>, _: Option<i64>, arguments: &[u8]) -> Before {
            let arguments = String::from_utf8_lossy(arguments);
            self.calls
                .borrow_mut()
                .push(format!("before {} {arguments}", site.id));
            match self.effects.get(&(site.id, site.path.to_vec())) {
                Some(outcome) => Before::Use(outcome.clone()),
                None => Before::Run,
            }
        }

        fn after_effect(&mut self, site: Place<'_>, settled: Settled<'_>) -> After {
            self.calls.borrow_mut().push(format!("after {}", site.id));
            match settled {
                Settled::Outcome(outcome) => {
                    self.effects
                        .insert((site.id, site.path.to_vec()), outcome.clone());
                    After::Continue(outcome.clone())
                }
                Settled::NotYet { .. } => After::Suspend,
            }
        }

        fn group_enter(&mut self, group: Place<'_>) -> GroupEnter {
            match self.groups.get(&(group.id, group.path.to_vec())) {
                Some(outcome) => GroupEnter::Skip(outcome.clone()),
                None => GroupEnter::Run,
            }
        }

        fn group_exit(&mut self, group: Place<'_>, outcome: &GroupOutcome) {
            self.groups
                .insert((group.id, group.path.to_vec()), outcome.clone());
        }
    }

    fn map_of(key: &str, value: Handle) -> Handle {
        let entries = [str_handle(key), value];
        unsafe { rt_map(entries.as_ptr(), 1) }
    }

    /// One effect call at `site` as compiled code makes it, the import answering `status`
    /// with `bytes`. Gives the handle "end" gave and whether the import was called.
    fn effect(site: u32, input: Handle, status: i32, bytes: &str) -> (Handle, bool) {
        unsafe {
            let run = rt_effect_begin(site, std::ptr::null(), 0, input, NO_HANDLE);
            if run == 1 {
                let out = rt_alloc(bytes.len() as u32);
                std::ptr::copy_nonoverlapping(bytes.as_ptr(), out, bytes.len());
                rt_effect_settle(status, out, bytes.len() as u32);
            }
            (rt_effect_end(), run == 1)
        }
    }

    fn arguments() -> String {
        let bytes = unsafe { slice(rt_effect_args_ptr(), rt_effect_args_len()) };
        String::from_utf8(bytes.to_vec()).unwrap()
    }

    #[test]
    fn an_effect_with_no_plug_gives_what_its_import_answered() {
        let input = map_of("id", unsafe { rt_long(7) });
        unsafe {
            assert_eq!(
                rt_effect_begin(0, std::ptr::null(), 0, input, map_of("t", TRUE)),
                1
            );
        }
        assert_eq!(arguments(), r#"{"input":{"id":7},"options":{"t":true}}"#);
        unsafe { rt_effect_settle(0, std::ptr::null_mut(), 0) };
        // No bytes are not JSON: the call fails as a refusal would.
        assert_eq!(unsafe { rt_effect_end() }, NO_HANDLE);
        assert!(json(unsafe { rt_catch() }).contains(r#""category":"unknown""#));

        let (value, called) = effect(0, input, 0, r#"{"name":"Ann"}"#);
        assert!(called);
        assert_eq!(json(value), r#"{"name":"Ann"}"#);

        // An error unwinds until it is caught, as the value the import gave.
        let (failed, _) = effect(0, input, 1, r#"{"code":"GONE"}"#);
        assert_eq!(failed, NO_HANDLE);
        assert_eq!(unsafe { rt_failure_status() }, 0);
        assert_eq!(json(unsafe { rt_catch() }), r#"{"code":"GONE"}"#);
        assert_eq!(unsafe { rt_catch() }, NO_HANDLE);
        // An error that is not an object is only a text.
        effect(0, input, 1, "boom");
        assert_eq!(
            json(unsafe { rt_catch() }),
            r#"{"category":"unknown","code":null,"message":"boom","severity":"error"}"#
        );

        // "Not yet" with no plug is an error: nothing could resume the program.
        effect(0, input, 2, r#""timer""#);
        assert!(json(unsafe { rt_catch() }).contains("CANNOT_SUSPEND"));
    }

    #[test]
    fn a_plug_s_recorded_outcome_replaces_the_call() {
        let calls = Rc::new(RefCell::new(Vec::new()));
        plug::install(Box::new(Recording {
            calls: calls.clone(),
            ..Recording::default()
        }));
        let input = map_of("id", unsafe { rt_long(7) });
        let (first, called) = effect(3, input, 0, "1");
        assert!(called);
        assert_eq!(json(first), "1");
        let (again, called) = effect(3, input, 0, "2");
        assert!(!called);
        assert_eq!(json(again), "1");
        assert_eq!(
            *calls.borrow(),
            [
                r#"before 3 {"input":{"id":7}}"#,
                "after 3",
                r#"before 3 {"input":{"id":7}}"#,
                "after 3"
            ]
        );

        // "Not yet" suspends: nothing catches it, and the program ends with what wakes it.
        let (suspended, _) = effect(4, input, 2, r#"{"timer":5}"#);
        assert_eq!(suspended, NO_HANDLE);
        assert_eq!(unsafe { rt_catch() }, NO_HANDLE);
        assert_eq!(unsafe { rt_failure_status() }, 2);
        assert_eq!(read(unsafe { rt_failure_text() }), r#"[{"timer":5}]"#);
        plug::uninstall();
    }

    #[test]
    fn a_required_input_that_is_missing_fails_the_call_before_it_is_made() {
        let written = serde_json::json!({
            "sites": [{"effect": "store/get-order", "group": 0,
                       "required": [{"name": "id", "type": "string"}]}],
            "groups": [{"stepId": "order", "kind": "Agent", "name": null}],
        })
        .to_string();
        assert_eq!(
            unsafe { rt_tables(written.as_ptr(), written.len() as u32) },
            1
        );
        let (failed, called) = effect(0, map_of("id", NIL), 0, "1");
        assert!(!called);
        assert_eq!(failed, NO_HANDLE);
        let caught = json(unsafe { rt_catch() });
        assert!(caught.contains("STEP_REQUIRED_INPUT_NULL"), "{caught}");
        assert!(caught.contains(r#""stepId":"order""#), "{caught}");
        let (value, called) = effect(0, map_of("id", str_handle("o1")), 0, "1");
        assert!(called);
        assert_eq!(json(value), "1");
        assert_eq!(unsafe { rt_tables("{".as_ptr(), 1) }, 0);
        assert!(error().is_some());
    }

    #[test]
    fn a_refusal_is_caught_as_an_error_and_ends_a_program_as_one() {
        let (one, zero) = unsafe { (rt_long(1), rt_long(0)) };
        assert_eq!(call(op::div, &[one, zero]), NO_HANDLE);
        let caught = json(unsafe { rt_catch() });
        assert!(caught.contains(r#""code":null"#), "{caught}");
        assert!(
            caught.contains(r#""message":"division by zero""#),
            "{caught}"
        );
        assert_eq!(error(), None);

        assert_eq!(call(op::div, &[one, zero]), NO_HANDLE);
        assert_eq!(unsafe { rt_failure_status() }, 0);
        assert!(read(unsafe { rt_failure_text() }).contains("division by zero"));
    }

    #[test]
    fn a_parallel_form_holds_each_suspension_until_all_its_bodies_ran() {
        plug::install(Box::new(Recording::default()));
        unsafe {
            effect(1, NIL, 2, r#"{"timer":1}"#);
            assert_eq!(rt_suspension_hold(), 1);
            // Nothing is unwinding now: the next body runs.
            let (value, _) = effect(2, NIL, 0, "7");
            assert_eq!(json(value), "7");
            effect(3, NIL, 2, r#""signal""#);
            assert_eq!(rt_suspension_hold(), 1);
            // An error is not held.
            effect(4, NIL, 1, r#"{"code":"GONE"}"#);
            assert_eq!(rt_suspension_hold(), 0);
            assert_eq!(json(rt_catch()), r#"{"code":"GONE"}"#);
            rt_suspension_release();
            assert_eq!(rt_failure_status(), 2);
            assert_eq!(read(rt_failure_text()), r#"[{"timer":1},"signal"]"#);
        }
        plug::uninstall();
    }

    #[test]
    fn memory_a_scope_owns_is_given_back_with_the_scope() {
        unsafe {
            let depth = rt_scope_depth();
            rt_scope_enter();
            assert!(!rt_scope_alloc(64).is_null());
            rt_scope_enter();
            assert!(!rt_scope_alloc(64).is_null());
            assert!(rt_scope_alloc(0).is_null());
            assert_eq!(with(|runtime| runtime.buffers.len()), 2);
            assert_eq!(rt_scope_leave(std::ptr::null(), 0), 1);
            assert_eq!(with(|runtime| runtime.buffers.len()), 1);
            rt_scope_enter();
            rt_scope_alloc(8);
            rt_scope_unwind(depth);
            assert_eq!(with(|runtime| runtime.buffers.len()), 0);
        }
    }

    #[test]
    fn a_deadline_s_expiry_is_carried_to_the_calls_inside_it() {
        unsafe {
            assert_eq!(rt_effect_expiry(), -1);
            assert_eq!(rt_deadline_enter(rt_long(1_000), rt_long(500)), 1);
            assert_eq!(rt_effect_expiry(), 1_500);
            // An inner deadline does not outlast the one around it.
            assert_eq!(rt_deadline_enter(rt_long(1_100), rt_long(5_000)), 1);
            assert_eq!(rt_effect_expiry(), 1_500);
            rt_deadline_leave();
            assert_eq!(rt_deadline_enter(rt_long(1_100), rt_long(100)), 1);
            assert_eq!(rt_effect_expiry(), 1_200);
            rt_deadline_leave();
            rt_deadline_leave();
            assert_eq!(rt_effect_expiry(), -1);
            assert_eq!(rt_deadline_enter(rt_long(1), str_handle("soon")), 0);
        }
        assert!(error().unwrap().contains("deadline"));
    }

    #[test]
    fn a_failure_closes_the_scopes_it_passes() {
        unsafe {
            let depth = rt_scope_depth();
            rt_scope_enter();
            rt_scope_enter();
            let inner = rt_long(5);
            rt_scope_unwind(depth);
            assert_eq!(rt_scope_depth(), depth);
            assert_eq!(rt_truthy(inner), 0);
        }
        assert!(error().is_some());
    }

    #[test]
    fn a_group_s_outcome_is_recorded_and_skips_its_body_after() {
        // With no plug a group does nothing.
        unsafe {
            assert_eq!(rt_group_enter(1, std::ptr::null(), 0), 0);
            rt_group_exit(1, std::ptr::null(), 0, rt_long(1));
        }
        plug::install(Box::new(Recording::default()));
        let set = call(rt_set, &[unsafe { rt_long(2) }]);
        unsafe {
            assert_eq!(rt_group_enter(1, std::ptr::null(), 0), 0);
            rt_group_exit(1, std::ptr::null(), 0, set);
            assert_eq!(rt_group_enter(1, std::ptr::null(), 0), 1);
            let recorded = rt_group_skipped();
            // The value is kept exactly: the set is still a set.
            assert_eq!(call(op::set_pred, &[recorded]), TRUE);

            // A body that failed: the error is the outcome, and goes on unwinding.
            assert_eq!(rt_group_enter(2, std::ptr::null(), 0), 0);
            effect(9, NIL, 1, r#"{"code":"GONE"}"#);
            rt_group_exit(2, std::ptr::null(), 0, NO_HANDLE);
            assert_eq!(json(rt_catch()), r#"{"code":"GONE"}"#);
            assert_eq!(rt_group_enter(2, std::ptr::null(), 0), 1);
            assert_eq!(rt_group_skipped(), NO_HANDLE);
            assert_eq!(json(rt_catch()), r#"{"code":"GONE"}"#);

            // A body that suspended has no outcome.
            assert_eq!(rt_group_enter(3, std::ptr::null(), 0), 0);
            effect(10, NIL, 2, "1");
            rt_group_exit(3, std::ptr::null(), 0, NO_HANDLE);
            assert_eq!(rt_failure_status(), 2);
            rt_failure_text();
            assert_eq!(rt_group_enter(3, std::ptr::null(), 0), 0);
        }
        plug::uninstall();
    }

    #[test]
    fn fail_raises_values_directly_and_refuses_dead_handles() {
        let set = call(rt_set, &[unsafe { rt_long(2) }, unsafe { rt_long(1) }]);
        assert_eq!(call(op::fail, &[set]), NO_HANDLE);
        let caught = unsafe { rt_catch() };
        assert_eq!(call(op::set_pred, &[caught]), TRUE);
        assert_eq!(call(op::eq, &[caught, set]), TRUE);

        assert_eq!(call(op::fail, &[]), NO_HANDLE);
        assert_eq!(unsafe { rt_catch() }, NIL);

        assert_eq!(call(op::fail, &[4242]), NO_HANDLE);
        assert!(error().unwrap().contains("4242"));
    }

    #[test]
    fn every_operator_has_an_export_named_after_its_function() {
        assert_eq!(OPERATOR_EXPORTS.len(), Op::ALL.len());
        for (op, export) in Op::ALL.iter().zip(OPERATOR_EXPORTS) {
            assert_eq!(*export, format!("rt_op_{}", op.function_name()));
        }
    }
}
