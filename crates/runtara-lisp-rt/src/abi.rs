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

#[cfg(not(target_arch = "wasm32"))]
use std::cell::RefCell;
#[cfg(target_arch = "wasm32")]
use std::cell::UnsafeCell;
use std::collections::HashMap;

use num_bigint::BigInt;

use serde_json::Value;

use crate::error::OpError;
use crate::handles::{FALSE, Handle, Handles, NIL, NO_HANDLE, TRUE};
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
    /// Probing checked `before_effect` and required inputs and saw `Before::Run`; ready to
    /// start in the non-probing pass of this wave, or run directly if ordered.
    Pending,
    /// The plug said to call the import, and the call was not started: the effect has no
    /// way to start, so it is called when its turn comes.
    Deferred,
    /// The call was started, under this ticket.
    Started(u32),
    /// The started call was answered.
    Settled(Answer),
}

/// One active wave pass of a parallel form.
#[derive(Default)]
struct AheadFrame {
    /// Whether this frame is probing branches before starting any imports.
    probing: bool,
    /// Set while probing when any branch reaches an unrecorded effect ready to start.
    pending: bool,
    /// Tickets started during a non-probing wave pass.
    tickets: Vec<u32>,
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
    /// For each parallel form running its bodies ahead, innermost last: the active wave frame,
    /// so an inner parallel form waits only for its own tickets and respects enclosing probes.
    ahead: Vec<AheadFrame>,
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
    /// The values live where the program is suspending, in the order the site's live map
    /// gives them, while [`rt_capture`] gathers them.
    capture: Vec<RValue>,
    /// Why a value could not be gathered, when one could not.
    capture_refused: Option<String>,
    /// What was taken where the program suspended (see [`rt_capture_end`]), and the address
    /// and length of its bytes, which [`rt_snapshot_taken`] points at.
    snapshot: Option<(Vec<u8>, Box<[u32; 2]>)>,
    /// The fingerprint of the module running ([`rt_build`]): what a capture is good for.
    build: Option<String>,
    /// A capture being restored ([`rt_restore_begin`]), until the program reaches its site.
    restore: Option<Restore>,
    /// Where each body of a parallel form run ahead of its turn stopped in the last wave, by
    /// the path where the body begins: what it held there, or that it ended. The next wave
    /// goes down to it ([`rt_frame_resume`]) and does not run the body again from its start.
    frames: std::collections::HashMap<Vec<u32>, Frame>,
    /// The bodies of a parallel form that wait, in its ordered run, by the path where each
    /// begins: what each held where it suspended, or `None` where it suspended where it
    /// keeps nothing (inside a parallel form of its own). The form's capture takes them.
    kept: std::collections::BTreeMap<Vec<u32>, Option<Restore>>,
    /// The bodies of the parallel form a capture was restored to ([`rt_restore_end`]).
    resuming: Option<Bodies>,
}

/// Where a body run ahead stopped.
enum Frame {
    /// At a site, with what it held there, as a capture holds it.
    At(Restore),
    /// It ended: nothing is left for it to start.
    Ended,
}

/// The bodies of a parallel form, as its capture holds them: the form's path, the value
/// each body that began gave (nil for one that waits), and for each body that waits, by its
/// entry in the path, what it held where it suspended, or `None` to run it from its start.
struct Bodies {
    path: Vec<u32>,
    values: Vec<RValue>,
    waiting: std::collections::BTreeMap<u32, Option<Restore>>,
}

impl Bodies {
    /// The entry of the body that begins at `path`, where it is one of these bodies.
    fn entry(&self, path: &[u32]) -> Option<u32> {
        match path.split_last() {
            Some((entry, form)) if form == self.path.as_slice() => Some(*entry),
            _ => None,
        }
    }
}

/// A capture being restored: where it was taken, and what is still to be handed back, in
/// the order the program takes it on its way down to the site.
struct Restore {
    site: u32,
    path: Vec<u32>,
    values: std::collections::VecDeque<RValue>,
    deadlines: Vec<i64>,
    /// Where the capture was taken around a parallel form: its bodies.
    bodies: Option<Bodies>,
}

/// A capture's JSON read back: refused where it is not one this build took, or where its
/// path runs through a parallel form's body, which no capture is taken inside.
///
/// A capture marked `"form"` was taken where a parallel form suspended: its site is the
/// form's first, and its path is the form's, shorter than the site's.
fn read_capture(bytes: &[u8], build: Option<&str>) -> Result<Restore, String> {
    let taken: serde_json::Value =
        serde_json::from_slice(bytes).map_err(|e| format!("not a capture: {e}"))?;
    if let Some(refused) = taken.get("refused") {
        return Err(format!("the capture was refused: {refused}"));
    }
    let number = |value: &serde_json::Value| {
        value
            .as_u64()
            .and_then(|n| u32::try_from(n).ok())
            .ok_or_else(|| format!("not a capture: `{value}` is no 32-bit number"))
    };
    let site = number(&taken["site"])?;
    let path = taken["path"]
        .as_array()
        .ok_or("not a capture: no path")?
        .iter()
        .map(number)
        .collect::<Result<Vec<_>, _>>()?;
    let taken_by = taken["build"].as_str();
    if taken_by.is_none() || taken_by != build {
        return Err("the capture was taken by another build".to_string());
    }
    let Some(entries) = crate::tables::site(site).map(|site| site.path) else {
        return Err(format!(
            "the capture names site {site}, which the program has not"
        ));
    };
    let form = taken["form"].as_bool() == Some(true);
    let around = match form {
        true if entries.len() > path.len() => &entries[..path.len()],
        false if entries.len() == path.len() => &entries[..],
        _ => return Err("the capture's path is not its site's".to_string()),
    };
    if around
        .iter()
        .any(|entry| !matches!(entry, crate::tables::Entry::Pass(_)))
    {
        return Err("the capture's site is inside a parallel form".to_string());
    }
    let deadlines = taken["deadlines"]
        .as_array()
        .ok_or("not a capture: no deadlines")?
        .iter()
        .map(|d| {
            d.as_i64()
                .ok_or("not a capture: a deadline is no whole number")
        })
        .collect::<Result<_, _>>()?;
    let mut values =
        crate::snapshot::decode(&taken["values"]).map_err(|e| format!("not a capture: {}", e.0))?;
    let bodies = match (form, taken.get("waiting")) {
        (true, Some(waiting)) => Some(read_bodies(waiting, &path, &mut values)?),
        _ => None,
    };
    Ok(Restore {
        site,
        path,
        values: values.into(),
        deadlines,
        bodies,
    })
}

/// The bodies of a capture taken around a parallel form: `waiting` names the bodies that
/// wait, each `{"body": entry}` with the site, path and deadlines where it suspended, or
/// marked `"again"`; the last of `values` are what each held there, one vector each, in
/// that order, and the one before them the values the bodies gave. Both are taken off.
fn read_bodies(
    waiting: &serde_json::Value,
    form: &[u32],
    values: &mut Vec<RValue>,
) -> Result<Bodies, String> {
    let waiting = waiting.as_array().ok_or("not a capture: no bodies")?;
    if values.len() < waiting.len() + 1 {
        return Err("not a capture: fewer values than its bodies hold".to_string());
    }
    let held = values.split_off(values.len() - waiting.len());
    let Some(RValue::Vector(given)) = values.pop() else {
        return Err("not a capture: no values its bodies gave".to_string());
    };
    let number = |value: &serde_json::Value| {
        value
            .as_u64()
            .and_then(|n| u32::try_from(n).ok())
            .ok_or_else(|| format!("not a capture: `{value}` is no 32-bit number"))
    };
    let mut bodies = std::collections::BTreeMap::new();
    for (body, held) in waiting.iter().zip(held) {
        let entry = number(&body["body"])?;
        let frame = match (body.get("site"), body["again"].as_bool()) {
            (Some(site), None | Some(false)) => {
                let site = number(site)?;
                let path = body["path"]
                    .as_array()
                    .ok_or("not a capture: a body has no path")?
                    .iter()
                    .map(number)
                    .collect::<Result<Vec<_>, _>>()?;
                let Some(entries) = crate::tables::site(site).map(|site| site.path) else {
                    return Err(format!(
                        "the capture names site {site}, which the program has not"
                    ));
                };
                // Down from the form, through its body's entry, and no parallel form after.
                let inside = path.len() == entries.len()
                    && path.len() > form.len()
                    && path[..form.len()] == *form
                    && path[form.len()] == entry
                    && entries[form.len() + 1..]
                        .iter()
                        .all(|e| matches!(e, crate::tables::Entry::Pass(_)));
                if !inside {
                    return Err("a body's path is not its site's".to_string());
                }
                let deadlines = body["deadlines"]
                    .as_array()
                    .ok_or("not a capture: a body has no deadlines")?
                    .iter()
                    .map(|d| {
                        d.as_i64()
                            .ok_or("not a capture: a deadline is no whole number")
                    })
                    .collect::<Result<_, _>>()?;
                let RValue::Vector(held) = held else {
                    return Err("not a capture: what a body held is no vector".to_string());
                };
                Some(Restore {
                    site,
                    path,
                    values: held.iter().cloned().collect(),
                    deadlines,
                    bodies: None,
                })
            }
            _ => None,
        };
        bodies.insert(entry, frame);
    }
    Ok(Bodies {
        path: form.to_vec(),
        values: given.iter().cloned().collect(),
        waiting: bodies,
    })
}

impl Runtime {
    /// What the runtime holds at a suspension that no capture takes, if anything: why the
    /// capture is refused. `deadlines` is how many the compiler saw around the site.
    fn holds_uncaptured(&self, deadlines: usize) -> Option<String> {
        let mut held = Vec::new();
        if !self.tickets.is_empty() {
            held.push(format!("{} tickets", self.tickets.len()));
        }
        if !self.ahead.is_empty() {
            held.push(format!("{} bodies run ahead", self.ahead.len()));
        }
        if !self.entered.is_empty() {
            held.push(format!("{} groups entered ahead", self.entered.len()));
        }
        if !self.held.is_empty() {
            held.push(format!("{} wakes of other bodies", self.held.len()));
        }
        if self.deadlines.len() != deadlines {
            held.push(format!(
                "{} deadlines where the program has {deadlines}",
                self.deadlines.len()
            ));
        }
        (!held.is_empty()).then(|| format!("the runtime holds {}", held.join(", ")))
    }

    /// Whether any active wave pass is probing branches before starting imports.
    fn is_probing(&self) -> bool {
        self.ahead.iter().any(|frame| frame.probing)
    }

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

#[cfg(not(target_arch = "wasm32"))]
thread_local! {
    // On a host, each test thread has its own runtime.
    static RUNTIME: RefCell<Runtime> = RefCell::new(Runtime::default());
}

#[cfg(target_arch = "wasm32")]
struct WasmRuntime(UnsafeCell<Option<Runtime>>);

// SAFETY: a wasm32-unknown-unknown module is single-threaded.
#[cfg(target_arch = "wasm32")]
unsafe impl Sync for WasmRuntime {}

#[cfg(target_arch = "wasm32")]
static RUNTIME: WasmRuntime = WasmRuntime(UnsafeCell::new(None));

#[inline(always)]
fn with<T>(f: impl FnOnce(&mut Runtime) -> T) -> T {
    #[cfg(target_arch = "wasm32")]
    {
        // SAFETY: wasm32-unknown-unknown is single-threaded and `with` is never reentered.
        let slot = unsafe { &mut *RUNTIME.0.get() };
        f(slot.get_or_insert_with(Runtime::default))
    }
    #[cfg(not(target_arch = "wasm32"))]
    {
        RUNTIME.with(|runtime| f(&mut runtime.borrow_mut()))
    }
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
    /// Close the innermost handle scope, carry `new` out under a handle of the enclosing
    /// scope's own, and release `old`. Gives the carried handle, or [`NO_HANDLE`] with the
    /// reason kept when no scope is open or `new` is not live.
    fn rt_scope_leave_replace(old: Handle, new: Handle) -> Handle {
        with(|runtime| match runtime.handles.leave_replace(old, new) {
            Ok(carried) => {
                let depth = runtime.handles.depth();
                runtime.free_buffers(depth);
                carried
            }
            Err(e) => {
                runtime.error = Some(e.to_string());
                NO_HANDLE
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
        with(|runtime| match (runtime.raised.take(), runtime.error.take()) {
            // An error the program raised with `fail`, where nothing caught it.
            (Some(Raised::Error(error)), _) => {
                let text = String::from_utf8_lossy(&json_of_error(&error)).into_owned();
                runtime.handles.put(RValue::Str(text.into()))
            }
            (None, Some(reason)) => runtime.handles.put(RValue::Str(reason.into())),
            (raised, None) => {
                runtime.raised = raised;
                NO_HANDLE
            }
            (raised, Some(reason)) => {
                runtime.raised = raised;
                runtime.handles.put(RValue::Str(reason.into()))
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
            let count = items.len();
            RValue::Set(RSet::from_items(items, count))
        }))
    }
}

export! {
    /// A map of the `pairs` entries at `entries`: each a key's handle, then its value's.
    fn rt_map(entries: *const Handle, pairs: u32) -> Handle {
        // SAFETY: the caller's promise; an entry is two handles.
        give(values(unsafe { slice(entries, pairs.saturating_mul(2)) }).map(|flat| {
            let mut flat = flat.into_iter();
            let pair_iter = std::iter::from_fn(|| Some((flat.next()?, flat.next()?)));
            RValue::Map(RMap::from_pairs(pair_iter, pairs as usize))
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
        with(|runtime| match runtime.handles.get(handle) {
            Some(RValue::Str(s)) => s.as_ptr(),
            _ => std::ptr::null(),
        })
    }
}

export! {
    /// A string value's length in bytes; 0 for anything but a string.
    fn rt_str_len(handle: Handle) -> u32 {
        with(|runtime| match runtime.handles.get(handle) {
            Some(RValue::Str(s)) => s.len() as u32,
            _ => 0,
        })
    }
}

export! {
    /// The items a collection form walks, as a vector: a vector's or a set's items, a map's
    /// entries, nothing for `nil`. Refuses anything else. A vector is shared, not copied.
    fn rt_seq_items(collection: Handle) -> Handle {
        with(|runtime| match runtime.handles.get(collection) {
            Some(RValue::Vector(items)) => {
                let shared = RValue::Vector(items.clone());
                runtime.handles.put(shared)
            }
            Some(other) => match ops::seq_items(other, "seq") {
                Ok(items) => runtime.handles.put(RValue::Vector(items.into())),
                Err(e) => {
                    runtime.error = Some(e.to_string());
                    NO_HANDLE
                }
            },
            None => {
                runtime.error = Some(format!("handle {collection} is not live"));
                NO_HANDLE
            }
        })
    }
}

export! {
    /// How many items a vector has; 0 for anything but a vector.
    fn rt_len(vector: Handle) -> u32 {
        with(|runtime| match runtime.handles.get(vector) {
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
            let item = match runtime.handles.get(vector) {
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
            let tail = match runtime.handles.get(vector) {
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
        with(|runtime| match runtime.handles.get(value) {
            Some(RValue::Vector(_) | RValue::Nil) => value,
            Some(other) => {
                runtime.error = Some(
                    OpError::TypeError {
                        op: "let",
                        expected: "a vector, a sequence or nil",
                        got: other.type_name(),
                    }
                    .to_string(),
                );
                NO_HANDLE
            }
            None => {
                runtime.error = Some(format!("handle {value} is not live"));
                NO_HANDLE
            }
        })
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
            let found = match runtime.handles.get(map) {
                Some(RValue::Map(m)) => m.get_str(key).cloned(),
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
    /// A map's value under the string key at `ptr`, or a set's matching string member, or
    /// `missing` when there is none or the target is neither. Never refuses.
    fn rt_get_key(target: Handle, ptr: *const u8, len: u32, missing: Handle) -> Handle {
        // SAFETY: the caller's promise.
        let Ok(key) = (unsafe { text(ptr, len) }) else {
            return missing;
        };
        with(|runtime| {
            let found = match runtime.handles.get(target) {
                Some(RValue::Map(m)) => m.get_str(key).cloned(),
                Some(RValue::Set(s)) if s.contains_str(key) => Some(RValue::Str(key.into())),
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
        with(|runtime| match runtime.handles.get(handle) {
            Some(_) if handle < 4 => handle,
            Some(value) => {
                let cloned = value.clone();
                runtime.handles.put(cloned)
            }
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
        let handles = unsafe { slice(chunks, len) };
        with(|runtime| {
            let mut out = Vec::new();
            for &h in handles {
                let Some(chunk) = runtime.handles.get(h) else {
                    runtime.error = Some(format!("handle {h} is not live"));
                    return NO_HANDLE;
                };
                match ops::seq_items(chunk, "mapcat") {
                    Ok(items) => out.extend(items),
                    Err(e) => {
                        runtime.error = Some(e.to_string());
                        return NO_HANDLE;
                    }
                }
            }
            runtime.handles.put(RValue::Vector(out.into()))
        })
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
        with(|runtime| {
            let Some(coll) = runtime.handles.get(collection) else {
                runtime.error = Some(format!("handle {collection} is not live"));
                return NO_HANDLE;
            };
            let Some(k) = runtime.handles.get(key) else {
                runtime.error = Some(format!("handle {key} is not live"));
                return NO_HANDLE;
            };
            match ops::lookup(coll, k) {
                Ok(Some(value)) => runtime.handles.put(value),
                Ok(None) => missing,
                Err(e) => {
                    runtime.error = Some(e.to_string());
                    NO_HANDLE
                }
            }
        })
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

/// An error an effect's import returned, as a value. An object is the error as it is.
/// Anything else is only a text.
fn error_of_answer(bytes: &[u8]) -> RValue {
    match serde_json::from_slice::<Value>(bytes) {
        Ok(json @ Value::Object(_)) => {
            value::decode_owned(json).unwrap_or_else(|e| refusal_error(&e.0))
        }
        Ok(Value::String(text)) => refusal_error(&text),
        _ => refusal_error(&String::from_utf8_lossy(bytes)),
    }
}

/// What an import answered, as the runtime keeps it, a plug is given it and a record holds
/// it: the value or the error in the exact encoding, as a group's outcome is. The import's
/// JSON is read once, here; a value that does not read is an error from then on.
fn answered(status: i32, bytes: Vec<u8>) -> Answer {
    let outcome = match status {
        0 => {
            let read = serde_json::from_slice::<Value>(&bytes)
                .map_err(|e| format!("an effect's value is not JSON: {e}"))
                .and_then(|json| value::decode_owned(json).map_err(|e| e.0))
                .and_then(|v| value::encode_exact_to_string(&v).map_err(|e| e.0));
            match read {
                Ok(text) => Outcome::Value(text.into_bytes()),
                Err(reason) => Outcome::Error(bytes_of_error(&refusal_error(&reason))),
            }
        }
        1 => Outcome::Error(bytes_of_error(&error_of_answer(&bytes))),
        2 => return Answer::NotYet(bytes),
        other => Outcome::Error(bytes_of_error(&error_value(
            "EFFECT_STATUS",
            &format!("an effect's import returned the status {other}"),
        ))),
    };
    Answer::Outcome(outcome)
}

/// An outcome's value or error, read from its exact encoding.
fn read_outcome(bytes: &[u8]) -> Result<RValue, String> {
    serde_json::from_slice::<Value>(bytes)
        .map_err(|e| e.to_string())
        .and_then(|json| value::decode_exact_owned(json).map_err(|e| e.0))
}

/// An error outcome as the value it raises.
fn error_of_outcome(bytes: &[u8]) -> RValue {
    read_outcome(bytes).unwrap_or_else(|reason| refusal_error(&reason))
}

/// `error` with the id of the step it came from as `stepId`, where it is a map that has
/// none: a handler can always ask which step failed.
fn with_step_id(error: RValue, site: u32) -> RValue {
    let RValue::Map(mut map) = error else {
        return error;
    };
    if map.get_str("stepId").is_some() {
        return RValue::Map(map);
    }
    let step_id = tables::with(|t| {
        let group_id = t.sites.get(site as usize)?.group?;
        Some(t.groups.get(group_id as usize)?.step_id.clone())
    });
    if let Some(step_id) = step_id {
        map.assoc(
            RValue::Str("stepId".to_string().into()),
            RValue::Str(step_id.into()),
        );
    }
    RValue::Map(map)
}

/// Uncatchable abort payload for a durable record whose payload fails to decode.
fn record_format_abort(message: &str) -> Vec<u8> {
    serde_json::json!({
        "code": "RECORD_FORMAT_INCOMPATIBLE",
        "message": message,
    })
    .to_string()
    .into_bytes()
}

/// An error value as the embedder is given it, when it ends the program: its JSON.
fn json_of_error(error: &RValue) -> Vec<u8> {
    match value::encode_to_string(error) {
        Ok(json) => json.into_bytes(),
        Err(e) => value::encode_to_string(&refusal_error(&e.0))
            .expect("an error of strings encodes")
            .into_bytes(),
    }
}

/// An error value as the bytes of an outcome: its exact encoding.
fn bytes_of_error(error: &RValue) -> Vec<u8> {
    match value::encode_exact_to_string(error) {
        Ok(text) => text.into_bytes(),
        Err(e) => value::encode_exact_to_string(&refusal_error(&e.0))
            .expect("an error of strings encodes")
            .into_bytes(),
    }
}

export! {
    /// The running program's site and group tables, as the JSON text the compiler wrote.
    /// Gives 1, or 0 with the reason kept.
    fn rt_tables(ptr: *const u8, len: u32) -> i32 {
        // SAFETY: the caller's promise.
        // Tables that could give two places one key are refused: their records could be
        // replayed for, or deleted with, another place's.
        match tables::Tables::parse(unsafe { slice(ptr, len) })
            .and_then(|parsed| parsed.check_keys().map(|()| parsed))
        {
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
        // SAFETY: the caller's promise.
        let path_slice = unsafe { slice(path, path_len) };
        let state = with(|runtime| {
            if matches!(runtime.raised, Some(Raised::Aborted(_))) {
                runtime.call = None;
                return None;
            }
            let ahead = !runtime.ahead.is_empty();
            let probing = runtime.is_probing();
            let known = if !runtime.tickets.is_empty() {
                let key = (site, path_slice.to_vec());
                if ahead {
                    runtime.tickets.get(&key).map(|entry| match entry {
                        Ticketed::Outcome(outcome) => (Some(Answer::Outcome(outcome.clone())), 0),
                        Ticketed::Skipped => (Some(Answer::Skipped), 0),
                        Ticketed::Settled(Answer::Outcome(outcome)) => {
                            (Some(Answer::Outcome(outcome.clone())), 0)
                        }
                        Ticketed::Pending => {
                            if probing {
                                if let Some(frame) = runtime.ahead.last_mut() {
                                    frame.pending = true;
                                }
                                (None, 0)
                            } else {
                                (None, 2)
                            }
                        }
                        // Not answered yet, or only after a suspension: the body stops here.
                        Ticketed::Deferred | Ticketed::Started(_) | Ticketed::Settled(_) => {
                            (None, 0)
                        }
                    })
                } else {
                    runtime.tickets.remove(&key).map(|entry| match entry {
                        Ticketed::Outcome(outcome) => (Some(Answer::Outcome(outcome)), 0),
                        Ticketed::Skipped => (Some(Answer::Skipped), 0),
                        Ticketed::Settled(answer) => (Some(answer), 0),
                        // The call was not made: it is made now, in its turn.
                        Ticketed::Pending | Ticketed::Deferred | Ticketed::Started(_) => (None, 1),
                    })
                }
            } else {
                None
            };
            if let Some((answer, 0)) = known {
                runtime.call = Some(Call {
                    site,
                    path: path_slice.to_vec(),
                    arguments: Vec::new(),
                    answer,
                });
                return Some((ahead, probing, true, None));
            }
            let encoded = (|| -> Result<Vec<u8>, RValue> {
                let refused = |reason: String| refusal_error(&reason);
                let input_val = runtime
                    .handles
                    .get(input)
                    .ok_or_else(|| refused(format!("handle {input} is not live")))?;
                let mut buf = String::from("{\"input\":");
                value::encode_into(&mut buf, input_val).map_err(|e| refused(e.0))?;
                if options != NO_HANDLE {
                    let options_val = runtime
                        .handles
                        .get(options)
                        .ok_or_else(|| refused(format!("handle {options} is not live")))?;
                    buf.push_str(",\"options\":");
                    value::encode_into(&mut buf, options_val).map_err(|e| refused(e.0))?;
                }
                buf.push('}');
                Ok(buf.into_bytes())
            })();
            match encoded {
                Ok(arguments) => {
                    if let Some((answer, run)) = known {
                        runtime.call = Some(Call {
                            site,
                            path: path_slice.to_vec(),
                            arguments,
                            answer,
                        });
                        Some((ahead, probing, true, Some((Vec::new(), run))))
                    } else {
                        Some((ahead, probing, false, Some((arguments, 0))))
                    }
                }
                Err(error) => {
                    runtime.raised = Some(Raised::Error(error));
                    runtime.call = None;
                    None
                }
            }
        });
        let Some((ahead, probing, done, encoded)) = state else {
            return 0;
        };
        if done {
            return encoded.map_or(0, |(_, run)| run);
        }
        let arguments = encoded.expect("encoded arguments").0;
        let path = path_slice.to_vec();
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
                let required_err = tables::with(|t| {
                    let facts = t.sites.get(site as usize)?;
                    if facts.required.is_empty() {
                        return None;
                    }
                    let group = facts.group.and_then(|g| t.groups.get(g as usize));
                    let (namespace, member) =
                        facts.effect.split_once('/').unwrap_or((&facts.effect, ""));
                    let step = required::Step {
                        id: group.map_or("", |g| g.step_id.as_str()),
                        name: group.and_then(|g| g.name.as_deref()),
                        kind: group.map_or("Effect", |g| g.kind.as_str()),
                        namespace,
                        member,
                    };
                    with(|runtime| {
                        runtime
                            .handles
                            .get(input)
                            .and_then(|v| required::check(step, v, &facts.required))
                    })
                });
                if let Some(error) = required_err {
                    let error = value::decode_owned(error).unwrap_or_else(|e| refusal_error(&e.0));
                    with(|runtime| {
                        runtime.raised = Some(Raised::Error(error));
                        runtime.call = None;
                    });
                    return 0;
                }
                if probing {
                    // During a probe pass, defer starting the import until all sibling
                    // branches in the wave have been checked without aborting.
                    let key = (site, path.clone());
                    with(|runtime| {
                        runtime.tickets.insert(key, Ticketed::Pending);
                        if let Some(frame) = runtime.ahead.last_mut() {
                            frame.pending = true;
                        }
                    });
                    (None, 0)
                } else {
                    // Ahead of its turn a call is started, not made: 2.
                    (None, if ahead { 2 } else { 1 })
                }
            }
            Before::Use(outcome) => {
                // Fail closed with an uncatchable abort if a recorded payload is corrupt.
                let (what, bytes) = match &outcome {
                    Outcome::Value(bytes) => ("value", bytes),
                    Outcome::Error(bytes) => ("error", bytes),
                };
                if let Err(reason) = read_outcome(bytes) {
                    let payload = record_format_abort(&format!(
                        "a recorded effect's {what} does not read: {reason}"
                    ));
                    with(|runtime| {
                        runtime.raised = Some(Raised::Aborted(payload));
                        runtime.call = None;
                    });
                    return 0;
                }
                if ahead {
                    let key = (site, path.clone());
                    with(|runtime| {
                        runtime
                            .tickets
                            .insert(key, Ticketed::Outcome(outcome.clone()));
                    });
                }
                (Some(Answer::Outcome(outcome)), 0)
            }
            Before::Skipped => {
                if ahead {
                    let key = (site, path.clone());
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
        let answer = answered(status, bytes);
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
                Some(Answer::Outcome(Outcome::Value(bytes))) => match read_outcome(&bytes) {
                    Ok(value) => return with(|runtime| runtime.handles.put(value)),
                    Err(_) => Raised::Ahead,
                },
                Some(Answer::Outcome(Outcome::Error(bytes))) => {
                    Raised::Error(with_step_id(error_of_outcome(&bytes), call.site))
                }
                _ => Raised::Ahead,
            };
            with(|runtime| runtime.raised = Some(raised));
            return NO_HANDLE;
        }
        let place = Place {
            id: call.site,
            path: &call.path,
        };
        let (after, wake) = plug::with_hook(|hook| match (hook, call.answer) {
            (_, None) => (
                After::Continue(Outcome::Error(bytes_of_error(&error_value(
                    "EFFECT_NOT_CALLED",
                    "an effect's import was not called",
                )))),
                None,
            ),
            (_, Some(Answer::Skipped)) => unreachable!("handled above"),
            (Some(hook), Some(Answer::Outcome(outcome))) => {
                (hook.after_effect(place, Settled::Outcome(&outcome)), None)
            }
            (Some(hook), Some(Answer::NotYet(wake))) => {
                let after = hook.after_effect(place, Settled::NotYet { wake: &wake });
                (after, Some(wake))
            }
            (None, Some(Answer::Outcome(outcome))) => (After::Continue(outcome), None),
            // With no plug nothing could resume the program.
            (None, Some(Answer::NotYet(_))) => (
                After::Continue(Outcome::Error(bytes_of_error(&error_value(
                    "CANNOT_SUSPEND",
                    "an effect asked to suspend, and this program has no plug to resume it",
                )))),
                None,
            ),
        });
        let raised = match after {
            After::Continue(Outcome::Value(bytes)) => match read_outcome(&bytes) {
                Ok(value) => return with(|runtime| runtime.handles.put(value)),
                Err(reason) => Raised::Error(refusal_error(&reason)),
            },
            After::Continue(Outcome::Error(bytes)) => {
                Raised::Error(with_step_id(error_of_outcome(&bytes), call.site))
            }
            After::Suspend => Raised::Suspended(match wake {
                Some(wake) => vec![wake],
                None => Vec::new(),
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
    /// Gives 1, or 0 with the reason kept when either is not a whole number or `millis <= 0`.
    fn rt_deadline_enter(now: Handle, millis: Handle) -> i32 {
        with(|runtime| {
            let whole = |handle: Handle| runtime.handles.get(handle).and_then(value::whole_i64);
            match (whole(now), whole(millis)) {
                (Some(now), Some(millis)) if millis > 0 => {
                    let expiry = now.saturating_add(millis);
                    let expiry = runtime.deadlines.last().map_or(expiry, |outer| expiry.min(*outer));
                    runtime.deadlines.push(expiry);
                    1
                }
                _ => {
                    runtime.error = Some(
                        "a deadline needs the clock's time as a whole number and its own length \
                         as a positive whole number of milliseconds (> 0)"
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
                    wave.tickets.push(ticket);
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
    /// A parallel form begins a wave pass: with `probing != 0` (or inside an enclosing probe),
    /// bodies run ahead to check hooks and records without starting imports; with `probing == 0`,
    /// pending calls are started.
    fn rt_ahead_begin(probing: i32) {
        with(|runtime| {
            let probing = probing != 0 || runtime.is_probing();
            runtime.ahead.push(AheadFrame {
                probing,
                pending: false,
                tickets: Vec::new(),
            });
        });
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
    /// The wave pass ends. For a probe pass, gives 1 when at least one call is ready to start
    /// and no abort occurred (propagating to an enclosing probe instead if one is active), or 0
    /// to end the waves. For a start pass, gives how many calls it started and that are not
    /// answered: the tickets to wait for, from [`rt_ticket_next`].
    fn rt_ahead_end() -> u32 {
        with(|runtime| {
            let frame = runtime.ahead.pop().unwrap_or_default();
            if matches!(runtime.raised, Some(Raised::Aborted(_))) {
                runtime.waited.clear();
                runtime.taken = 0;
                return 0;
            }
            if frame.probing {
                if frame.pending {
                    if let Some(outer) = runtime.ahead.last_mut()
                        && outer.probing
                    {
                        outer.pending = true;
                        return 0;
                    }
                    return 1;
                }
                return 0;
            }
            runtime.waited = frame
                .tickets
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
        let answer = answered(status, bytes);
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
    /// Catch a failure unwinding from a `future` branch and wrap it in an unconstructible
    /// [`RValue::DeferredError`], to be raised when `@future` is dereferenced.
    /// Gives [`NO_HANDLE`] for a suspension or abort, which must not be deferred.
    fn rt_defer_error() -> Handle {
        with(|runtime| match runtime.raised.take() {
            Some(Raised::Error(error)) => {
                runtime.error = None;
                runtime.handles.put(RValue::deferred(error))
            }
            Some(other) => {
                runtime.raised = Some(other);
                NO_HANDLE
            }
            None => match runtime.error.take() {
                Some(reason) => runtime
                    .handles
                    .put(RValue::deferred(refusal_error(&reason))),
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
                        json_of_error(&refusal_error(&String::from_utf8_lossy(&bytes)))
                    }
                }
                (Some(Raised::Error(error)), _) => json_of_error(&error),
                (None, Some(reason)) => json_of_error(&refusal_error(&reason)),
                (Some(Raised::Ahead), _) | (None, None) => {
                    json_of_error(&refusal_error("the program gave no value"))
                }
            };
            let s = String::from_utf8(text)
                .unwrap_or_else(|e| String::from_utf8_lossy(e.as_bytes()).into_owned());
            runtime.handles.put(RValue::Str(s.into()))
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
    /// Whether the program is suspending: 1 when what unwinds is a suspension.
    fn rt_suspending() -> i32 {
        with(|runtime| i32::from(matches!(runtime.raised, Some(Raised::Suspended(_)))))
    }
}

export! {
    /// Hold the value of `handle` among those live where the program is suspending.
    fn rt_capture(handle: Handle) {
        with(|runtime| match runtime.handles.get(handle) {
            Some(value) => {
                let value = RValue::clone(value);
                runtime.capture.push(value);
            }
            None => {
                runtime.capture_refused = Some(format!("handle {handle} is not live"));
                runtime.capture.push(RValue::Nil);
            }
        });
    }
}

export! {
    /// Hold the `count` values whose handles are at `handles`, as one vector: the results a
    /// mapping form has so far.
    fn rt_capture_items(handles: *const Handle, count: u32) {
        // SAFETY: the caller's promise.
        let handles = unsafe { slice(handles, count) };
        match values(handles) {
            Ok(items) => with(|runtime| runtime.capture.push(RValue::Vector(items.into()))),
            Err(reason) => with(|runtime| {
                runtime.capture_refused = Some(reason);
                runtime.capture.push(RValue::Nil);
            }),
        }
    }
}

export! {
    /// The last `count` values held for a capture, as one vector in their place: the values
    /// the bodies of a parallel form gave.
    fn rt_capture_vector(count: u32) {
        with(|runtime| {
            let at = runtime.capture.len().saturating_sub(count as usize);
            let items: Vec<RValue> = runtime.capture.split_off(at);
            runtime.capture.push(RValue::Vector(items.into()));
        });
    }
}

export! {
    /// The values live where the program is suspending are gathered: take them, with the
    /// site and the path where it suspends and the deadlines around it.
    ///
    /// What is taken is JSON: `{"site": n, "path": [...], "deadlines": [...], "values":
    /// {...}}`, the values as [`crate::snapshot::encode`] writes them; or, where they have
    /// no snapshot, `{"site": n, "path": [...], "refused": "why"}`.
    ///
    /// `deadlines` is how many deadlines the compiler saw around the site. What is taken is
    /// refused where the runtime holds anything a capture does not take: more or fewer
    /// deadlines than that, or what only a parallel form running holds (tickets, bodies run
    /// ahead, groups entered ahead, wakes held). Every value it takes is good for the module
    /// whose fingerprint is `build`.
    fn rt_capture_end(site: u32, path: *const u32, path_len: u32, deadlines: u32) {
        // SAFETY: the caller's promise.
        let path = unsafe { slice(path, path_len) }.to_vec();
        capture_end(site, path, deadlines, false);
    }
}

export! {
    /// [`rt_capture_end`] where a parallel form that no other is around suspends: `site` is
    /// the form's first and `path` the form's own. The last value gathered is the values its
    /// bodies gave, as a vector. The bodies that wait are taken from where they suspended
    /// ([`rt_frame_keep`]): under `"waiting"`, each with its entry in the path and the site,
    /// path and deadlines it kept, or marked `"again"` where it kept none; what each held is
    /// one more vector after the others. What else the runtime holds of the form (tickets,
    /// bodies run ahead, groups entered ahead, wakes) is not taken: a restore rebuilds it.
    /// The capture is marked `"form": true`.
    fn rt_capture_form_end(site: u32, path: *const u32, path_len: u32, deadlines: u32) {
        // SAFETY: the caller's promise.
        let path = unsafe { slice(path, path_len) }.to_vec();
        capture_end(site, path, deadlines, true);
    }
}

/// Take what [`rt_capture`] and [`rt_capture_items`] gathered, and offer it to the plug
/// where it was not refused.
fn capture_end(site: u32, path: Vec<u32>, deadlines: u32, form: bool) {
    let offered = with(|runtime| {
        let mut values = std::mem::take(&mut runtime.capture);
        let mut waiting = Vec::new();
        if form {
            for (at, kept) in std::mem::take(&mut runtime.kept) {
                let entry = match at.split_last() {
                    Some((entry, around)) if *around == path[..] => *entry,
                    _ => continue,
                };
                waiting.push(match kept {
                    Some(frame) => {
                        values.push(RValue::Vector(frame.values.into_iter().collect()));
                        serde_json::json!({
                            "body": entry,
                            "site": frame.site,
                            "path": frame.path,
                            "deadlines": frame.deadlines,
                        })
                    }
                    None => {
                        values.push(RValue::Vector(Vec::new().into()));
                        serde_json::json!({"body": entry, "again": true})
                    }
                });
            }
        }
        let refused = runtime.capture_refused.take().or_else(|| match form {
            true => (runtime.deadlines.len() != deadlines as usize).then(|| {
                format!(
                    "{} deadlines where the program has {deadlines}",
                    runtime.deadlines.len()
                )
            }),
            false => runtime.holds_uncaptured(deadlines as usize),
        });
        let mut taken = serde_json::json!({"site": site, "path": path, "build": runtime.build});
        if form {
            taken["form"] = serde_json::Value::Bool(true);
            taken["waiting"] = serde_json::Value::Array(waiting);
        }
        match refused.map_or_else(
            || crate::snapshot::encode(&values).map_err(|e| e.to_string()),
            Err,
        ) {
            Ok(encoded) => {
                taken["deadlines"] = serde_json::json!(runtime.deadlines);
                taken["values"] = encoded;
            }
            Err(why) => taken["refused"] = serde_json::Value::String(why),
        }
        let offered = taken.get("refused").is_none();
        let bytes = taken.to_string().into_bytes();
        let at = Box::new([bytes.as_ptr() as u32, bytes.len() as u32]);
        runtime.snapshot = Some((bytes, at));
        offered
    });
    if offered {
        let bytes = with(|runtime| runtime.snapshot.as_ref().map(|(b, _)| b.clone()));
        if let Some(bytes) = bytes {
            plug::with_hook(|hook| {
                if let Some(hook) = hook {
                    hook.captured(&bytes);
                }
            });
        }
    }
}

export! {
    /// The fingerprint of the module running, as the compiler wrote it: what was taken where
    /// the program suspends is good for this module and no other.
    fn rt_build(ptr: *const u8, len: u32) {
        // SAFETY: the caller's promise.
        let build = unsafe { text(ptr, len) }.ok().map(str::to_string);
        with(|runtime| runtime.build = build);
    }
}

export! {
    /// The address of two 32-bit integers, the address and length of what was taken where
    /// the program last suspended ([`rt_capture_end`]); 0 when nothing was.
    fn rt_snapshot_taken() -> *const u32 {
        with(|runtime| {
            runtime
                .snapshot
                .as_ref()
                .map_or(std::ptr::null(), |(_, at)| at.as_ptr())
        })
    }
}

export! {
    /// At the start of a run, before the program: ask the plug for a capture to resume from
    /// ([`Hook::restore`](crate::hook::Hook::restore)), and hold it for the program to take
    /// on its way down to the site. 1 when there is one to restore; 0 when the run starts
    /// from the start, because there is none, or the one there is was taken by another
    /// build, names a site inside a parallel form, or cannot be read.
    fn rt_restore_begin() -> i32 {
        let Some(bytes) = plug::with_hook(|hook| hook.and_then(|hook| hook.restore())) else {
            return 0;
        };
        let build = with(|runtime| runtime.build.clone());
        match read_capture(&bytes, build.as_deref()) {
            Ok(restore) => with(|runtime| {
                runtime.restore = Some(restore);
                1
            }),
            Err(_) => 0,
        }
    }
}

export! {
    /// The site a capture being restored was taken at: the program goes down to it. -1 when
    /// nothing is being restored.
    fn rt_restore_target() -> i32 {
        with(|runtime| runtime.restore.as_ref().map_or(-1, |r| r.site as i32))
    }
}

/// The program takes other than the capture holds: it was not taken where the program is
/// going. Abort, rather than run on from state that is not the program's own.
fn restore_mismatch(runtime: &mut Runtime) {
    runtime.restore = None;
    let why = "the program did not take what the capture holds";
    runtime.raised = Some(Raised::Aborted(
        serde_json::json!({ "error": why }).to_string().into_bytes(),
    ));
}

export! {
    /// The next value the capture holds, in the order the site's live map gives them. 0, and
    /// the run aborts, where it holds no more.
    fn rt_restore_next() -> Handle {
        with(|runtime| match runtime.restore.as_mut().and_then(|r| r.values.pop_front()) {
            Some(value) => runtime.handles.put(value),
            None => {
                restore_mismatch(runtime);
                NO_HANDLE
            }
        })
    }
}

export! {
    /// The results a mapping form had where the capture was taken, the next value it holds:
    /// each written as a handle at `handles`, in order. How many there are; the program
    /// allocated room for every item of the form. `u32::MAX`, and the run aborts, where the
    /// capture holds no such results.
    fn rt_restore_items(handles: *mut Handle, room: u32) -> u32 {
        let value = with(|runtime| runtime.restore.as_mut().and_then(|r| r.values.pop_front()));
        let items = match value {
            Some(RValue::Vector(items)) if items.len() <= room as usize => items,
            _ => {
                with(restore_mismatch);
                return u32::MAX;
            }
        };
        for (i, item) in items.iter().enumerate() {
            let handle = with(|runtime| runtime.handles.put(item.clone()));
            // SAFETY: the caller's promise: room for `room` handles at `handles`.
            unsafe { *handles.add(i) = handle };
        }
        items.len() as u32
    }
}

export! {
    /// Entry `at` of the path where the capture was taken: the pass a loop or mapping form
    /// was on.
    fn rt_restore_pass(at: u32) -> u32 {
        with(|runtime| {
            runtime
                .restore
                .as_ref()
                .and_then(|r| r.path.get(at as usize).copied())
                .unwrap_or(0)
        })
    }
}

export! {
    /// The program has reached the site the capture was taken at: what it holds has all
    /// been taken, the deadlines the program entered on its way down are the ones the
    /// capture holds, and the run goes on as any does. 1; 0, and the run aborts, where the
    /// program took more or less than the capture holds, or is under other deadlines: it was
    /// not taken where the program is.
    fn rt_restore_end(site: u32) -> i32 {
        with(|runtime| match runtime.restore.take() {
            Some(r)
                if r.site == site && r.values.is_empty() && r.deadlines == runtime.deadlines =>
            {
                // Around a parallel form: its bodies are restored as each begins.
                if let Some(bodies) = r.bodies {
                    runtime.resuming = Some(bodies);
                }
                1
            }
            _ => {
                restore_mismatch(runtime);
                0
            }
        })
    }
}

export! {
    /// Whether what unwinds is a body of a parallel form stopping where it can keep what it
    /// holds ([`rt_frame_keep`]): run ahead, where no answer is known yet, or in its turn,
    /// where it suspends. 1 where it is.
    fn rt_frame_stopping() -> i32 {
        with(|runtime| {
            i32::from(matches!(
                runtime.raised,
                Some(Raised::Ahead | Raised::Suspended(_))
            ))
        })
    }
}

export! {
    /// A body of a parallel form stopped at `site`, on `path`: keep what [`rt_capture`] and
    /// [`rt_capture_items`] gathered, as a capture holds it, by the first `depth` entries of
    /// the path, where the body began. Run ahead, the next wave goes down to it; in its turn,
    /// where it suspends, the form's capture takes it. A value that cannot be taken leaves
    /// nothing kept, and the body is run from its start.
    fn rt_frame_keep(site: u32, path: *const u32, path_len: u32, depth: u32) {
        // SAFETY: the caller's promise.
        let path = unsafe { slice(path, path_len) }.to_vec();
        with(|runtime| {
            let values = std::mem::take(&mut runtime.capture);
            let refused = runtime.capture_refused.take().is_some();
            let at = path[..(depth as usize).min(path.len())].to_vec();
            let frame = (!refused).then(|| Restore {
                site,
                path,
                values: values.into(),
                deadlines: runtime.deadlines.clone(),
                bodies: None,
            });
            match (&runtime.raised, frame) {
                (Some(Raised::Ahead), Some(frame)) => {
                    runtime.frames.insert(at, Frame::At(frame));
                }
                (Some(Raised::Suspended(_)), frame) => {
                    runtime.kept.insert(at, frame);
                }
                _ => {}
            }
        });
    }
}

export! {
    /// A body of a parallel form run ahead begins, at `path`: where the wave before kept a
    /// frame for it, or a capture restored holds one, it is restored as a capture is, and its
    /// site given, for the body to go down to; -2 where the body ended, and is passed over;
    /// else -1, and it runs from its start.
    fn rt_frame_resume(path: *const u32, path_len: u32) -> i32 {
        // SAFETY: the caller's promise.
        let path = unsafe { slice(path, path_len) };
        with(|runtime| {
            if let Some(frame) = runtime.frames.remove(path) {
                return match frame {
                    Frame::At(frame) => {
                        let site = frame.site as i32;
                        runtime.restore = Some(frame);
                        site
                    }
                    Frame::Ended => {
                        runtime.frames.insert(path.to_vec(), Frame::Ended);
                        -2
                    }
                };
            }
            let Some(bodies) = &runtime.resuming else {
                return -1;
            };
            let Some(entry) = bodies.entry(path) else {
                return -1;
            };
            match bodies.waiting.get(&entry) {
                Some(Some(frame)) => {
                    let frame = Restore {
                        site: frame.site,
                        path: frame.path.clone(),
                        values: frame.values.clone(),
                        deadlines: frame.deadlines.clone(),
                        bodies: None,
                    };
                    let site = frame.site as i32;
                    runtime.restore = Some(frame);
                    site
                }
                Some(None) => -1,
                None if (entry as usize) < bodies.values.len() => -2,
                None => -1,
            }
        })
    }
}

export! {
    /// A body of a parallel form run ahead ended, at `path`: later waves pass it over
    /// ([`rt_frame_resume`] gives -2), as nothing it computed ahead is kept.
    fn rt_frame_done(path: *const u32, path_len: u32) {
        // SAFETY: the caller's promise.
        let path = unsafe { slice(path, path_len) }.to_vec();
        with(|runtime| {
            runtime.frames.insert(path, Frame::Ended);
        });
    }
}

export! {
    /// A parallel form that no other is around begins: what bodies kept before it is dropped.
    fn rt_frames_clear() {
        with(|runtime| {
            runtime.frames.clear();
            runtime.kept.clear();
            runtime.resuming = None;
        });
    }
}

export! {
    /// A body of a parallel form begins its turn, at `path`. Where a capture restored to the
    /// form holds it: its site, restored as a capture is, for the body to go down to, where
    /// it was waiting and kept where; -3 where it ended, and its value is
    /// [`rt_body_value`]'s. Else -1, and the body runs from its start.
    fn rt_body_resume(path: *const u32, path_len: u32) -> i32 {
        // SAFETY: the caller's promise.
        let path = unsafe { slice(path, path_len) };
        with(|runtime| {
            let Some(bodies) = runtime.resuming.as_mut() else {
                return -1;
            };
            let Some(entry) = bodies.entry(path) else {
                return -1;
            };
            match bodies.waiting.remove(&entry) {
                Some(Some(frame)) => {
                    let site = frame.site as i32;
                    runtime.restore = Some(frame);
                    site
                }
                Some(None) => -1,
                None if (entry as usize) < bodies.values.len() => -3,
                None => -1,
            }
        })
    }
}

export! {
    /// The value the body at `path` gave, as the capture restored holds it ([`rt_body_resume`]
    /// gave -3). 0, and the run aborts, where it holds none.
    fn rt_body_value(path: *const u32, path_len: u32) -> Handle {
        // SAFETY: the caller's promise.
        let path = unsafe { slice(path, path_len) };
        with(|runtime| {
            let value = runtime.resuming.as_ref().and_then(|bodies| {
                let entry = bodies.entry(path)?;
                bodies.values.get(entry as usize).cloned()
            });
            match value {
                Some(value) => runtime.handles.put(value),
                None => {
                    restore_mismatch(runtime);
                    NO_HANDLE
                }
            }
        })
    }
}

export! {
    /// The body of a parallel form at `path` waits, in its turn: where it kept nothing where
    /// it suspended, the form's capture runs it from its start.
    fn rt_body_waits(path: *const u32, path_len: u32) {
        // SAFETY: the caller's promise.
        let path = unsafe { slice(path, path_len) }.to_vec();
        with(|runtime| {
            runtime.kept.entry(path).or_insert(None);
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
        // SAFETY: the caller's promise.
        let path_slice = unsafe { slice(path, path_len) };
        let (ahead, kept) = match with(|runtime| {
            if matches!(runtime.raised, Some(Raised::Aborted(_))) {
                return None;
            }
            let ahead = !runtime.ahead.is_empty();
            let kept = if !runtime.entered.is_empty() {
                let key = (group, path_slice.to_vec());
                match ahead {
                    true => runtime.entered.get(&key).cloned(),
                    false => runtime.entered.remove(&key),
                }
            } else {
                None
            };
            Some((ahead, kept))
        }) {
            Some(state) => state,
            None => return 1,
        };
        let entered = kept.unwrap_or_else(|| {
            let entered = plug::with_hook(|hook| match hook {
                Some(hook) => hook.group_enter(Place {
                    id: group,
                    path: path_slice,
                }),
                None => GroupEnter::Run,
            });
            if ahead {
                let key = (group, path_slice.to_vec());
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
            GroupEnter::Skip(GroupOutcome::Value(bytes)) => {
                match serde_json::from_slice::<Value>(&bytes)
                    .map_err(|e| e.to_string())
                    .and_then(|stored| value::decode_exact_owned(stored).map_err(|e| e.0))
                {
                    Ok(value) => Ok(value),
                    Err(reason) => {
                        let payload = record_format_abort(&format!(
                            "a group's recorded value does not read: {reason}"
                        ));
                        with(|runtime| {
                            if ahead {
                                runtime.entered.insert(
                                    (group, path_slice.to_vec()),
                                    GroupEnter::Abort(payload.clone()),
                                );
                            }
                            runtime.raised = Some(Raised::Aborted(payload));
                            runtime.skipped = None;
                        });
                        return 1;
                    }
                }
            }
            GroupEnter::Skip(GroupOutcome::Error(bytes)) => {
                match serde_json::from_slice::<Value>(&bytes)
                    .map_err(|e| e.to_string())
                    .and_then(|stored| value::decode_exact_owned(stored).map_err(|e| e.0))
                {
                    Ok(error) => Err(error),
                    Err(reason) => {
                        let payload = record_format_abort(&format!(
                            "a group's recorded error does not read: {reason}"
                        ));
                        with(|runtime| {
                            if ahead {
                                runtime.entered.insert(
                                    (group, path_slice.to_vec()),
                                    GroupEnter::Abort(payload.clone()),
                                );
                            }
                            runtime.raised = Some(Raised::Aborted(payload));
                            runtime.skipped = None;
                        });
                        return 1;
                    }
                }
            }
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
        // Ahead of its turn a group has no outcome yet: it ends when its turn comes.
        let outcome = with(|runtime| {
            if !runtime.ahead.is_empty() {
                return None;
            }
            // An outcome that cannot be stored (one that holds a future's failure not yet read)
            // is not recorded: the group runs again on replay, as one that suspended does,
            // rather than read back a value in place of the failure.
            if value != NO_HANDLE {
                return runtime
                    .handles
                    .get(value)
                    .and_then(|v| value::encode_exact_to_string(v).ok())
                    .map(|text| GroupOutcome::Value(text.into_bytes()));
            }
            // A refusal becomes the error it would be caught as.
            if runtime.raised.is_none()
                && let Some(reason) = runtime.error.take()
            {
                runtime.raised = Some(Raised::Error(refusal_error(&reason)));
            }
            match &runtime.raised {
                Some(Raised::Error(error)) => value::encode_exact_to_string(error)
                    .ok()
                    .map(|text| GroupOutcome::Error(text.into_bytes())),
                _ => None,
            }
        });
        if let Some(outcome) = outcome {
            // SAFETY: the caller's promise.
            let path = unsafe { slice(path, path_len) };
            plug::with_hook(|hook| {
                if let Some(hook) = hook {
                    hook.group_exit(Place { id: group, path }, &outcome);
                }
            });
        }
    }
}

export! {
    /// Just after a `fail` the author wrote raised its error: tell the plug, with the error
    /// unwinding. Nothing changes: the error goes on unwinding. The plug is not told of a
    /// `fail` run ahead of its turn (it is told when the turn comes), nor of one whose error
    /// did not come to be (an operator's refusal).
    fn rt_fail_report(fail: u32, path: *const u32, path_len: u32) {
        let error = with(|runtime| {
            if !runtime.ahead.is_empty() {
                return None;
            }
            match &runtime.raised {
                Some(Raised::Error(error)) => value::encode_exact_to_string(error).ok(),
                _ => None,
            }
        });
        if let Some(error) = error {
            // SAFETY: the caller's promise.
            let path = unsafe { slice(path, path_len) };
            plug::with_hook(|hook| {
                if let Some(hook) = hook {
                    hook.fail(Place { id: fail, path }, error.as_bytes());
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
            value::decode_owned(parsed).map_err(|e| e.0)
        }))
    }
}

export! {
    /// JSON text the compiler wrote for a literal, as a value: its doubles stay doubles.
    fn rt_json_literal(ptr: *const u8, len: u32) -> Handle {
        // SAFETY: the caller's promise.
        give(unsafe { text(ptr, len) }.and_then(|json| {
            let parsed = serde_json::from_str(json).map_err(|e| format!("invalid JSON: {e}"))?;
            value::decode_literal_owned(parsed).map_err(|e| e.0)
        }))
    }
}

export! {
    /// A value leaving the program, as a string value of its JSON text.
    fn rt_json_encode(handle: Handle) -> Handle {
        with(|runtime| {
            let Some(v) = runtime.handles.get(handle) else {
                runtime.error = Some(format!("handle {handle} is not live"));
                return NO_HANDLE;
            };
            match value::encode_to_string(v) {
                Ok(json) => runtime.handles.put(RValue::Str(json.into())),
                Err(e) => {
                    runtime.error = Some(e.0);
                    NO_HANDLE
                }
            }
        })
    }
}

export! {
    /// A value to store, as a string value of its exact encoding: what JSON would change (a
    /// set, a map's key order, a key that is not a string) is kept.
    fn rt_exact_encode(handle: Handle) -> Handle {
        with(|runtime| {
            let Some(v) = runtime.handles.get(handle) else {
                runtime.error = Some(format!("handle {handle} is not live"));
                return NO_HANDLE;
            };
            match value::encode_exact_to_string(v) {
                Ok(encoded) => runtime.handles.put(RValue::Str(encoded.into())),
                Err(error) => {
                    runtime.error = Some(error.0);
                    NO_HANDLE
                }
            }
        })
    }
}

export! {
    /// A stored value read back from its exact encoding.
    fn rt_exact_decode(ptr: *const u8, len: u32) -> Handle {
        // SAFETY: the caller's promise.
        give(unsafe { text(ptr, len) }.and_then(|stored| {
            let parsed = serde_json::from_str(stored).map_err(|e| format!("invalid store: {e}"))?;
            value::decode_exact_owned(parsed).map_err(|e| e.0)
        }))
    }
}

// ============================================================================
// Operators
// ============================================================================

#[inline(always)]
fn fast_bin_long(
    args: &[Handle],
    i_op: impl FnOnce(i64, i64) -> Option<i64>,
    fallback: impl FnOnce(Vec<RValue>) -> ops::Res,
) -> Handle {
    if args.len() == 2 {
        let fast = with(|runtime| {
            if let (Some(RValue::Long(a)), Some(RValue::Long(b))) =
                (runtime.handles.get(args[0]), runtime.handles.get(args[1]))
                && let Some(res) = i_op(*a, *b)
            {
                return Some(runtime.handles.put(RValue::Long(res)));
            }
            None
        });
        if let Some(h) = fast {
            return h;
        }
    }
    apply(fallback, args)
}

#[inline(always)]
fn fast_unary_long(
    args: &[Handle],
    i_op: impl FnOnce(i64) -> Option<i64>,
    fallback: impl FnOnce(Vec<RValue>) -> ops::Res,
) -> Handle {
    if args.len() == 1 {
        let fast = with(|runtime| {
            if let Some(RValue::Long(n)) = runtime.handles.get(args[0])
                && let Some(res) = i_op(*n)
            {
                return Some(runtime.handles.put(RValue::Long(res)));
            }
            None
        });
        if let Some(h) = fast {
            return h;
        }
    }
    apply(fallback, args)
}

#[inline(always)]
fn fast_cmp_long(
    args: &[Handle],
    cmp: impl FnOnce(i64, i64) -> bool,
    fallback: impl FnOnce(Vec<RValue>) -> ops::Res,
) -> Handle {
    if args.len() == 2 {
        let fast = with(|runtime| {
            if let (Some(RValue::Long(a)), Some(RValue::Long(b))) =
                (runtime.handles.get(args[0]), runtime.handles.get(args[1]))
            {
                return Some(if cmp(*a, *b) { TRUE } else { FALSE });
            }
            None
        });
        if let Some(h) = fast {
            return h;
        }
    }
    apply(fallback, args)
}

#[inline(always)]
fn fast_eq(
    args: &[Handle],
    negate: bool,
    fallback: impl FnOnce(Vec<RValue>) -> ops::Res,
) -> Handle {
    if args.len() == 2 {
        let fast = with(|runtime| {
            if let (Some(a), Some(b)) = (runtime.handles.get(args[0]), runtime.handles.get(args[1]))
            {
                let eq = value::equiv(a, b);
                return Some(if eq ^ negate { TRUE } else { FALSE });
            }
            None
        });
        if let Some(h) = fast {
            return h;
        }
    }
    apply(fallback, args)
}

macro_rules! export_operator {
    (add, $name:literal) => {
        #[doc = concat!("`", $name, "`.")]
        #[cfg_attr(target_arch = "wasm32", unsafe(export_name = "rt_op_add"))]
        pub unsafe extern "C" fn add(args: *const Handle, len: u32) -> Handle {
            // SAFETY: the caller's promise, as the module states it.
            fast_bin_long(unsafe { slice(args, len) }, i64::checked_add, ops::add)
        }
    };
    (sub, $name:literal) => {
        #[doc = concat!("`", $name, "`.")]
        #[cfg_attr(target_arch = "wasm32", unsafe(export_name = "rt_op_sub"))]
        pub unsafe extern "C" fn sub(args: *const Handle, len: u32) -> Handle {
            // SAFETY: the caller's promise, as the module states it.
            fast_bin_long(unsafe { slice(args, len) }, i64::checked_sub, ops::sub)
        }
    };
    (mul, $name:literal) => {
        #[doc = concat!("`", $name, "`.")]
        #[cfg_attr(target_arch = "wasm32", unsafe(export_name = "rt_op_mul"))]
        pub unsafe extern "C" fn mul(args: *const Handle, len: u32) -> Handle {
            // SAFETY: the caller's promise, as the module states it.
            fast_bin_long(unsafe { slice(args, len) }, i64::checked_mul, ops::mul)
        }
    };
    (inc, $name:literal) => {
        #[doc = concat!("`", $name, "`.")]
        #[cfg_attr(target_arch = "wasm32", unsafe(export_name = "rt_op_inc"))]
        pub unsafe extern "C" fn inc(args: *const Handle, len: u32) -> Handle {
            // SAFETY: the caller's promise, as the module states it.
            fast_unary_long(unsafe { slice(args, len) }, |n| n.checked_add(1), ops::inc)
        }
    };
    (dec, $name:literal) => {
        #[doc = concat!("`", $name, "`.")]
        #[cfg_attr(target_arch = "wasm32", unsafe(export_name = "rt_op_dec"))]
        pub unsafe extern "C" fn dec(args: *const Handle, len: u32) -> Handle {
            // SAFETY: the caller's promise, as the module states it.
            fast_unary_long(unsafe { slice(args, len) }, |n| n.checked_sub(1), ops::dec)
        }
    };
    (lt, $name:literal) => {
        #[doc = concat!("`", $name, "`.")]
        #[cfg_attr(target_arch = "wasm32", unsafe(export_name = "rt_op_lt"))]
        pub unsafe extern "C" fn lt(args: *const Handle, len: u32) -> Handle {
            // SAFETY: the caller's promise, as the module states it.
            fast_cmp_long(unsafe { slice(args, len) }, |a, b| a < b, ops::lt)
        }
    };
    (lte, $name:literal) => {
        #[doc = concat!("`", $name, "`.")]
        #[cfg_attr(target_arch = "wasm32", unsafe(export_name = "rt_op_lte"))]
        pub unsafe extern "C" fn lte(args: *const Handle, len: u32) -> Handle {
            // SAFETY: the caller's promise, as the module states it.
            fast_cmp_long(unsafe { slice(args, len) }, |a, b| a <= b, ops::lte)
        }
    };
    (gt, $name:literal) => {
        #[doc = concat!("`", $name, "`.")]
        #[cfg_attr(target_arch = "wasm32", unsafe(export_name = "rt_op_gt"))]
        pub unsafe extern "C" fn gt(args: *const Handle, len: u32) -> Handle {
            // SAFETY: the caller's promise, as the module states it.
            fast_cmp_long(unsafe { slice(args, len) }, |a, b| a > b, ops::gt)
        }
    };
    (gte, $name:literal) => {
        #[doc = concat!("`", $name, "`.")]
        #[cfg_attr(target_arch = "wasm32", unsafe(export_name = "rt_op_gte"))]
        pub unsafe extern "C" fn gte(args: *const Handle, len: u32) -> Handle {
            // SAFETY: the caller's promise, as the module states it.
            fast_cmp_long(unsafe { slice(args, len) }, |a, b| a >= b, ops::gte)
        }
    };
    (eq, $name:literal) => {
        #[doc = concat!("`", $name, "`.")]
        #[cfg_attr(target_arch = "wasm32", unsafe(export_name = "rt_op_eq"))]
        pub unsafe extern "C" fn eq(args: *const Handle, len: u32) -> Handle {
            // SAFETY: the caller's promise, as the module states it.
            fast_eq(unsafe { slice(args, len) }, false, ops::eq)
        }
    };
    (ne, $name:literal) => {
        #[doc = concat!("`", $name, "`.")]
        #[cfg_attr(target_arch = "wasm32", unsafe(export_name = "rt_op_ne"))]
        pub unsafe extern "C" fn ne(args: *const Handle, len: u32) -> Handle {
            // SAFETY: the caller's promise, as the module states it.
            fast_eq(unsafe { slice(args, len) }, true, ops::ne)
        }
    };
    (count, $name:literal) => {
        #[doc = concat!("`", $name, "`.")]
        #[cfg_attr(target_arch = "wasm32", unsafe(export_name = "rt_op_count"))]
        pub unsafe extern "C" fn count(args: *const Handle, len: u32) -> Handle {
            // SAFETY: the caller's promise, as the module states it.
            let handles = unsafe { slice(args, len) };
            if handles.len() == 1 {
                let fast = with(|runtime| {
                    let n = match runtime.handles.get(handles[0])? {
                        RValue::Nil => 0,
                        RValue::Str(s) => {
                            if s.is_ascii() {
                                s.len() as i64
                            } else {
                                s.encode_utf16().count() as i64
                            }
                        }
                        RValue::Vector(v) => v.len() as i64,
                        RValue::Set(s) => s.len() as i64,
                        RValue::Map(m) => m.len() as i64,
                        _ => return None,
                    };
                    Some(runtime.handles.put(RValue::Long(n)))
                });
                if let Some(h) = fast {
                    return h;
                }
            }
            apply(ops::count, handles)
        }
    };
    (nth, $name:literal) => {
        #[doc = concat!("`", $name, "`.")]
        #[cfg_attr(target_arch = "wasm32", unsafe(export_name = "rt_op_nth"))]
        pub unsafe extern "C" fn nth(args: *const Handle, len: u32) -> Handle {
            // SAFETY: the caller's promise, as the module states it.
            let handles = unsafe { slice(args, len) };
            if handles.len() == 2 || handles.len() == 3 {
                let fast = with(|runtime| {
                    if handles.len() == 3 && runtime.handles.get(handles[2]).is_none() {
                        return None;
                    }
                    match (runtime.handles.get(handles[0]), runtime.handles.get(handles[1])) {
                        (Some(RValue::Vector(v)), Some(RValue::Long(i))) => {
                            if *i >= 0
                                && let Some(item) = v.get(*i as usize).cloned()
                            {
                                return Some(runtime.handles.put(item));
                            }
                            if handles.len() == 3 {
                                let default = runtime.handles.get(handles[2])?.clone();
                                return Some(runtime.handles.put(default));
                            }
                            None
                        }
                        (Some(RValue::Nil), Some(_)) => {
                            if handles.len() == 3 {
                                let default = runtime.handles.get(handles[2])?.clone();
                                Some(runtime.handles.put(default))
                            } else {
                                Some(NIL)
                            }
                        }
                        _ => None,
                    }
                });
                if let Some(h) = fast {
                    return h;
                }
            }
            apply(ops::nth, handles)
        }
    };
    (conj, $name:literal) => {
        #[doc = concat!("`", $name, "`.")]
        #[cfg_attr(target_arch = "wasm32", unsafe(export_name = "rt_op_conj"))]
        pub unsafe extern "C" fn conj(args: *const Handle, len: u32) -> Handle {
            // SAFETY: the caller's promise, as the module states it.
            let handles = unsafe { slice(args, len) };
            if handles.len() == 2 {
                let fast = with(|runtime| {
                    let x = runtime.handles.get(handles[1])?;
                    match runtime.handles.get(handles[0])? {
                        RValue::Vector(v) => {
                            let mut v = v.clone();
                            v.push(x.clone());
                            Some(runtime.handles.put(RValue::Vector(v)))
                        }
                        RValue::Nil => {
                            let x = x.clone();
                            Some(runtime.handles.put(RValue::Vector(vec![x].into())))
                        }
                        RValue::Set(s) => {
                            let mut s = s.clone();
                            s.conj(x.clone());
                            Some(runtime.handles.put(RValue::Set(s)))
                        }
                        _ => None,
                    }
                });
                if let Some(h) = fast {
                    return h;
                }
            }
            apply(ops::conj, handles)
        }
    };
    (get, $name:literal) => {
        #[doc = concat!("`", $name, "`.")]
        #[cfg_attr(target_arch = "wasm32", unsafe(export_name = "rt_op_get"))]
        pub unsafe extern "C" fn get(args: *const Handle, len: u32) -> Handle {
            // SAFETY: the caller's promise, as the module states it.
            let handles = unsafe { slice(args, len) };
            if handles.len() == 2 || handles.len() == 3 {
                let fast = with(|runtime| {
                    if handles.len() == 3 && runtime.handles.get(handles[2]).is_none() {
                        return None;
                    }
                    let coll = runtime.handles.get(handles[0])?;
                    let key = runtime.handles.get(handles[1])?;
                    match ops::lookup(coll, key) {
                        Ok(Some(v)) => Some(runtime.handles.put(v)),
                        Ok(None) => {
                            if handles.len() == 3 {
                                let default = runtime.handles.get(handles[2])?.clone();
                                Some(runtime.handles.put(default))
                            } else {
                                Some(NIL)
                            }
                        }
                        Err(_) => None,
                    }
                });
                if let Some(h) = fast {
                    return h;
                }
            }
            apply(ops::get, handles)
        }
    };
    (assoc, $name:literal) => {
        #[doc = concat!("`", $name, "`.")]
        #[cfg_attr(target_arch = "wasm32", unsafe(export_name = "rt_op_assoc"))]
        pub unsafe extern "C" fn assoc(args: *const Handle, len: u32) -> Handle {
            // SAFETY: the caller's promise, as the module states it.
            let handles = unsafe { slice(args, len) };
            if handles.len() == 3 {
                let fast = with(|runtime| {
                    let k = runtime.handles.get(handles[1])?;
                    let v = runtime.handles.get(handles[2])?;
                    match runtime.handles.get(handles[0])? {
                        RValue::Map(m) => {
                            let mut m = m.clone();
                            m.assoc(k.clone(), v.clone());
                            Some(runtime.handles.put(RValue::Map(m)))
                        }
                        RValue::Nil => {
                            let mut m = RMap::new();
                            m.assoc(k.clone(), v.clone());
                            Some(runtime.handles.put(RValue::Map(m)))
                        }
                        _ => None,
                    }
                });
                if let Some(h) = fast {
                    return h;
                }
            }
            apply(ops::assoc, handles)
        }
    };
    (first, $name:literal) => {
        #[doc = concat!("`", $name, "`.")]
        #[cfg_attr(target_arch = "wasm32", unsafe(export_name = "rt_op_first"))]
        pub unsafe extern "C" fn first(args: *const Handle, len: u32) -> Handle {
            // SAFETY: the caller's promise, as the module states it.
            let handles = unsafe { slice(args, len) };
            if handles.len() == 1 {
                let fast = with(|runtime| match runtime.handles.get(handles[0])? {
                    RValue::Vector(v) => {
                        Some(runtime.handles.put(v.get(0).cloned().unwrap_or(RValue::Nil)))
                    }
                    RValue::Nil => Some(NIL),
                    _ => None,
                });
                if let Some(h) = fast {
                    return h;
                }
            }
            apply(ops::first, handles)
        }
    };
    (second, $name:literal) => {
        #[doc = concat!("`", $name, "`.")]
        #[cfg_attr(target_arch = "wasm32", unsafe(export_name = "rt_op_second"))]
        pub unsafe extern "C" fn second(args: *const Handle, len: u32) -> Handle {
            // SAFETY: the caller's promise, as the module states it.
            let handles = unsafe { slice(args, len) };
            if handles.len() == 1 {
                let fast = with(|runtime| match runtime.handles.get(handles[0])? {
                    RValue::Vector(v) => {
                        Some(runtime.handles.put(v.get(1).cloned().unwrap_or(RValue::Nil)))
                    }
                    RValue::Nil => Some(NIL),
                    _ => None,
                });
                if let Some(h) = fast {
                    return h;
                }
            }
            apply(ops::second, handles)
        }
    };
    (deref, $name:literal) => {
        #[doc = concat!("`", $name, "`.")]
        #[cfg_attr(target_arch = "wasm32", unsafe(export_name = "rt_op_deref"))]
        pub unsafe extern "C" fn deref(args: *const Handle, len: u32) -> Handle {
            // SAFETY: the caller's promise, as the module states it.
            let handles = unsafe { slice(args, len) };
            if handles.len() != 1 {
                return give(Err(OpError::Invalid {
                    op: $name,
                    message: format!("expected 1 argument, got {}", handles.len()),
                }
                .to_string()));
            }
            let h = handles[0];
            with(|runtime| match runtime.handles.get(h).cloned() {
                Some(RValue::DeferredError(deferred)) => {
                    runtime.raised = Some(Raised::Error(deferred.raise()));
                    NO_HANDLE
                }
                Some(v) => runtime.handles.put(v),
                None => {
                    runtime.error = Some(format!("handle {h} is not live"));
                    NO_HANDLE
                }
            })
        }
    };
    (raise_unread, $name:literal) => {
        #[doc = concat!("`", $name, "`: a future's failure that no `@` raised is raised here.")]
        #[cfg_attr(target_arch = "wasm32", unsafe(export_name = "rt_op_raise_unread"))]
        pub unsafe extern "C" fn raise_unread(args: *const Handle, len: u32) -> Handle {
            // SAFETY: the caller's promise, as the module states it.
            let handles = unsafe { slice(args, len) };
            if handles.len() != 1 {
                return give(Err(OpError::Invalid {
                    op: $name,
                    message: format!("expected 1 argument, got {}", handles.len()),
                }
                .to_string()));
            }
            let h = handles[0];
            with(|runtime| match runtime.handles.get(h) {
                Some(RValue::DeferredError(deferred)) if !deferred.was_raised() => {
                    runtime.raised = Some(Raised::Error(deferred.raise()));
                    NO_HANDLE
                }
                Some(_) => NIL,
                None => {
                    runtime.error = Some(format!("handle {h} is not live"));
                    NO_HANDLE
                }
            })
        }
    };
    (fail, $name:literal) => {
        #[doc = concat!("`", $name, "`.")]
        #[cfg_attr(target_arch = "wasm32", unsafe(export_name = "rt_op_fail"))]
        pub unsafe extern "C" fn fail(args: *const Handle, len: u32) -> Handle {
            // SAFETY: the caller's promise, as the module states it.
            let handles = unsafe { slice(args, len) };
            if handles.is_empty() {
                with(|runtime| runtime.raised = Some(Raised::Error(RValue::Nil)));
                return NO_HANDLE;
            }
            if handles.len() == 1 {
                return with(|runtime| match runtime.handles.get(handles[0]).cloned() {
                    Some(error) => {
                        runtime.raised = Some(Raised::Error(error));
                        NO_HANDLE
                    }
                    None => {
                        runtime.error = Some(format!("handle {} is not live", handles[0]));
                        NO_HANDLE
                    }
                });
            }
            match values(handles) {
                Ok(mut vals) => {
                    let error = vals.swap_remove(0);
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
    "rt_scope_leave_replace",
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
    "rt_get_key",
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
    "rt_defer_error",
    "rt_failure_status",
    "rt_failure_text",
    "rt_suspension_hold",
    "rt_suspension_release",
    "rt_suspending",
    "rt_capture",
    "rt_capture_items",
    "rt_capture_end",
    "rt_capture_form_end",
    "rt_capture_vector",
    "rt_frame_stopping",
    "rt_frame_keep",
    "rt_frame_resume",
    "rt_frame_done",
    "rt_frames_clear",
    "rt_body_resume",
    "rt_body_value",
    "rt_body_waits",
    "rt_build",
    "rt_snapshot_taken",
    "rt_restore_begin",
    "rt_restore_target",
    "rt_restore_next",
    "rt_restore_items",
    "rt_restore_pass",
    "rt_restore_end",
    "rt_scope_alloc",
    "rt_scope_depth",
    "rt_scope_unwind",
    "rt_group_enter",
    "rt_group_skipped",
    "rt_group_exit",
    "rt_fail_report",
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

        fn fail(&mut self, fail: Place<'_>, error: &[u8]) {
            let error = String::from_utf8_lossy(error);
            self.calls
                .borrow_mut()
                .push(format!("fail {} {:?} {error}", fail.id, fail.path));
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
            // Whole doubles and bigints are accepted via `value::whole_i64`; `<= 0` is refused.
            let dbl_now = give(Ok(RValue::Double(1_000.0)));
            let dbl_len = give(Ok(RValue::Double(250.0)));
            assert_eq!(rt_deadline_enter(dbl_now, dbl_len), 1);
            assert_eq!(rt_effect_expiry(), 1_250);
            rt_deadline_leave();
            assert_eq!(rt_deadline_enter(rt_long(1_000), rt_long(0)), 0);
            assert_eq!(rt_deadline_enter(rt_long(1_000), rt_long(-5)), 0);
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
    fn a_plug_is_told_of_a_fail_in_its_turn_and_the_error_goes_on() {
        // With no plug a fail is reported to nobody.
        unsafe {
            assert_eq!(call(op::fail, &[str_handle("first")]), NO_HANDLE);
            rt_fail_report(0, std::ptr::null(), 0);
        }
        assert_eq!(json(unsafe { rt_catch() }), r#""first""#);

        let calls = Rc::new(RefCell::new(Vec::new()));
        plug::install(Box::new(Recording {
            calls: calls.clone(),
            ..Recording::default()
        }));
        let path = [2_u32, 0];
        unsafe {
            let error = call(rt_set, &[rt_long(7)]);
            assert_eq!(call(op::fail, &[error]), NO_HANDLE);
            rt_fail_report(3, path.as_ptr(), 2);
            // The error is unchanged, and unwinding.
            let caught = rt_catch();
            assert_eq!(call(op::set_pred, &[caught]), TRUE);

            // Ahead of its turn, the plug is not told.
            rt_ahead_begin(0);
            assert_eq!(call(op::fail, &[str_handle("ahead")]), NO_HANDLE);
            rt_fail_report(4, std::ptr::null(), 0);
            rt_ahead_stopped();
            rt_ahead_end();

            // An operator's refusal is no `fail`'s error: there is nothing to tell.
            rt_fail_report(5, std::ptr::null(), 0);
        }
        assert_eq!(*calls.borrow(), [r#"fail 3 [2, 0] {"~s":[7]}"#.to_string()]);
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

            // A body that failed with a rich Lisp value: the error is kept in exact encoding.
            let err_set = call(rt_set, &[rt_long(7), rt_long(8)]);
            assert_eq!(rt_group_enter(4, std::ptr::null(), 0), 0);
            assert_eq!(call(op::fail, &[err_set]), NO_HANDLE);
            rt_group_exit(4, std::ptr::null(), 0, NO_HANDLE);
            let first_err = rt_catch();
            assert_eq!(call(op::set_pred, &[first_err]), TRUE);
            assert_eq!(rt_group_enter(4, std::ptr::null(), 0), 1);
            assert_eq!(rt_group_skipped(), NO_HANDLE);
            let replayed_err = rt_catch();
            assert_eq!(call(op::set_pred, &[replayed_err]), TRUE);
            assert_eq!(call(op::eq, &[replayed_err, err_set]), TRUE);

            // A value that holds a future's failure not yet read cannot be stored: nothing is
            // recorded, and the body runs again rather than replay a value in its place.
            let deferred = with(|runtime| {
                runtime.handles.put(RValue::Vector(
                    vec![RValue::deferred(RValue::Str("boom".into()))].into(),
                ))
            });
            assert_eq!(rt_group_enter(5, std::ptr::null(), 0), 0);
            rt_group_exit(5, std::ptr::null(), 0, deferred);
            assert_eq!(rt_group_enter(5, std::ptr::null(), 0), 0);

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
    fn fast_path_operators_preserve_error_and_handle_semantics() {
        let max = unsafe { rt_long(i64::MAX) };
        let one = unsafe { rt_long(1) };
        let vec = call(rt_vector, &[one]);
        assert_eq!(call(op::add, &[max, one]), NO_HANDLE);
        assert!(error().unwrap().contains("overflow"));
        assert_eq!(call(op::inc, &[max]), NO_HANDLE);
        assert!(error().unwrap().contains("overflow"));
        // 3-arg `nth` and `get` still refuse dead default handles.
        assert_eq!(
            call(op::nth, &[vec, unsafe { rt_long(0) }, 4242]),
            NO_HANDLE
        );
        assert!(error().unwrap().contains("4242"));
        assert_eq!(
            call(op::get, &[vec, unsafe { rt_long(0) }, 4242]),
            NO_HANDLE
        );
        assert!(error().unwrap().contains("4242"));
        // 3-arg `get` on missing key returns an independent handle owned by the innermost scope.
        let default = unsafe { rt_long(99) };
        let found = call(op::get, &[vec, unsafe { rt_long(5) }, default]);
        assert_ne!(found, default);
        unsafe { rt_release(default) };
        assert_eq!(json(found), "99");
    }

    #[test]
    fn get_key_reads_maps_and_sets_and_never_refuses() {
        let entries = [str_handle("a"), NIL, str_handle("b"), unsafe { rt_long(7) }];
        let map = unsafe { rt_map(entries.as_ptr(), 2) };
        let set = call(rt_set, &[str_handle("x"), unsafe { rt_long(1) }]);
        let vec = call(rt_vector, &[str_handle("x")]);
        unsafe {
            assert_eq!(rt_get_key(map, "a".as_ptr(), 1, NO_HANDLE), NIL);
            assert_eq!(json(rt_get_key(map, "b".as_ptr(), 1, NO_HANDLE)), "7");
            assert_eq!(rt_get_key(map, "z".as_ptr(), 1, NO_HANDLE), NO_HANDLE);
            assert_eq!(rt_get_key(map, "z".as_ptr(), 1, TRUE), TRUE);

            assert_eq!(read(rt_get_key(set, "x".as_ptr(), 1, NO_HANDLE)), "x");
            assert_eq!(rt_get_key(set, "y".as_ptr(), 1, NIL), NIL);

            // Non-map/non-set values return `missing` without refusing.
            assert_eq!(rt_get_key(vec, "x".as_ptr(), 1, NIL), NIL);
            assert_eq!(rt_get_key(str_handle("abc"), "a".as_ptr(), 1, NIL), NIL);
            assert_eq!(rt_get_key(NIL, "a".as_ptr(), 1, TRUE), TRUE);
        }
        assert_eq!(error(), None);
    }

    #[test]
    fn scope_leave_replace_frees_inner_buffers_and_replaces_carried_handle() {
        unsafe {
            let mut acc = rt_long(1);
            rt_scope_enter();
            assert!(!rt_scope_alloc(32).is_null());
            assert_eq!(with(|runtime| runtime.buffers.len()), 1);
            let next = rt_long(2);
            let replaced = rt_scope_leave_replace(acc, next);
            assert_eq!(replaced, next);
            assert_eq!(with(|runtime| runtime.buffers.len()), 0);
            assert_eq!(rt_truthy(acc), 0);
            assert!(error().is_some());
            assert_eq!(json(replaced), "2");
            acc = replaced;

            // Replacing with self duplicates safely.
            rt_scope_enter();
            let same = rt_scope_leave_replace(acc, acc);
            assert_eq!(json(same), "2");
        }
    }

    /// What the last capture took, as JSON. Read from the runtime: off wasm, the address
    /// `rt_snapshot_taken` gives does not fit in 32 bits.
    fn taken() -> serde_json::Value {
        let bytes = with(|runtime| runtime.snapshot.as_ref().map(|(bytes, _)| bytes.clone()));
        serde_json::from_slice(&bytes.expect("nothing was taken")).unwrap()
    }

    #[test]
    fn a_capture_takes_the_values_with_the_site_the_path_and_the_build() {
        let build = "b-1";
        // SAFETY: a live string.
        unsafe { rt_build(build.as_ptr(), build.len() as u32) };
        // SAFETY: a live handle.
        unsafe { rt_capture(str_handle("held")) };
        let path = [3u32];
        // SAFETY: a live array.
        unsafe { rt_capture_end(7, path.as_ptr(), 1, 0) };
        let taken = taken();
        assert_eq!(taken["site"], serde_json::json!(7));
        assert_eq!(taken["path"], serde_json::json!([3]));
        assert_eq!(taken["build"], serde_json::json!("b-1"));
        assert_eq!(taken["values"]["values"], serde_json::json!(["held"]));
        assert!(taken.get("refused").is_none(), "{taken}");
    }

    #[test]
    fn a_capture_is_refused_where_the_deadlines_are_not_the_program_s() {
        with(|runtime| runtime.deadlines.push(1500));
        // SAFETY: an empty path.
        unsafe { rt_capture_end(0, std::ptr::null(), 0, 0) };
        let taken = taken();
        assert_eq!(
            taken["refused"],
            serde_json::json!("the runtime holds 1 deadlines where the program has 0")
        );
        assert!(taken.get("values").is_none());
        // With the one the program has, it is taken.
        // SAFETY: an empty path.
        unsafe { rt_capture_end(0, std::ptr::null(), 0, 1) };
        assert_eq!(
            super::tests::taken()["deadlines"],
            serde_json::json!([1500])
        );
    }

    #[test]
    fn a_capture_is_refused_where_a_parallel_form_s_state_is_held() {
        with(|runtime| runtime.held.push((0, b"\"later\"".to_vec())));
        // SAFETY: an empty path.
        unsafe { rt_capture_end(0, std::ptr::null(), 0, 0) };
        assert_eq!(
            taken()["refused"],
            serde_json::json!("the runtime holds 1 wakes of other bodies")
        );
    }

    #[test]
    fn a_handle_that_is_not_live_refuses_the_capture() {
        // SAFETY: any handle; one that is not live is refused.
        unsafe { rt_capture(999_999) };
        // SAFETY: an empty path.
        unsafe { rt_capture_end(0, std::ptr::null(), 0, 0) };
        assert_eq!(
            taken()["refused"],
            serde_json::json!("handle 999999 is not live")
        );
    }

    /// A plug that keeps the last capture offered, and gives it back to restore from.
    struct Keeping(std::rc::Rc<std::cell::RefCell<Option<Vec<u8>>>>);

    impl crate::hook::Hook for Keeping {
        fn before_effect(
            &mut self,
            _: crate::hook::Place<'_>,
            _: Option<i64>,
            _: &[u8],
        ) -> crate::hook::Before {
            crate::hook::Before::Run
        }
        fn after_effect(
            &mut self,
            _: crate::hook::Place<'_>,
            settled: crate::hook::Settled<'_>,
        ) -> crate::hook::After {
            match settled {
                crate::hook::Settled::Outcome(o) => crate::hook::After::Continue(o.clone()),
                crate::hook::Settled::NotYet { .. } => crate::hook::After::Suspend,
            }
        }
        fn group_enter(&mut self, _: crate::hook::Place<'_>) -> crate::hook::GroupEnter {
            crate::hook::GroupEnter::Run
        }
        fn group_exit(&mut self, _: crate::hook::Place<'_>, _: &crate::hook::GroupOutcome) {}
        fn captured(&mut self, capture: &[u8]) {
            *self.0.borrow_mut() = Some(capture.to_vec());
        }
        fn restore(&mut self) -> Option<Vec<u8>> {
            self.0.borrow().clone()
        }
    }

    /// Tables of one site, inside one loop: its path one pass of group 0, or a parallel
    /// body's entry.
    fn one_site(entry: crate::tables::Entry) -> std::rc::Rc<std::cell::RefCell<Option<Vec<u8>>>> {
        crate::tables::set(crate::tables::Tables {
            sites: vec![crate::tables::Site {
                effect: "x/y".to_string(),
                group: Some(0),
                ordinal: 0,
                path: vec![entry],
                required: Vec::new(),
            }],
            ..Default::default()
        });
        let kept = std::rc::Rc::new(std::cell::RefCell::new(None));
        crate::plug::install(Box::new(Keeping(kept.clone())));
        let build = "b-1";
        // SAFETY: a live string.
        unsafe { rt_build(build.as_ptr(), build.len() as u32) };
        kept
    }

    /// Take a capture at site 0 on pass 3, holding "held", the results `[1, 2]` and one
    /// deadline.
    fn take() {
        with(|runtime| runtime.deadlines.push(1500));
        // SAFETY: a live handle.
        unsafe { rt_capture(str_handle("held")) };
        let results = [str_handle("one"), str_handle("two")];
        // SAFETY: a live array.
        unsafe { rt_capture_items(results.as_ptr(), 2) };
        let path = [3u32];
        // SAFETY: a live array.
        unsafe { rt_capture_end(0, path.as_ptr(), 1, 1) };
        with(|runtime| runtime.deadlines.clear());
    }

    #[test]
    fn a_capture_is_offered_and_restored_as_it_was_taken() {
        let kept = one_site(crate::tables::Entry::Pass(0));
        take();
        assert!(kept.borrow().is_some(), "the capture was not offered");
        assert_eq!(unsafe { rt_restore_begin() }, 1);
        assert_eq!(unsafe { rt_restore_target() }, 0);
        assert_eq!(unsafe { rt_restore_pass(0) }, 3);
        assert_eq!(read(unsafe { rt_restore_next() }), "held");
        let mut room = [0 as Handle; 4];
        // SAFETY: room for four handles.
        assert_eq!(unsafe { rt_restore_items(room.as_mut_ptr(), 4) }, 2);
        assert_eq!(read(room[0]), "one");
        assert_eq!(read(room[1]), "two");
        // The program enters the deadline around the site again on its way down.
        with(|runtime| runtime.deadlines.push(1500));
        assert_eq!(unsafe { rt_restore_end(0) }, 1);
        assert_eq!(unsafe { rt_restore_target() }, -1);
    }

    #[test]
    fn a_capture_of_another_build_is_not_restored() {
        let kept = one_site(crate::tables::Entry::Pass(0));
        take();
        let other = "b-2";
        // SAFETY: a live string.
        unsafe { rt_build(other.as_ptr(), other.len() as u32) };
        assert_eq!(unsafe { rt_restore_begin() }, 0);
        assert_eq!(unsafe { rt_restore_target() }, -1);
        // Nor one that is no capture.
        *kept.borrow_mut() = Some(b"{\"site\": 0}".to_vec());
        assert_eq!(unsafe { rt_restore_begin() }, 0);
    }

    #[test]
    fn a_capture_inside_a_parallel_body_is_not_restored() {
        one_site(crate::tables::Entry::Branch);
        take();
        assert_eq!(unsafe { rt_restore_begin() }, 0);
    }

    #[test]
    fn a_capture_where_a_parallel_form_suspends_is_restored_to_the_form() {
        // The form's first site is in its first body, on pass 3 of a loop around it.
        crate::tables::set(crate::tables::Tables {
            sites: vec![crate::tables::Site {
                effect: "x/y".to_string(),
                group: Some(0),
                ordinal: 0,
                path: vec![crate::tables::Entry::Pass(0), crate::tables::Entry::Branch],
                required: Vec::new(),
            }],
            ..Default::default()
        });
        let kept = std::rc::Rc::new(std::cell::RefCell::new(None));
        crate::plug::install(Box::new(Keeping(kept.clone())));
        let build = "b-1";
        // SAFETY: a live string.
        unsafe { rt_build(build.as_ptr(), build.len() as u32) };
        // What the form holds while it runs is not taken.
        with(|runtime| runtime.held.push((0, b"\"later\"".to_vec())));
        // Of three bodies, the first ended; the second waits where it kept what it held, and
        // the third where it kept nothing.
        let waits = |entry: u32, held: Option<&str>| {
            let frame = held.map(|held| Restore {
                site: 0,
                path: vec![3, entry],
                values: [RValue::Str(held.into())].into(),
                deadlines: Vec::new(),
                bodies: None,
            });
            with(|runtime| runtime.kept.insert(vec![3, entry], frame));
        };
        waits(1, Some("inside"));
        waits(2, None);
        // SAFETY: live handles.
        unsafe {
            rt_capture(str_handle("around"));
            rt_capture(str_handle("first"));
            rt_capture(NIL);
            rt_capture(NIL);
            rt_capture_vector(3);
        }
        let path = [3u32];
        // SAFETY: a live array.
        unsafe { rt_capture_form_end(0, path.as_ptr(), 1, 0) };
        with(|runtime| runtime.held.clear());
        let taken: serde_json::Value =
            serde_json::from_slice(kept.borrow().as_deref().expect("offered")).unwrap();
        assert_eq!(taken["form"], true, "{taken}");
        assert_eq!(
            taken["waiting"],
            serde_json::json!([
                {"body": 1, "site": 0, "path": [3, 1], "deadlines": []},
                {"body": 2, "again": true},
            ]),
        );
        assert_eq!(unsafe { rt_restore_begin() }, 1);
        assert_eq!(unsafe { rt_restore_target() }, 0);
        assert_eq!(unsafe { rt_restore_pass(0) }, 3);
        assert_eq!(read(unsafe { rt_restore_next() }), "around");
        assert_eq!(unsafe { rt_restore_end(0) }, 1);
        let body = |entry: u32| [3u32, entry];
        // Run ahead: the first is passed over, the second goes down to where it waits, and
        // the third runs from its start.
        // SAFETY: live arrays, here and below.
        assert_eq!(unsafe { rt_frame_resume(body(0).as_ptr(), 2) }, -2);
        assert_eq!(unsafe { rt_frame_resume(body(1).as_ptr(), 2) }, 0);
        assert_eq!(read(unsafe { rt_restore_next() }), "inside");
        assert_eq!(unsafe { rt_restore_end(0) }, 1);
        assert_eq!(unsafe { rt_frame_resume(body(2).as_ptr(), 2) }, -1);
        // In their turn, the same: the first gives its value.
        assert_eq!(unsafe { rt_body_resume(body(0).as_ptr(), 2) }, -3);
        assert_eq!(read(unsafe { rt_body_value(body(0).as_ptr(), 2) }), "first");
        assert_eq!(unsafe { rt_body_resume(body(1).as_ptr(), 2) }, 0);
        assert_eq!(read(unsafe { rt_restore_next() }), "inside");
        assert_eq!(unsafe { rt_restore_end(0) }, 1);
        assert_eq!(unsafe { rt_body_resume(body(2).as_ptr(), 2) }, -1);
        unsafe { rt_frames_clear() };
    }

    #[test]
    fn a_body_that_waits_outside_the_form_is_not_restored() {
        let kept = one_site(crate::tables::Entry::Branch);
        let path: [u32; 0] = [];
        // The body's path does not run through its entry.
        with(|runtime| {
            let frame = Restore {
                site: 0,
                path: vec![5],
                values: Default::default(),
                deadlines: Vec::new(),
                bodies: None,
            };
            runtime.kept.insert(vec![1], Some(frame))
        });
        // SAFETY: live handles and array.
        unsafe {
            rt_capture(NIL);
            rt_capture(NIL);
            rt_capture_vector(2);
            rt_capture_form_end(0, path.as_ptr(), 0, 0);
        }
        assert!(kept.borrow().is_some());
        assert_eq!(unsafe { rt_restore_begin() }, 0);
    }

    #[test]
    fn a_form_capture_whose_path_is_not_around_its_site_is_not_restored() {
        let kept = one_site(crate::tables::Entry::Pass(0));
        // The site's path has one entry: a form around it has fewer.
        let path = [3u32];
        // SAFETY: a live array.
        unsafe { rt_capture_form_end(0, path.as_ptr(), 1, 0) };
        assert!(kept.borrow().is_some());
        assert_eq!(unsafe { rt_restore_begin() }, 0);
    }

    #[test]
    fn a_form_capture_under_other_deadlines_is_refused() {
        let kept = one_site(crate::tables::Entry::Branch);
        with(|runtime| runtime.deadlines.push(1500));
        // SAFETY: a live array.
        unsafe { rt_capture_form_end(0, [].as_ptr(), 0, 0) };
        with(|runtime| runtime.deadlines.clear());
        assert!(kept.borrow().is_none());
    }

    #[test]
    fn a_refused_capture_is_not_offered() {
        let kept = one_site(crate::tables::Entry::Pass(0));
        with(|runtime| runtime.held.push((0, b"\"later\"".to_vec())));
        let path = [0u32];
        // SAFETY: a live array.
        unsafe { rt_capture_end(0, path.as_ptr(), 1, 0) };
        assert!(kept.borrow().is_none());
        assert_eq!(unsafe { rt_restore_begin() }, 0);
    }

    #[test]
    fn a_program_that_takes_other_than_the_capture_holds_aborts() {
        one_site(crate::tables::Entry::Pass(0));
        take();
        assert_eq!(unsafe { rt_restore_begin() }, 1);
        // The program takes one value of three and reaches the site.
        let _ = unsafe { rt_restore_next() };
        assert_eq!(unsafe { rt_restore_end(0) }, 0);
        assert!(matches!(
            with(|runtime| runtime.raised.take()),
            Some(Raised::Aborted(_))
        ));
        // So does one that took all it holds under other deadlines,
        take();
        assert_eq!(unsafe { rt_restore_begin() }, 1);
        let _ = unsafe { rt_restore_next() };
        let mut room = [0 as Handle; 2];
        // SAFETY: room for two handles.
        let _ = unsafe { rt_restore_items(room.as_mut_ptr(), 2) };
        assert_eq!(unsafe { rt_restore_end(0) }, 0);
        // and one that takes more than it holds.
        with(|runtime| runtime.raised = None);
        assert_eq!(unsafe { rt_restore_begin() }, 1);
        for _ in 0..2 {
            let _ = unsafe { rt_restore_next() };
        }
        assert_eq!(unsafe { rt_restore_next() }, NO_HANDLE);
        assert!(matches!(
            with(|runtime| runtime.raised.take()),
            Some(Raised::Aborted(_))
        ));
    }

    #[test]
    fn every_operator_has_an_export_named_after_its_function() {
        assert_eq!(OPERATOR_EXPORTS.len(), Op::ALL.len());
        for (op, export) in Op::ALL.iter().zip(OPERATOR_EXPORTS) {
            assert_eq!(*export, format!("rt_op_{}", op.function_name()));
        }
    }
}
