// Copyright (C) 2026 SyncMyOrders Sp. z o.o.
// SPDX-License-Identifier: AGPL-3.0-or-later
//! Handles and handle scopes: how compiled code holds values.
//!
//! Compiled code never sees a value, only a [`Handle`] to one. The runtime keeps a stack of
//! scopes and notes every handle it gives out in the innermost. Compiled code enters a scope,
//! runs, and leaves it naming the handles that survive: the rest are released, and the
//! survivors pass to the enclosing scope. A value carried from one iteration of a loop to the
//! next survives its iteration; compiled code releases the one it replaces. So a loop that
//! enters a scope for each iteration holds no more than one iteration's values.

use std::fmt;
use std::rc::Rc;

use crate::value::RValue;

/// A reference to a value held by the runtime.
pub type Handle = u32;

/// No value. Never a live handle: an operator gives it when it refuses its arguments.
pub const NO_HANDLE: Handle = 0;
/// `nil`. Always live; no scope releases it.
pub const NIL: Handle = 1;
/// `true`. Always live.
pub const TRUE: Handle = 2;
/// `false`. Always live.
pub const FALSE: Handle = 3;

const FIRST_SLOT: Handle = 4;

/// A use of scopes that compiled code must not make.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ScopeError {
    /// `leave` with no scope entered.
    NotEntered,
    /// A handle named as a survivor is not live.
    NotLive(Handle),
}

impl fmt::Display for ScopeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::NotEntered => write!(f, "a scope was left that was never entered"),
            Self::NotLive(h) => write!(f, "handle {h} survives a scope but is not live"),
        }
    }
}

impl std::error::Error for ScopeError {}

/// The values compiled code holds, by handle, and the scopes they were given out in.
#[derive(Debug)]
pub struct Handles {
    /// `slots[h - FIRST_SLOT]` is the value of handle `h`, or `None` when released.
    slots: Vec<Option<Rc<RValue>>>,
    /// Released handles, to give out again.
    free: Vec<Handle>,
    /// The handles given out in each open scope; the first is the outermost, which is never
    /// left.
    scopes: Vec<Vec<Handle>>,
    nil: Rc<RValue>,
    truth: Rc<RValue>,
    falsehood: Rc<RValue>,
}

impl Default for Handles {
    fn default() -> Self {
        Self::new()
    }
}

impl Handles {
    pub fn new() -> Self {
        Self {
            slots: Vec::new(),
            free: Vec::new(),
            scopes: vec![Vec::new()],
            nil: Rc::new(RValue::Nil),
            truth: Rc::new(RValue::Bool(true)),
            falsehood: Rc::new(RValue::Bool(false)),
        }
    }

    /// A handle to `value`, noted in the innermost scope. `nil` and the booleans have fixed
    /// handles and take no slot.
    pub fn put(&mut self, value: RValue) -> Handle {
        match value {
            RValue::Nil => NIL,
            RValue::Bool(true) => TRUE,
            RValue::Bool(false) => FALSE,
            other => self.put_shared(Rc::new(other)),
        }
    }

    /// A handle to a value that is already shared.
    pub fn put_shared(&mut self, value: Rc<RValue>) -> Handle {
        let handle = match self.free.pop() {
            Some(handle) => {
                self.slots[(handle - FIRST_SLOT) as usize] = Some(value);
                handle
            }
            None => {
                self.slots.push(Some(value));
                self.slots.len() as Handle - 1 + FIRST_SLOT
            }
        };
        self.scopes
            .last_mut()
            .expect("the outermost scope is never left")
            .push(handle);
        handle
    }

    /// The value of a live handle.
    pub fn get(&self, handle: Handle) -> Option<&Rc<RValue>> {
        match handle {
            NO_HANDLE => None,
            NIL => Some(&self.nil),
            TRUE => Some(&self.truth),
            FALSE => Some(&self.falsehood),
            _ => self
                .slots
                .get((handle - FIRST_SLOT) as usize)
                .and_then(Option::as_ref),
        }
    }

    /// Open a scope.
    pub fn enter(&mut self) {
        self.scopes.push(Vec::new());
    }

    /// Close the innermost scope. Each handle given out in it is released, unless it is one
    /// of `survivors`, which pass to the enclosing scope. A survivor from an outer scope, or a
    /// fixed handle, is left as it is.
    pub fn leave(&mut self, survivors: &[Handle]) -> Result<(), ScopeError> {
        if self.scopes.len() == 1 {
            return Err(ScopeError::NotEntered);
        }
        if let Some(dead) = survivors.iter().find(|h| self.get(**h).is_none()) {
            return Err(ScopeError::NotLive(*dead));
        }
        let closed = self.scopes.pop().expect("more than one scope is open");
        let outer = self.scopes.last_mut().expect("the outermost scope remains");
        for handle in closed {
            if survivors.contains(&handle) {
                outer.push(handle);
            } else {
                self.slots[(handle - FIRST_SLOT) as usize] = None;
                self.free.push(handle);
            }
        }
        Ok(())
    }

    /// Release one handle ahead of its scope, as a loop does with the value an iteration
    /// replaced. Releasing a fixed handle, or one that is not live, does nothing.
    pub fn release(&mut self, handle: Handle) {
        if handle < FIRST_SLOT || self.get(handle).is_none() {
            return;
        }
        // The handle is noted in exactly one scope; a loop's is near the end of its list.
        for scope in self.scopes.iter_mut().rev() {
            if let Some(at) = scope.iter().rposition(|h| *h == handle) {
                scope.swap_remove(at);
                break;
            }
        }
        self.slots[(handle - FIRST_SLOT) as usize] = None;
        self.free.push(handle);
    }

    /// Close scopes, releasing all they hold, until `depth` are open beyond the outermost:
    /// what a failure that unwinds past them leaves to do.
    pub fn unwind(&mut self, depth: usize) {
        while self.depth() > depth {
            let _ = self.leave(&[]);
        }
    }

    /// How many scopes are open beyond the outermost.
    pub fn depth(&self) -> usize {
        self.scopes.len() - 1
    }

    /// How many handles are live, not counting the fixed ones.
    pub fn live(&self) -> usize {
        self.slots.len() - self.free.len()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn long(handles: &Handles, handle: Handle) -> i64 {
        match **handles.get(handle).expect("live") {
            RValue::Long(n) => n,
            ref other => panic!("not a long: {other:?}"),
        }
    }

    #[test]
    fn nil_and_the_booleans_have_fixed_handles_and_take_no_slot() {
        let mut handles = Handles::new();
        assert_eq!(handles.put(RValue::Nil), NIL);
        assert_eq!(handles.put(RValue::Bool(true)), TRUE);
        assert_eq!(handles.put(RValue::Bool(false)), FALSE);
        assert_eq!(handles.live(), 0);
        assert!(!handles.get(FALSE).unwrap().truthy());
        assert!(handles.get(TRUE).unwrap().truthy());
        assert!(handles.get(NO_HANDLE).is_none());
    }

    #[test]
    fn leaving_a_scope_releases_what_it_gave_out() {
        let mut handles = Handles::new();
        let outer = handles.put(RValue::Long(1));
        handles.enter();
        let inner = handles.put(RValue::Long(2));
        assert_eq!(handles.live(), 2);
        handles.leave(&[]).unwrap();
        assert_eq!(handles.live(), 1);
        assert!(handles.get(inner).is_none());
        assert_eq!(long(&handles, outer), 1);
    }

    #[test]
    fn a_survivor_passes_to_the_enclosing_scope() {
        let mut handles = Handles::new();
        handles.enter();
        handles.enter();
        let kept = handles.put(RValue::Long(7));
        let dropped = handles.put(RValue::Long(8));
        handles.leave(&[kept]).unwrap();
        assert_eq!(long(&handles, kept), 7);
        assert!(handles.get(dropped).is_none());
        // It now belongs to the scope that was entered first, and goes with it.
        handles.leave(&[]).unwrap();
        assert!(handles.get(kept).is_none());
        assert_eq!(handles.live(), 0);
    }

    #[test]
    fn a_survivor_from_outside_and_a_fixed_handle_are_left_alone() {
        let mut handles = Handles::new();
        let outer = handles.put(RValue::Long(1));
        handles.enter();
        handles.leave(&[outer, NIL, TRUE, outer]).unwrap();
        assert_eq!(long(&handles, outer), 1);
        assert_eq!(handles.live(), 1);
    }

    #[test]
    fn a_released_handle_is_given_out_again() {
        let mut handles = Handles::new();
        handles.enter();
        let first = handles.put(RValue::Long(1));
        handles.leave(&[]).unwrap();
        let second = handles.put(RValue::Long(2));
        assert_eq!(first, second);
        assert_eq!(long(&handles, second), 2);
    }

    #[test]
    fn a_loop_with_a_scope_per_iteration_holds_one_iterations_values() {
        let mut handles = Handles::new();
        let mut acc = handles.put(RValue::Long(0));
        for i in 0..1_000 {
            handles.enter();
            let step = handles.put(RValue::Long(i));
            let _scratch = handles.put(RValue::Str("scratch".into()));
            let next = long(&handles, acc) + long(&handles, step);
            let carried = handles.put(RValue::Long(next));
            handles.leave(&[carried]).unwrap();
            // The value this iteration replaced is no longer needed.
            handles.release(acc);
            acc = carried;
            assert_eq!(handles.live(), 1, "at {i}");
        }
        assert_eq!(long(&handles, acc), 499_500);
        // Nothing is left noted in the outermost scope but the last value.
        assert_eq!(handles.scopes[0], [acc]);
    }

    #[test]
    fn releasing_takes_a_handle_out_of_its_scope() {
        let mut handles = Handles::new();
        let outer = handles.put(RValue::Long(1));
        handles.enter();
        let inner = handles.put(RValue::Long(2));
        handles.release(outer);
        assert!(handles.get(outer).is_none());
        // The slot is given out again, to the inner scope; leaving the inner scope releases
        // it, and leaving nothing behind in the outer one.
        let reused = handles.put(RValue::Long(3));
        assert_eq!(reused, outer);
        handles.leave(&[inner]).unwrap();
        assert!(handles.get(reused).is_none());
        assert_eq!(long(&handles, inner), 2);
        // Fixed handles and dead ones are ignored.
        handles.release(NIL);
        handles.release(reused);
        handles.release(NO_HANDLE);
        assert_eq!(handles.live(), 1);
    }

    #[test]
    fn misuse_is_refused_and_changes_nothing() {
        let mut handles = Handles::new();
        assert_eq!(handles.leave(&[]), Err(ScopeError::NotEntered));
        handles.enter();
        let live = handles.put(RValue::Long(1));
        assert_eq!(handles.leave(&[999]), Err(ScopeError::NotLive(999)));
        assert_eq!(handles.depth(), 1);
        assert_eq!(long(&handles, live), 1);
    }

    #[test]
    fn a_shared_value_is_not_copied() {
        let mut handles = Handles::new();
        let value = Rc::new(RValue::Vector(vec![RValue::Long(1)].into()));
        let a = handles.put_shared(Rc::clone(&value));
        let b = handles.put_shared(Rc::clone(&value));
        assert_ne!(a, b);
        assert!(Rc::ptr_eq(handles.get(a).unwrap(), handles.get(b).unwrap()));
    }
}
