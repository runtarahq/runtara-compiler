// Copyright (C) 2026 SyncMyOrders Sp. z o.o.
// SPDX-License-Identifier: AGPL-3.0-or-later
//! The plug of a runtime module: the one [`Hook`] the runtime calls.
//!
//! A runtime module with a plug exports `rt_plug_install`, a function of its own crate that
//! calls [`install`]. The compiler sees the export and has the program call it before
//! anything else. A module without the export has no plug: effects run as the embedder's
//! imports answer them and groups do nothing.

use std::cell::RefCell;

use crate::hook::Hook;

thread_local! {
    static HOOK: RefCell<Option<Box<dyn Hook>>> = const { RefCell::new(None) };
}

/// Make `hook` the plug of this runtime. It replaces any installed before.
pub fn install(hook: Box<dyn Hook>) {
    HOOK.with(|slot| *slot.borrow_mut() = Some(hook));
}

/// Remove the plug, giving it back.
pub fn uninstall() -> Option<Box<dyn Hook>> {
    HOOK.with(|slot| slot.borrow_mut().take())
}

/// Call `f` with the plug, if there is one. The plug is out of its slot for the call, so it
/// may use the runtime freely; installing another from inside the call is undone.
pub(crate) fn with_hook<T>(f: impl FnOnce(Option<&mut (dyn Hook + 'static)>) -> T) -> T {
    let mut hook = uninstall();
    let result = f(hook.as_deref_mut());
    if let Some(hook) = hook {
        install(hook);
    }
    result
}
