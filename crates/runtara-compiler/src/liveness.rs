// Copyright (C) 2026 SyncMyOrders Sp. z o.o.
// SPDX-License-Identifier: AGPL-3.0-or-later
//! Conservative per-step liveness over the lowered general kernel (`GExpr`).
//!
//! Computes, for every named `GExpr::Group { step: Some(_), .. }`:
//! - `result_used`: whether any downstream expression may read the step's value.
//!   This analysis is intentionally conservative (no dead-code elimination): any
//!   lexical reference to a step's bound local—even from an otherwise unused pure
//!   `let` binding—marks `result_used = true`, because pure bindings are evaluated
//!   eagerly and may fail or diverge at run time.
//! - `caught`: whether an enclosing `GExpr::Group` carries an error handler (`try`
//!   or custom form handler).

use std::collections::{HashMap, HashSet};

use runtara_lisp_forms::{GExpr, GPattern};

/// Static liveness facts recorded on each step group in `tables::Group`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct StepLiveness {
    pub(crate) result_used: bool,
    pub(crate) caught: bool,
}

impl Default for StepLiveness {
    fn default() -> Self {
        Self {
            result_used: true,
            caught: true,
        }
    }
}

/// Analyze `root`, returning liveness keyed by the pointer address of each named
/// `GExpr::Group` node in `root`.
pub(crate) fn analyze(root: &GExpr) -> HashMap<*const GExpr, StepLiveness> {
    let mut out = HashMap::new();
    walk(root, true, false, &mut out);
    out
}

fn pattern_bound_names<'a>(pattern: &'a GPattern, out: &mut Vec<&'a str>) {
    match pattern {
        GPattern::Wildcard => {}
        GPattern::Ident { name } => {
            if name != "_" {
                out.push(name);
            }
        }
        GPattern::Keys { keys, .. } => {
            for k in keys {
                if k != "_" {
                    out.push(k);
                }
            }
        }
        GPattern::Vector { items, rest } => {
            for item in items {
                pattern_bound_names(item, out);
            }
            if let Some(r) = rest {
                pattern_bound_names(r, out);
            }
        }
    }
}

fn walk_pattern_defaults(
    pattern: &GPattern,
    caught: bool,
    out: &mut HashMap<*const GExpr, StepLiveness>,
    live: &mut HashSet<String>,
) {
    match pattern {
        GPattern::Wildcard | GPattern::Ident { .. } => {}
        GPattern::Keys { defaults, .. } => {
            for default in defaults.values() {
                live.extend(walk(default, true, caught, out));
            }
        }
        GPattern::Vector { items, rest } => {
            for item in items {
                walk_pattern_defaults(item, caught, out, live);
            }
            if let Some(r) = rest {
                walk_pattern_defaults(r, caught, out, live);
            }
        }
    }
}

/// Walk `expr` assuming its own value is consumed iff `used` is `true`, and it executes
/// inside an error handler iff `caught` is `true`. Returns the set of free local variable
/// names referenced anywhere inside `expr`.
fn walk(
    expr: &GExpr,
    used: bool,
    caught: bool,
    out: &mut HashMap<*const GExpr, StepLiveness>,
) -> HashSet<String> {
    match expr {
        GExpr::Lit { .. } | GExpr::Kw { .. } | GExpr::Big { .. } | GExpr::Ref { .. } => {
            HashSet::new()
        }
        GExpr::Local { name } => HashSet::from([name.clone()]),
        GExpr::Vector { items } | GExpr::Set { items } | GExpr::Recur { args: items } => {
            let mut live = HashSet::new();
            for item in items {
                live.extend(walk(item, true, caught, out));
            }
            live
        }
        GExpr::Entries { entries } => {
            let mut live = HashSet::new();
            for (k, v) in entries {
                live.extend(walk(k, true, caught, out));
                live.extend(walk(v, true, caught, out));
            }
            live
        }
        GExpr::GetKey {
            target, default, ..
        } => {
            let mut live = walk(target, true, caught, out);
            if let Some(d) = default {
                live.extend(walk(d, used, caught, out));
            }
            live
        }
        GExpr::Call { args, .. } => {
            let mut live = HashSet::new();
            for arg in args {
                live.extend(walk(arg, true, caught, out));
            }
            live
        }
        GExpr::Coll {
            params,
            body,
            collection,
            init,
            ..
        } => {
            let mut live = walk(collection, true, caught, out);
            if let Some(i) = init {
                live.extend(walk(i, true, caught, out));
            }
            let mut body_live = walk(body, true, caught, out);
            for p in params {
                body_live.remove(p);
            }
            live.extend(body_live);
            live
        }
        GExpr::Let { bindings, body } => {
            let mut live = walk(body, used, caught, out);
            for binding in bindings.iter().rev() {
                let mut names = Vec::new();
                pattern_bound_names(&binding.pattern, &mut names);
                // Destructuring patterns unpack the value eagerly, so only Wildcard and
                // unreferenced Ident bindings leave the RHS value completely unread.
                let rhs_used = match &binding.pattern {
                    GPattern::Wildcard => false,
                    GPattern::Ident { name } => name != "_" && live.contains(name),
                    GPattern::Keys { .. } | GPattern::Vector { .. } => true,
                };
                for name in names {
                    live.remove(name);
                }
                walk_pattern_defaults(&binding.pattern, caught, out, &mut live);
                live.extend(walk(&binding.value, rhs_used, caught, out));
            }
            live
        }
        GExpr::Iterate { bindings, body } => {
            let mut live = walk(body, used, caught, out);
            for binding in bindings.iter().rev() {
                let mut names = Vec::new();
                pattern_bound_names(&binding.pattern, &mut names);
                for name in names {
                    live.remove(name);
                }
                walk_pattern_defaults(&binding.pattern, caught, out, &mut live);
                live.extend(walk(&binding.value, true, caught, out));
            }
            live
        }
        GExpr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            let mut live = walk(cond, true, caught, out);
            live.extend(walk(then_branch, used, caught, out));
            if let Some(el) = else_branch {
                live.extend(walk(el, used, caught, out));
            }
            live
        }
        GExpr::Effect(call) => {
            let mut live = walk(&call.input, true, caught, out);
            if let Some(options) = &call.options {
                live.extend(walk(options, true, caught, out));
            }
            live
        }
        GExpr::Deadline { millis, body } => {
            let mut live = walk(millis, true, caught, out);
            live.extend(walk(body, used, caught, out));
            live
        }
        GExpr::Loop {
            prev,
            index,
            condition,
            body,
            ..
        } => {
            let mut cond_live = walk(condition, true, caught, out);
            let mut body_live = walk(body, true, caught, out);
            cond_live.remove(prev);
            body_live.remove(prev);
            if let Some(idx) = index {
                cond_live.remove(idx);
                body_live.remove(idx);
            }
            cond_live.extend(body_live);
            cond_live
        }
        GExpr::Each {
            item,
            index,
            collection,
            body,
            ..
        } => {
            let mut live = walk(collection, true, caught, out);
            let mut body_live = walk(body, used, caught, out);
            body_live.remove(item);
            if let Some(idx) = index {
                body_live.remove(idx);
            }
            live.extend(body_live);
            live
        }
        GExpr::Parallel { bodies } => {
            let mut live = HashSet::new();
            for (_, body) in bodies {
                live.extend(walk(body, used, caught, out));
            }
            live
        }
        GExpr::Group {
            step,
            handler,
            body,
        } => {
            if step.is_some() {
                out.insert(
                    expr as *const GExpr,
                    StepLiveness {
                        result_used: used,
                        caught,
                    },
                );
            }
            let inner_caught = caught || handler.is_some();
            let mut live = walk(body, used, inner_caught, out);
            if let Some(h) = handler {
                let mut h_live = walk(&h.body, used, caught, out);
                h_live.remove(&h.error);
                live.extend(h_live);
            }
            live
        }
    }
}
