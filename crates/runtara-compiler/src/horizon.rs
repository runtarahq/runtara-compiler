// Copyright (C) 2026 SyncMyOrders Sp. z o.o.
// SPDX-License-Identifier: AGPL-3.0-or-later
//! Event-Horizon and snapshot static analysis over the verified stackless branch IR
//! ([`CompiledProgram`]).
//!
//! Unlike AST-only lints, these analyses operate on the exact post-`Forms`, post-`opt`,
//! post-`settle` CFG and backward liveness (`Block::live_in`, `Block::live_buffers_in`,
//! `Term::ForkPar`, `Term::ForkEach`, `Term::LoopNext`) computed by [`crate::sm`], without
//! requiring a Wasm runtime module or linker.

use std::collections::{BTreeSet, HashMap};

use runtara_lisp::pure_expr::PureExprOp;
use runtara_lisp::span::{Diagnostic, Span};
use runtara_lisp::{EffectDeclarations, parse_workflow};
use runtara_lisp_forms::{Forms, GExpr, lower_workflow_with};
use serde_json::Value;

use crate::sm::{self, CompiledBranch, CompiledProgram, PureOp, SlotId, Term};
use crate::workflow::{CompileError, Live};

/// Maximum active wave tickets in `runtara-lisp-rt` before wave lookahead stops early.
pub const MAX_WAVE_TICKETS: u32 = 512;

/// Parse, lower (`lower_workflow_with` + `opt` + `sm::lower_to_branches`), verify, and run
/// exact Event-Horizon & snapshot diagnostics on `source` without linking a Wasm runtime.
pub fn analyze_workflow(
    source: &str,
    effects: &EffectDeclarations,
    forms: &dyn Forms,
) -> Result<Vec<Diagnostic>, CompileError> {
    let wf = parse_workflow(source).map_err(|d| CompileError::Parse(Box::new(d)))?;
    let lowered = lower_workflow_with(&wf, effects, forms).map_err(CompileError::Lower)?;
    let optimized = crate::opt::optimize(&lowered);
    let program = sm::lower_to_branches(&optimized, Some(effects), true)?;
    sm::verify_program(&program)
        .map_err(|e| CompileError::Tree(format!("state-machine verifier failed: {e}")))?;
    Ok(analyze_program(&program, Some(effects)))
}

/// Run exact Event-Horizon & snapshot diagnostics on an already-lowered [`CompiledProgram`].
pub fn analyze_program(
    program: &CompiledProgram,
    effects: Option<&EffectDeclarations>,
) -> Vec<Diagnostic> {
    let mut diagnostics = Vec::new();
    let has_any_start =
        effects.is_some_and(|decls| decls.iter().any(|d| d.imports.start.is_some()));
    let branch_startable = compute_branch_startable(program, effects);

    for branch in &program.branches {
        check_loop_accumulation(program, branch, &mut diagnostics);
        check_live_field_narrowing(program, branch, &mut diagnostics);
        check_parallelism_and_fanout(
            program,
            branch,
            effects,
            has_any_start,
            &branch_startable,
            &mut diagnostics,
        );
    }

    diagnostics
}

fn compute_branch_startable(
    program: &CompiledProgram,
    effects: Option<&EffectDeclarations>,
) -> Vec<bool> {
    let n = program.branches.len();
    let mut startable = vec![false; n];
    let Some(decls) = effects else {
        return startable;
    };
    // Direct startable effect sites per branch.
    for (idx, branch) in program.branches.iter().enumerate() {
        for blk in &branch.blocks {
            if let Term::Effect { site, .. } = blk.term
                && let Some(site_meta) = program.tables.sites.get(site as usize)
                && let Some((ns, member)) = site_meta.effect.split_once('/')
                && decls
                    .get(ns, member)
                    .is_some_and(|d| d.imports.start.is_some())
            {
                startable[idx] = true;
            }
        }
    }
    // Propagate bottom-up through ForkPar / ForkEach.
    loop {
        let mut changed = false;
        for (idx, branch) in program.branches.iter().enumerate() {
            if startable[idx] {
                continue;
            }
            for blk in &branch.blocks {
                let child_start = match &blk.term {
                    Term::ForkPar { children, .. } => {
                        children.iter().any(|c| startable[c.branch as usize])
                    }
                    Term::ForkEach { branch: cb, .. } => startable[*cb as usize],
                    _ => false,
                };
                if child_start {
                    startable[idx] = true;
                    changed = true;
                    break;
                }
            }
        }
        if !changed {
            break;
        }
    }
    startable
}

fn collect_branch_non_startable_effects(
    program: &CompiledProgram,
    branch_id: u32,
    effects: Option<&EffectDeclarations>,
    out: &mut BTreeSet<String>,
) {
    let Some(decls) = effects else { return };
    let Some(branch) = program.branches.get(branch_id as usize) else {
        return;
    };
    for blk in &branch.blocks {
        match &blk.term {
            Term::Effect { site, .. } => {
                if program
                    .synthetic_sites
                    .get(*site as usize)
                    .copied()
                    .unwrap_or(false)
                {
                    continue;
                }
                if let Some(site_meta) = program.tables.sites.get(*site as usize)
                    && let Some((ns, member)) = site_meta.effect.split_once('/')
                    && decls
                        .get(ns, member)
                        .is_some_and(|d| d.imports.start.is_none())
                {
                    out.insert(site_meta.effect.clone());
                }
            }
            Term::ForkPar { children, .. } => {
                for c in children {
                    collect_branch_non_startable_effects(program, c.branch, effects, out);
                }
            }
            Term::ForkEach { branch: cb, .. } => {
                collect_branch_non_startable_effects(program, *cb, effects, out);
            }
            _ => {}
        }
    }
}

type SlotEvalMap<'a> = HashMap<SlotId, (&'a GExpr, &'a [(String, SlotId)])>;

/// W101: detect loop-carried slots grown monotonically on `LoopNext` back-edges while live
/// across an effect inside that loop.
fn check_loop_accumulation(
    program: &CompiledProgram,
    branch: &CompiledBranch,
    diagnostics: &mut Vec<Diagnostic>,
) {
    // Map each slot to its defining EvalPure and all Assign sources within `branch`.
    let mut slot_eval: SlotEvalMap<'_> = HashMap::new();
    let mut slot_assigns: HashMap<SlotId, Vec<SlotId>> = HashMap::new();
    for blk in &branch.blocks {
        for op in &blk.ops {
            match op {
                PureOp::EvalPure {
                    dst,
                    expr,
                    bound_locals,
                    ..
                } => {
                    slot_eval.insert(*dst, (expr.as_ref(), bound_locals.as_slice()));
                }
                PureOp::Assign { dst, src } => {
                    slot_assigns.entry(*dst).or_default().push(*src);
                }
                _ => {}
            }
        }
    }

    let mut reported: BTreeSet<(u32, String)> = BTreeSet::new();
    for blk in &branch.blocks {
        let Term::LoopNext { depth, .. } = blk.term else {
            continue;
        };
        for op in &blk.ops {
            let PureOp::Assign { dst, src } = op else {
                continue;
            };
            // Find the loop-binding slot(s) fed from `carried = *dst` in the loop header, and
            // recover the human-readable binding name from either `carried` or its header copy.
            let header_copies: Vec<SlotId> = slot_assigns
                .iter()
                .filter(|(_, srcs)| srcs.contains(dst))
                .map(|(&copy_dst, _)| copy_dst)
                .collect();
            let name = match branch.slot_names.get(*dst as usize) {
                Some(Live::Loop(Some(n)) | Live::Let(Some(n))) => Some(n.clone()),
                _ => header_copies
                    .iter()
                    .find_map(|&c| match branch.slot_names.get(c as usize) {
                        Some(Live::Loop(Some(n)) | Live::Let(Some(n))) => Some(n.clone()),
                        _ => None,
                    }),
            };
            let Some(name) = name else {
                continue;
            };
            if name.starts_with('#') || name == "_" {
                continue;
            }
            let Some(op_name) = find_growing_gexpr_slot(*src, *dst, &slot_eval, &slot_assigns, 0)
            else {
                continue;
            };
            // Check whether `dst` or any header copy of it is live at any effect/fork inside `depth`.
            let effect_span = branch.blocks.iter().find_map(|eblk| {
                if eblk.path_entries.len() <= depth as usize {
                    return None;
                }
                let is_live = eblk.live_in.contains(dst)
                    || header_copies.iter().any(|c| eblk.live_in.contains(c));
                if !is_live {
                    return None;
                }
                match eblk.term {
                    Term::Effect { site, .. }
                        if !program
                            .synthetic_sites
                            .get(site as usize)
                            .copied()
                            .unwrap_or(false) =>
                    {
                        Some(program.site_spans.get(site as usize).copied().flatten())
                    }
                    Term::ForkPar { .. } | Term::ForkEach { .. } => Some(
                        eblk.open_groups
                            .first()
                            .and_then(|&g| program.step_spans.get(g as usize).copied().flatten()),
                    ),
                    _ => None,
                }
            });
            let Some(site_span) = effect_span else {
                continue;
            };
            if !reported.insert((depth, name.clone())) {
                continue;
            }
            let span = blk
                .open_groups
                .first()
                .and_then(|&g| program.step_spans.get(g as usize).copied().flatten())
                .or(site_span)
                .unwrap_or_default();
            diagnostics.push(
                Diagnostic::warning(
                    "W101",
                    format!(
                        "loop binding `{name}` grows via `{op_name}` on each iteration and is live across an effect inside this loop"
                    ),
                    span,
                )
                .with_hint(
                    "every suspension or checkpoint re-serializes the full accumulated value; keep only the minimal state needed across iterations",
                )
                .with_param("binding", name.as_str())
                .with_param("op", op_name),
            );
        }
    }
}

fn find_growing_gexpr_slot(
    slot: SlotId,
    carried: SlotId,
    slot_eval: &SlotEvalMap<'_>,
    slot_assigns: &HashMap<SlotId, Vec<SlotId>>,
    depth: usize,
) -> Option<&'static str> {
    if depth > 6 {
        return None;
    }
    if let Some(&(expr, bound)) = slot_eval.get(&slot) {
        return find_growing_gexpr(expr, carried, bound, slot_eval, slot_assigns, depth + 1);
    }
    if let Some(prevs) = slot_assigns.get(&slot) {
        for &prev in prevs {
            if prev != slot
                && prev != carried
                && let Some(op) =
                    find_growing_gexpr_slot(prev, carried, slot_eval, slot_assigns, depth + 1)
            {
                return Some(op);
            }
        }
    }
    None
}

fn find_growing_gexpr(
    expr: &GExpr,
    carried: SlotId,
    bound: &[(String, SlotId)],
    slot_eval: &SlotEvalMap<'_>,
    slot_assigns: &HashMap<SlotId, Vec<SlotId>>,
    depth: usize,
) -> Option<&'static str> {
    if depth > 6 {
        return None;
    }
    match expr {
        GExpr::Local { name } => {
            let s = bound
                .iter()
                .rev()
                .find(|(n, _)| n == name)
                .map(|(_, s)| *s)?;
            if s == carried {
                return None;
            }
            find_growing_gexpr_slot(s, carried, slot_eval, slot_assigns, depth + 1)
        }
        GExpr::Call { op, args } => {
            if matches!(
                op,
                PureExprOp::Take
                    | PureExprOp::Drop
                    | PureExprOp::Dissoc
                    | PureExprOp::SelectKeys
                    | PureExprOp::Rest
            ) {
                return None;
            }
            if *op == PureExprOp::VecFn
                && let Some(first) = args.first()
            {
                return find_growing_gexpr(
                    first,
                    carried,
                    bound,
                    slot_eval,
                    slot_assigns,
                    depth + 1,
                );
            }
            let op_name = match op {
                PureExprOp::Conj => Some("conj"),
                PureExprOp::Assoc => Some("assoc"),
                PureExprOp::AssocIn => Some("assoc-in"),
                PureExprOp::Merge => Some("merge"),
                PureExprOp::Concat => Some("concat"),
                PureExprOp::Str => Some("str"),
                _ => None,
            }?;
            let refs_carried = args
                .iter()
                .any(|a| gexpr_refs_slot(a, carried, bound, slot_eval, slot_assigns, depth + 1));
            refs_carried.then_some(op_name)
        }
        GExpr::Let { body, .. } => {
            find_growing_gexpr(body, carried, bound, slot_eval, slot_assigns, depth + 1)
        }
        GExpr::If {
            then_branch,
            else_branch,
            ..
        } => find_growing_gexpr(
            then_branch,
            carried,
            bound,
            slot_eval,
            slot_assigns,
            depth + 1,
        )
        .or_else(|| {
            else_branch.as_deref().and_then(|e| {
                find_growing_gexpr(e, carried, bound, slot_eval, slot_assigns, depth + 1)
            })
        }),
        _ => None,
    }
}

fn gexpr_refs_slot(
    expr: &GExpr,
    carried: SlotId,
    bound: &[(String, SlotId)],
    slot_eval: &SlotEvalMap<'_>,
    slot_assigns: &HashMap<SlotId, Vec<SlotId>>,
    depth: usize,
) -> bool {
    if depth > 6 {
        return false;
    }
    match expr {
        GExpr::Local { name } => {
            let Some(s) = bound.iter().rev().find(|(n, _)| n == name).map(|(_, s)| *s) else {
                return false;
            };
            if s == carried {
                return true;
            }
            if let Some(&(e, b)) = slot_eval.get(&s)
                && gexpr_refs_slot(e, carried, b, slot_eval, slot_assigns, depth + 1)
            {
                return true;
            }
            slot_assigns
                .get(&s)
                .is_some_and(|prevs| prevs.contains(&carried))
        }
        _ => false,
    }
}

/// W103: detect whole named slots kept in `Block::live_in` across multiple capturable sites
/// (or inside a loop/each) when every read of that slot only projects 1–3 keyword fields.
fn check_live_field_narrowing(
    program: &CompiledProgram,
    branch: &CompiledBranch,
    diagnostics: &mut Vec<Diagnostic>,
) {
    for slot in branch.num_params..branch.num_slots {
        let Some(Live::Let(Some(name))) = branch.slot_names.get(slot as usize) else {
            continue;
        };
        if name.starts_with('#') || name.starts_with("__futures_") || name == "_" {
            continue;
        }
        // Count distinct non-synthetic capturable sites where `slot` is in `live_in`.
        let mut site_count = 0usize;
        let mut crosses_loop = false;
        let mut first_span: Option<Span> = None;
        for blk in &branch.blocks {
            if !blk.live_in.contains(&slot) {
                continue;
            }
            let capturable = match blk.term {
                Term::Effect { site, .. } => {
                    let synth = program
                        .synthetic_sites
                        .get(site as usize)
                        .copied()
                        .unwrap_or(false);
                    if !synth {
                        first_span = first_span
                            .or_else(|| program.site_spans.get(site as usize).copied().flatten());
                    }
                    !synth
                }
                Term::ForkPar { .. } | Term::ForkEach { .. } => true,
                _ => false,
            };
            if capturable {
                site_count += 1;
                if !blk.path_entries.is_empty() {
                    crosses_loop = true;
                }
            }
        }
        if site_count < 2 && !(crosses_loop && site_count >= 1) {
            continue;
        }

        // Check every use of `slot` across `branch`.
        let mut whole_use = false;
        let mut fields = BTreeSet::new();
        for blk in &branch.blocks {
            for op in &blk.ops {
                match op {
                    PureOp::BindKeyField { src, key, .. } if *src == slot => {
                        fields.insert(key.clone());
                    }
                    PureOp::EvalPure {
                        reads,
                        expr,
                        bound_locals,
                        ..
                    } if reads.contains(&slot) => {
                        let names: Vec<&str> = bound_locals
                            .iter()
                            .filter(|(_, s)| *s == slot)
                            .map(|(n, _)| n.as_str())
                            .collect();
                        for local_name in names {
                            collect_gexpr_field_usage(
                                expr,
                                local_name,
                                &mut whole_use,
                                &mut fields,
                            );
                        }
                    }
                    PureOp::Assign { src, .. }
                    | PureOp::DestructureVectorCheck { src }
                    | PureOp::VectorItem { src, .. }
                    | PureOp::VectorTail { src, .. }
                    | PureOp::SeqItems { src, .. }
                        if *src == slot =>
                    {
                        whole_use = true;
                    }
                    PureOp::InitEachBuffer { items_slot, .. }
                    | PureOp::EachBindItem { items_slot, .. }
                        if *items_slot == slot =>
                    {
                        whole_use = true;
                    }
                    PureOp::EachStoreResult { val_slot, .. } if *val_slot == slot => {
                        whole_use = true;
                    }
                    PureOp::EachFinish { count_slot, .. } if *count_slot == slot => {
                        whole_use = true;
                    }
                    PureOp::BuildParMap { entries, .. }
                        if entries.iter().any(|(_, s)| *s == slot) =>
                    {
                        whole_use = true;
                    }
                    _ => {}
                }
                if whole_use {
                    break;
                }
            }
            if whole_use {
                break;
            }
            // Any terminator reading `slot` uses it whole — EXCEPT `ExitGroupOk { val_slot: slot }`
            // in the block that just defined `slot` (the step exiting its own group).
            let defined_here = blk
                .ops
                .iter()
                .any(|op| matches!(op, PureOp::Assign { dst, .. } if *dst == slot));
            let is_own_group_exit = matches!(
                blk.term,
                Term::ExitGroupOk { val_slot, .. } if val_slot == slot && defined_here
            );
            if !is_own_group_exit && term_uses_slot(&blk.term, slot) {
                whole_use = true;
                break;
            }
        }

        if whole_use || fields.is_empty() || fields.len() > 3 {
            continue;
        }
        let fields_vec: Vec<String> = fields.into_iter().collect();
        let keys_str = fields_vec.join(" ");
        diagnostics.push(
            Diagnostic::warning(
                "W103",
                format!(
                    "binding `{name}` is kept whole across {site_count} downstream effect site(s), though only `{}` {} ever read",
                    fields_vec
                        .iter()
                        .map(|f| format!(":{f}"))
                        .collect::<Vec<_>>()
                        .join(", "),
                    if fields_vec.len() == 1 { "is" } else { "are" }
                ),
                first_span.unwrap_or_default(),
            )
            .with_hint(format!(
                "destructure `{{:keys [{keys_str}]}}` early so snapshots only capture the needed field(s)"
            ))
            .with_param("binding", name.as_str())
            .with_param("fields", fields_vec)
            .with_param("siteCount", site_count as u64),
        );
    }
}

fn term_uses_slot(term: &Term, slot: SlotId) -> bool {
    match term {
        Term::Branch { cond, .. } => *cond == slot,
        Term::BranchIfZero { val, .. } => *val == slot,
        Term::EachInit {
            items_slot,
            count_slot,
            ..
        }
        | Term::EachNext {
            items_slot,
            count_slot,
            ..
        } => *items_slot == slot || *count_slot == Some(slot),
        Term::Effect {
            input_slot,
            options_slot,
            ..
        } => *input_slot == slot || *options_slot == Some(slot),
        Term::ExitGroupOk { val_slot, .. } => *val_slot == slot,
        Term::EnterDeadline {
            now_slot,
            millis_slot,
            ..
        } => *now_slot == slot || *millis_slot == slot,
        Term::ForkPar { children, .. } => children.iter().any(|c| c.captures.contains(&slot)),
        Term::ForkEach {
            items_slot,
            count_slot,
            captures,
            ..
        } => *items_slot == slot || *count_slot == slot || captures.contains(&slot),
        Term::Fail { err_slot } => *err_slot == slot,
        Term::Return { val_slot } => *val_slot == slot,
        _ => false,
    }
}

fn collect_gexpr_field_usage(
    expr: &GExpr,
    name: &str,
    whole_use: &mut bool,
    fields: &mut BTreeSet<String>,
) {
    if *whole_use {
        return;
    }
    match expr {
        GExpr::Local { name: n } if n == name => {
            *whole_use = true;
        }
        GExpr::Call {
            op: PureExprOp::Get,
            args,
        } if args.len() >= 2 => {
            if matches!(&args[0], GExpr::Local { name: n } if n == name)
                && let Some(key) = gexpr_static_key(&args[1])
            {
                fields.insert(key.to_string());
                for rest in &args[2..] {
                    collect_gexpr_field_usage(rest, name, whole_use, fields);
                }
                return;
            }
            for a in args {
                collect_gexpr_field_usage(a, name, whole_use, fields);
            }
        }
        GExpr::Call { args, .. }
        | GExpr::Fail { args, .. }
        | GExpr::Vector { items: args }
        | GExpr::Set { items: args }
        | GExpr::Recur { args } => {
            for a in args {
                collect_gexpr_field_usage(a, name, whole_use, fields);
            }
        }
        GExpr::Entries { entries } => {
            for (k, v) in entries {
                collect_gexpr_field_usage(k, name, whole_use, fields);
                collect_gexpr_field_usage(v, name, whole_use, fields);
            }
        }
        GExpr::Let { bindings, body } => {
            let mut shadowed = false;
            for b in bindings {
                if !shadowed {
                    collect_gexpr_field_usage(&b.value, name, whole_use, fields);
                    if pattern_binds(&b.pattern, name) {
                        shadowed = true;
                    }
                }
            }
            if !shadowed {
                collect_gexpr_field_usage(body, name, whole_use, fields);
            }
        }
        GExpr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            collect_gexpr_field_usage(cond, name, whole_use, fields);
            collect_gexpr_field_usage(then_branch, name, whole_use, fields);
            if let Some(el) = else_branch {
                collect_gexpr_field_usage(el, name, whole_use, fields);
            }
        }
        GExpr::Coll {
            params,
            body,
            collection,
            init,
            ..
        } => {
            collect_gexpr_field_usage(collection, name, whole_use, fields);
            if let Some(i) = init {
                collect_gexpr_field_usage(i, name, whole_use, fields);
            }
            if !params.iter().any(|p| p == name) {
                collect_gexpr_field_usage(body, name, whole_use, fields);
            }
        }
        GExpr::Loop { bindings, body, .. } => {
            let mut shadowed = false;
            for b in bindings {
                if !shadowed {
                    collect_gexpr_field_usage(&b.value, name, whole_use, fields);
                    if pattern_binds(&b.pattern, name) {
                        shadowed = true;
                    }
                }
            }
            if !shadowed {
                collect_gexpr_field_usage(body, name, whole_use, fields);
            }
        }
        GExpr::Group { handler, body, .. } => {
            collect_gexpr_field_usage(body, name, whole_use, fields);
            if let Some(h) = handler
                && h.error != name
            {
                collect_gexpr_field_usage(&h.body, name, whole_use, fields);
            }
        }
        GExpr::Deadline { millis, body } => {
            collect_gexpr_field_usage(millis, name, whole_use, fields);
            collect_gexpr_field_usage(body, name, whole_use, fields);
        }
        GExpr::Effect(c) => {
            collect_gexpr_field_usage(&c.input, name, whole_use, fields);
            if let Some(opt) = &c.options {
                collect_gexpr_field_usage(opt, name, whole_use, fields);
            }
        }
        GExpr::Each {
            item,
            index,
            collection,
            body,
            ..
        } => {
            collect_gexpr_field_usage(collection, name, whole_use, fields);
            if item != name && index.as_deref() != Some(name) {
                collect_gexpr_field_usage(body, name, whole_use, fields);
            }
        }
        GExpr::Parallel { bodies } => {
            for b in bodies {
                collect_gexpr_field_usage(&b.body, name, whole_use, fields);
            }
        }
        GExpr::Lit { .. }
        | GExpr::Kw { .. }
        | GExpr::Big { .. }
        | GExpr::Ref { .. }
        | GExpr::Local { .. } => {}
    }
}

fn gexpr_static_key(expr: &GExpr) -> Option<&str> {
    match expr {
        GExpr::Kw { name } => Some(name.as_str()),
        GExpr::Lit {
            value: Value::String(s),
        } => Some(s.as_str()),
        _ => None,
    }
}

fn pattern_binds(pat: &runtara_lisp_forms::GPattern, name: &str) -> bool {
    match pat {
        runtara_lisp_forms::GPattern::Wildcard => false,
        runtara_lisp_forms::GPattern::Ident { name: n } => n == name,
        runtara_lisp_forms::GPattern::Keys { keys, as_name, .. } => {
            keys.iter().any(|k| k == name) || as_name.as_deref() == Some(name)
        }
        runtara_lisp_forms::GPattern::Vector {
            items,
            rest,
            as_name,
        } => {
            items.iter().any(|i| pattern_binds(i, name))
                || rest.as_deref().is_some_and(|r| pattern_binds(r, name))
                || as_name.as_deref() == Some(name)
        }
    }
}

/// W104 & W106 directly over `Term::ForkPar` / `Term::ForkEach`.
fn check_parallelism_and_fanout(
    program: &CompiledProgram,
    branch: &CompiledBranch,
    effects: Option<&EffectDeclarations>,
    has_any_start: bool,
    branch_startable: &[bool],
    diagnostics: &mut Vec<Diagnostic>,
) {
    for blk in &branch.blocks {
        match &blk.term {
            Term::ForkPar {
                step_groups,
                children,
                ..
            } => {
                if has_any_start && children.len() >= 2 {
                    let startable_count = children
                        .iter()
                        .filter(|c| branch_startable[c.branch as usize])
                        .count();
                    if startable_count < 2 {
                        let mut non_start = BTreeSet::new();
                        for c in children {
                            if !branch_startable[c.branch as usize] {
                                collect_branch_non_startable_effects(
                                    program,
                                    c.branch,
                                    effects,
                                    &mut non_start,
                                );
                            }
                        }
                        if !non_start.is_empty() {
                            let span = step_groups
                                .first()
                                .and_then(|&g| {
                                    program.step_spans.get(g as usize).copied().flatten()
                                })
                                .unwrap_or_default();
                            diagnostics.push(
                                Diagnostic::warning(
                                    "W104",
                                    "these parallel `future` branches cannot overlap because fewer than two branches call a `start`-capable effect",
                                    span,
                                )
                                .with_hint("calls without a `start` import run sequentially while still paying branch-pair overhead")
                                .with_param("form", "future")
                                .with_param("effects", non_start.into_iter().collect::<Vec<_>>()),
                            );
                        }
                    }
                }
            }
            Term::ForkEach {
                each_group,
                branch: child_branch,
                limit,
                ..
            } => {
                let span = program
                    .step_spans
                    .get(*each_group as usize)
                    .copied()
                    .flatten()
                    .unwrap_or_default();
                if has_any_start && !branch_startable[*child_branch as usize] {
                    let mut non_start = BTreeSet::new();
                    collect_branch_non_startable_effects(
                        program,
                        *child_branch,
                        effects,
                        &mut non_start,
                    );
                    if !non_start.is_empty() {
                        diagnostics.push(
                            Diagnostic::warning(
                                "W104",
                                "overlapping mapping form cannot overlap items because none of its called effects support concurrent `start`",
                                span,
                            )
                            .with_hint("remove `:parallelism` or call a `start`-capable effect so branch pairs are not opened without concurrency")
                            .with_param("form", "split")
                            .with_param("effects", non_start.into_iter().collect::<Vec<_>>()),
                        );
                    }
                }
                match limit {
                    None => {
                        diagnostics.push(
                            Diagnostic::warning(
                                "W106",
                                format!(
                                    "unbounded `:parallelism :unlimited` opens one concurrent branch pair per item and hits the wave ticket cap ({MAX_WAVE_TICKETS}) on large collections"
                                ),
                                span,
                            )
                            .with_hint("bound concurrency explicitly, e.g. `^{:parallelism 16}`")
                            .with_param("limit", "unlimited")
                            .with_param("maxWaveTickets", MAX_WAVE_TICKETS),
                        );
                    }
                    Some(n) if *n > MAX_WAVE_TICKETS => {
                        diagnostics.push(
                            Diagnostic::warning(
                                "W106",
                                format!(
                                    "`:parallelism {n}` exceeds the wave lookahead ticket cap ({MAX_WAVE_TICKETS})"
                                ),
                                span,
                            )
                            .with_hint(format!(
                                "choose a `:parallelism` cap at or below {MAX_WAVE_TICKETS}"
                            ))
                            .with_param("limit", *n)
                            .with_param("maxWaveTickets", MAX_WAVE_TICKETS),
                        );
                    }
                    _ => {}
                }
            }
            _ => {}
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use runtara_lisp::{EffectDeclaration, EffectImports, EffectName, EffectSignature, ImportName};
    use runtara_lisp_forms::NoForms;
    use serde_json::json;

    fn effects() -> EffectDeclarations {
        let mut decls = EffectDeclarations::new();
        for (name, has_start) in [
            ("store/get-order", true),
            ("sync/log", false),
            ("mail/send", false),
        ] {
            decls
                .declare(EffectDeclaration {
                    name: EffectName::parse(name).unwrap(),
                    imports: EffectImports {
                        call: ImportName::new("effects", name),
                        start: has_start
                            .then(|| ImportName::new("effects", &format!("{name}!start"))),
                        handed: None,
                    },
                    signature: EffectSignature::default(),
                    positional: Vec::new(),
                    kind: None,
                    clock: false,
                    starts_run: None,
                })
                .unwrap();
        }
        decls
    }

    fn run_horizon(body: &str) -> Vec<Diagnostic> {
        let src = format!(
            "(ns t (:require [store :as store] [sync :as sync] [mail :as mail]))\n(defn run [data]\n  {body})"
        );
        analyze_workflow(&src, &effects(), &NoForms).unwrap()
    }

    #[test]
    fn sm_horizon_detects_loop_growth_field_narrowing_false_parallelism_and_fanout() {
        // W101 on sm.rs LoopNext back-edge
        let w101 = run_horizon(
            "(loop [i 0 acc []]
               (if (< i 5)
                 (let [o (store/get-order {:id i})]
                   (recur (inc i) (conj acc o)))
                 acc))",
        );
        assert!(
            w101.iter()
                .any(|d| d.code == "W101" && d.params["binding"] == json!("acc")),
            "{w101:#?}"
        );

        // Automatic compiler field narrowing eliminates W103 for 2-arg static keyword reads on
        // effect results...
        let auto_narrowed = run_horizon(
            "(let [order (store/get-order {:id 1})
                   _     (sync/log {:m 1})
                   _     (mail/send {:m 2})]
               (:id order))",
        );
        assert!(
            !auto_narrowed.iter().any(|d| d.code == "W103"),
            "compiler should auto-narrow `order`: {auto_narrowed:#?}"
        );

        // ...while non-auto-narrowed bindings (e.g. a pure binding or 3-arg `get` with default)
        // still report W103 on exact sm.rs live_in.
        let w103 = run_horizon(
            "(let [order (assoc (:raw data) :tag \"x\")
                   _     (sync/log {:m 1})
                   _     (mail/send {:m 2})]
               (:id order))",
        );
        assert!(
            w103.iter().any(|d| d.code == "W103"
                && d.params["binding"] == json!("order")
                && d.params["fields"] == json!(["id"])),
            "{w103:#?}"
        );

        // W104 on ForkPar with non-startable effects
        let w104 = run_horizon(
            "(let [a (future (sync/log {:m 1}))
                   b (future (mail/send {:m 2}))]
               [@a @b])",
        );
        assert!(w104.iter().any(|d| d.code == "W104"), "{w104:#?}");

        // W106 on unbounded ForkEach
        let w106 = run_horizon("(pmap (fn [id] (store/get-order {:id id})) (:ids data))");
        assert!(w106.iter().any(|d| d.code == "W106"), "{w106:#?}");
    }
}
