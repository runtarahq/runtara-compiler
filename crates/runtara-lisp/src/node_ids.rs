// Copyright (C) 2025 SyncMyOrders Sp. z o.o.
// SPDX-License-Identifier: AGPL-3.0-or-later
//! Construct ids: the name of each construct of a workflow, as a canvas and the analyses
//! refer to it.

use std::collections::{BTreeSet, HashMap, HashSet};

use runtara_durable_keys::{normalize_step_id, numbered_step_id};

use crate::ast::*;
use crate::span::{Span, Spanned};

/// Options controlling which non-step constructs receive canvas node IDs in [`NodeIdMap`].
///
/// Durable runtime step IDs ([`step_ids`]) are unaffected by these options.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct NodeIdOptions {
    /// Also expand pure `(try ...)` and `(mapv ...)` / `(pmap ...)` / `(map-indexed ...)` forms
    /// whose bodies call a `defn-` helper that can `(fail ...)`.
    pub expand_pure_control_flow: bool,
}

/// The id of every construct in a workflow that a canvas shows as a node: each step, each
/// branching form, each pure `let` binding. Ids are assigned in source order and are the same
/// on every build of the same tree.
///
/// Every id is a step ID as `runtara_durable_keys` has it: lowercase letters, digits and
/// `-`. A construct's name (its `:id`, or the name it is bound to) is normalized into one
/// (`order_total` is `order-total`). A second construct that asks for an id already taken is
/// numbered (`order-2`), and one with no name is numbered after its kind (`call-1`, `if-2`).
///
/// The maps are keyed by address, so a map is valid only while the tree it was built from is
/// neither moved nor changed.
pub struct NodeIdMap {
    pub let_binding_ids: HashMap<*const LetBinding, String>,
    pub expr_node_ids: HashMap<*const Expr, String>,
    pub pure_binding_ids: BTreeSet<String>,
    pub pure_binding_order: Vec<String>,
    /// Where each construct is in the source, by id.
    spans: HashMap<String, Span>,
    /// The ids that are steps': a call's, a mapping form's, a loop's.
    steps: HashSet<String>,
    /// The ids made from a name: an `:id`, or the name a construct is bound to.
    named: HashSet<String>,
    /// Explicit `:id`s declared on effect steps, reserved so outer non-step containers/bindings
    /// never claim them and rename a step's `runtime_step_id`.
    reserved_explicit_step_ids: HashSet<String>,
    used_ids: HashSet<String>,
    synthetic_counter: usize,
    /// How many `fail`s have been named. They are counted apart, so naming them moves no
    /// other construct's number.
    fail_counter: usize,
    options: NodeIdOptions,
}

impl NodeIdMap {
    pub fn build(wf: &LispWorkflow) -> Self {
        Self::build_with_options(wf, NodeIdOptions::default())
    }

    pub fn build_with_options(wf: &LispWorkflow, options: NodeIdOptions) -> Self {
        let mut reserved_explicit_step_ids = HashSet::new();
        collect_explicit_step_ids(&wf.body.node, &mut reserved_explicit_step_ids);
        let mut map = Self {
            let_binding_ids: HashMap::new(),
            expr_node_ids: HashMap::new(),
            pure_binding_ids: BTreeSet::new(),
            pure_binding_order: Vec::new(),
            spans: HashMap::new(),
            steps: HashSet::new(),
            named: HashSet::new(),
            reserved_explicit_step_ids,
            used_ids: HashSet::from(["start".to_string(), "finish".to_string()]),
            synthetic_counter: 0,
            fail_counter: 0,
            options,
        };
        let mut later = Vec::new();
        map.visit(&wf.body, None, &mut later);
        // What the values hold, in the order met; a value inside one is met in its turn.
        let mut next = 0;
        while next < later.len() {
            let held = later[next];
            next += 1;
            map.visit(held, None, &mut later);
        }
        // The two ids every workflow has: its parameters, and the pure expression it ends in.
        map.spans.insert("start".to_string(), wf.run_params.span);
        if let Some(span) = output_span(&wf.body) {
            map.spans.insert("finish".to_string(), span);
        }
        map
    }

    fn is_expanded(&self, expr: &Expr) -> bool {
        if self.options.expand_pure_control_flow {
            expr.has_expandable_control_flow()
        } else {
            expr.has_flow_nodes()
        }
    }

    /// Where the construct with this id is in the source.
    pub fn span(&self, id: &str) -> Option<Span> {
        self.spans.get(id).copied()
    }

    /// The options this map was built with.
    pub fn options(&self) -> NodeIdOptions {
        self.options
    }

    /// Whether the construct with this id was given it from a name, not numbered after its
    /// kind.
    pub fn is_named(&self, id: &str) -> bool {
        self.named.contains(id)
    }

    /// An id not yet taken: made from `preferred` where it gives one, else `prefix` and a
    /// number.
    pub fn alloc_id(&mut self, preferred: Option<&str>, prefix: &str) -> String {
        self.alloc_id_inner(preferred, prefix, false)
    }

    /// Like [`Self::alloc_id`], but avoids ids reserved for steps with an explicit `:id` so a
    /// non-step container or pure binding never renames an explicit step's runtime id.
    fn alloc_non_step_id(&mut self, preferred: Option<&str>, prefix: &str) -> String {
        self.alloc_id_inner(preferred, prefix, true)
    }

    fn alloc_id_inner(
        &mut self,
        preferred: Option<&str>,
        prefix: &str,
        avoid_reserved_step_ids: bool,
    ) -> String {
        let can_take = |used: &mut HashSet<String>, cand: &str| {
            !(avoid_reserved_step_ids && self.reserved_explicit_step_ids.contains(cand))
                && used.insert(cand.to_string())
        };
        if let Some(name) = preferred.filter(|n| *n != "_").and_then(normalize_step_id) {
            let mut cand = name.clone();
            let mut n = 2usize;
            while !can_take(&mut self.used_ids, &cand) {
                cand = numbered_step_id(&name, n);
                n += 1;
            }
            self.named.insert(cand.clone());
            return cand;
        }
        loop {
            self.synthetic_counter += 1;
            let cand = numbered_step_id(prefix, self.synthetic_counter);
            if can_take(&mut self.used_ids, &cand) {
                return cand;
            }
        }
    }

    /// Name the constructs of `spanned`. A value that is no construct itself (a literal, a
    /// function's arguments) may still hold steps: it is put in `later`, to be named once
    /// every construct outside such values has its number.
    fn visit<'a>(
        &mut self,
        spanned: &'a Spanned<Expr>,
        binding_name: Option<&str>,
        later: &mut Vec<&'a Spanned<Expr>>,
    ) {
        let expr = &spanned.node;
        match expr {
            Expr::Let { bindings, body } => {
                // A `let` that is only a futures group is named as the group.
                let group_name = if is_futures_let(expr) {
                    binding_name
                } else {
                    None
                };
                for b in bindings {
                    let b_name = b.pattern.step_name().or(group_name);
                    if self.is_expanded(&b.value.node) {
                        self.visit(&b.value, b_name, later);
                    } else {
                        let id = self.alloc_non_step_id(b_name, "bind");
                        self.let_binding_ids
                            .insert(b as *const LetBinding, id.clone());
                        self.spans.insert(id.clone(), b.span());
                        self.pure_binding_ids.insert(id.clone());
                        self.pure_binding_order.push(id);
                        self.visit_fails(&b.value);
                    }
                    for def in b.pattern.default_exprs() {
                        if def.node.is_effectful() {
                            later.push(def);
                        } else {
                            self.visit_fails(def);
                        }
                    }
                }
                self.visit(body, binding_name, later);
            }
            Expr::Do(exprs) => {
                for (i, e) in exprs.iter().enumerate() {
                    let is_last = i + 1 == exprs.len();
                    self.visit(e, if is_last { binding_name } else { None }, later);
                }
            }
            Expr::Recur(args) => {
                for a in args {
                    self.visit(a, None, later);
                }
            }
            Expr::Parallel { branches } => {
                let id = self.alloc_non_step_id(binding_name, "parallel");
                self.spans.insert(id.clone(), spanned.span);
                self.expr_node_ids.insert(expr as *const Expr, id);
                for br in branches {
                    self.visit(&br.value, Some(&br.name.node), later);
                }
            }
            Expr::If {
                cond,
                then_branch,
                else_branch,
            } => {
                let id = self.alloc_non_step_id(binding_name, "if");
                self.spans.insert(id.clone(), spanned.span);
                self.expr_node_ids.insert(expr as *const Expr, id);
                if cond.node.is_effectful() {
                    later.push(cond);
                } else {
                    self.visit_fails(cond);
                }
                self.visit(then_branch, None, later);
                if let Some(el) = else_branch {
                    self.visit(el, None, later);
                }
            }
            Expr::Case {
                scrutinee,
                arms,
                else_branch,
            } => {
                let id = self.alloc_non_step_id(binding_name, "case");
                self.spans.insert(id.clone(), spanned.span);
                self.expr_node_ids.insert(expr as *const Expr, id);
                if scrutinee.node.is_effectful() {
                    later.push(scrutinee);
                } else {
                    self.visit_fails(scrutinee);
                }
                for (_, arm) in arms {
                    self.visit(arm, None, later);
                }
                if let Some(el) = else_branch {
                    self.visit(el, None, later);
                }
            }
            Expr::Cond { arms, else_branch } => {
                let id = self.alloc_non_step_id(binding_name, "cond");
                self.spans.insert(id.clone(), spanned.span);
                self.expr_node_ids.insert(expr as *const Expr, id);
                for (test, arm) in arms {
                    if test.node.is_effectful() {
                        later.push(test);
                    } else {
                        self.visit_fails(test);
                    }
                    self.visit(arm, None, later);
                }
                if let Some(el) = else_branch {
                    self.visit(el, None, later);
                }
            }
            Expr::Try {
                body,
                catch_arms,
                else_branch,
                ..
            } => {
                let id = self.alloc_non_step_id(binding_name, "try");
                self.spans.insert(id.clone(), spanned.span);
                self.expr_node_ids.insert(expr as *const Expr, id);
                self.visit(body, None, later);
                for (cond, h) in catch_arms {
                    if cond.node.is_effectful() {
                        later.push(cond);
                    } else {
                        self.visit_fails(cond);
                    }
                    self.visit(h, None, later);
                }
                if let Some(el) = else_branch {
                    self.visit(el, None, later);
                }
            }
            // A function given to a call: the steps in its body are steps like any others.
            Expr::Fn { body, .. } => self.visit(body, None, later),
            step if step.is_effect_step() => {
                let id = self.alloc_id(step.explicit_id().or(binding_name), step_prefix(step));
                self.spans.insert(id.clone(), spanned.span);
                self.steps.insert(id.clone());
                self.expr_node_ids.insert(expr as *const Expr, id);
                match step {
                    Expr::Split(s) => {
                        if s.collection.node.is_effectful() {
                            later.push(&s.collection);
                        } else {
                            self.visit_fails(&s.collection);
                        }
                        if let Some(t) = &s.timeout_ms {
                            if t.node.is_effectful() {
                                later.push(t);
                            } else {
                                self.visit_fails(t);
                            }
                        }
                        self.visit(&s.body, None, later);
                    }
                    Expr::Loop(l) => {
                        for b in &l.bindings {
                            self.visit(&b.value, None, later);
                            for def in b.pattern.default_exprs() {
                                if def.node.is_effectful() {
                                    later.push(def);
                                } else {
                                    self.visit_fails(def);
                                }
                            }
                        }
                        if let Some(t) = &l.timeout_ms {
                            if t.node.is_effectful() {
                                later.push(t);
                            } else {
                                self.visit_fails(t);
                            }
                        }
                        self.visit(&l.body, None, later);
                    }
                    // A step in a call's arguments or options is a step of its own.
                    Expr::Call(call) => {
                        for arg in &call.args {
                            self.visit(arg, None, later);
                        }
                        for (_, value) in &call.options {
                            self.visit(value, None, later);
                        }
                    }
                    _ => {}
                }
            }
            // A place the workflow ends itself. It is a function, and nothing records it,
            // but a canvas shows it and must be able to say which one it means.
            Expr::PureCall {
                op: PureOp::Fail,
                args,
            } => {
                self.record_fail(spanned, binding_name);
                for arg in args {
                    if arg.node.is_effectful() {
                        later.push(arg);
                    } else {
                        self.visit_fails(arg);
                    }
                }
            }
            // A value built from others. A step among them is a step of the workflow, named
            // after the constructs that stand on their own, so that none of those is
            // renumbered by what a value happens to hold.
            Expr::Vector(items) | Expr::Set(items) => {
                for item in items {
                    if self.is_expanded(&item.node) {
                        later.push(item);
                    } else {
                        self.visit_fails(item);
                    }
                }
            }
            Expr::Map(entries) => {
                for (_, value) in entries {
                    if self.is_expanded(&value.node) {
                        later.push(value);
                    } else {
                        self.visit_fails(value);
                    }
                }
            }
            Expr::PureCall { args, .. } | Expr::HelperCall { args, .. } => {
                for arg in args {
                    if self.is_expanded(&arg.node) {
                        later.push(arg);
                    } else {
                        self.visit_fails(arg);
                    }
                }
            }
            Expr::KeywordLookup {
                target, default, ..
            } => {
                if self.is_expanded(&target.node) {
                    later.push(target);
                } else {
                    self.visit_fails(target);
                }
                if let Some(def) = default {
                    if self.is_expanded(&def.node) {
                        later.push(def);
                    } else {
                        self.visit_fails(def);
                    }
                }
            }
            Expr::Coll {
                op,
                init,
                collection,
                body,
                ..
            } => {
                let expand_as_split = matches!(op, CollOp::Mapv { .. } | CollOp::MapIndexed { .. })
                    && (self.is_expanded(&body.node)
                        || (self.options.expand_pure_control_flow && body.node.can_fail()));
                if expand_as_split {
                    let id = self.alloc_non_step_id(binding_name, "split");
                    self.spans.insert(id.clone(), spanned.span);
                    self.expr_node_ids.insert(expr as *const Expr, id);
                    if let Some(i) = init {
                        if self.is_expanded(&i.node) {
                            later.push(i);
                        } else {
                            self.visit_fails(i);
                        }
                    }
                    if self.is_expanded(&collection.node) {
                        later.push(collection);
                    } else {
                        self.visit_fails(collection);
                    }
                    self.visit(body, None, later);
                } else {
                    for sub in init
                        .as_deref()
                        .into_iter()
                        .chain([collection.as_ref(), body.as_ref()])
                    {
                        if self.is_expanded(&sub.node) {
                            later.push(sub);
                        } else {
                            self.visit_fails(sub);
                        }
                    }
                }
            }
            Expr::Loop(_) => self.visit_fails(spanned),
            _ => {}
        }
    }

    fn record_fail(&mut self, spanned: &Spanned<Expr>, binding_name: Option<&str>) {
        if self
            .expr_node_ids
            .contains_key(&(&spanned.node as *const Expr))
        {
            return;
        }
        let id = if let Some(name) = binding_name
            .filter(|n| *n != "_")
            .and_then(normalize_step_id)
        {
            let mut cand = name.clone();
            let mut n = 2usize;
            while self.reserved_explicit_step_ids.contains(&cand)
                || !self.used_ids.insert(cand.clone())
            {
                cand = numbered_step_id(&name, n);
                n += 1;
            }
            self.named.insert(cand.clone());
            cand
        } else {
            loop {
                self.fail_counter += 1;
                let candidate = numbered_step_id("fail", self.fail_counter);
                if !self.reserved_explicit_step_ids.contains(&candidate)
                    && self.used_ids.insert(candidate.clone())
                {
                    break candidate;
                }
            }
        };
        self.spans.insert(id.clone(), spanned.span);
        self.expr_node_ids.insert(&spanned.node as *const Expr, id);
    }

    /// Record any `fail` calls inside pure expressions without allocating construct ids for
    /// pure branching or binding forms inside them.
    fn visit_fails(&mut self, spanned: &Spanned<Expr>) {
        match &spanned.node {
            Expr::PureCall {
                op: PureOp::Fail,
                args,
            } => {
                self.record_fail(spanned, None);
                for a in args {
                    self.visit_fails(a);
                }
            }
            Expr::Vector(items) | Expr::Set(items) | Expr::Do(items) | Expr::Recur(items) => {
                for item in items {
                    self.visit_fails(item);
                }
            }
            Expr::Map(entries) => {
                for (_, v) in entries {
                    self.visit_fails(v);
                }
            }
            Expr::KeywordLookup {
                target, default, ..
            } => {
                self.visit_fails(target);
                if let Some(d) = default {
                    self.visit_fails(d);
                }
            }
            Expr::PureCall { args, .. } | Expr::HelperCall { args, .. } => {
                for a in args {
                    self.visit_fails(a);
                }
            }
            Expr::Coll {
                init,
                collection,
                body,
                ..
            } => {
                if let Some(i) = init {
                    self.visit_fails(i);
                }
                self.visit_fails(collection);
                self.visit_fails(body);
            }
            Expr::Let { bindings, body } => {
                for b in bindings {
                    self.visit_fails(&b.value);
                    for def in b.pattern.default_exprs() {
                        self.visit_fails(def);
                    }
                }
                self.visit_fails(body);
            }
            Expr::Loop(l) => {
                for b in &l.bindings {
                    self.visit_fails(&b.value);
                    for def in b.pattern.default_exprs() {
                        self.visit_fails(def);
                    }
                }
                if let Some(t) = &l.timeout_ms {
                    self.visit_fails(t);
                }
                self.visit_fails(&l.body);
            }
            Expr::If {
                cond,
                then_branch,
                else_branch,
            } => {
                self.visit_fails(cond);
                self.visit_fails(then_branch);
                if let Some(el) = else_branch {
                    self.visit_fails(el);
                }
            }
            Expr::Case {
                scrutinee,
                arms,
                else_branch,
            } => {
                self.visit_fails(scrutinee);
                for (_, arm) in arms {
                    self.visit_fails(arm);
                }
                if let Some(el) = else_branch {
                    self.visit_fails(el);
                }
            }
            Expr::Cond { arms, else_branch } => {
                for (test, arm) in arms {
                    self.visit_fails(test);
                    self.visit_fails(arm);
                }
                if let Some(el) = else_branch {
                    self.visit_fails(el);
                }
            }
            Expr::Try {
                body,
                catch_arms,
                else_branch,
                ..
            } => {
                self.visit_fails(body);
                for (cond, h) in catch_arms {
                    self.visit_fails(cond);
                    self.visit_fails(h);
                }
                if let Some(el) = else_branch {
                    self.visit_fails(el);
                }
            }
            Expr::Fn { body, .. } => self.visit_fails(body),
            _ => {}
        }
    }
}

/// Collect normalized explicit `:id`s declared on effect steps in `expr`, so non-step
/// constructs never take them.
fn collect_explicit_step_ids(expr: &Expr, out: &mut HashSet<String>) {
    if expr.is_effect_step()
        && let Some(raw) = expr.explicit_id()
        && let Some(norm) = normalize_step_id(raw)
    {
        out.insert(norm);
    }
    match expr {
        Expr::Nil
        | Expr::Bool(_)
        | Expr::Int(_)
        | Expr::BigInt(_)
        | Expr::Float(_)
        | Expr::Str(_)
        | Expr::Keyword(_)
        | Expr::Path(_) => {}
        Expr::Vector(items) | Expr::Set(items) | Expr::Do(items) | Expr::Recur(items) => {
            for item in items {
                collect_explicit_step_ids(&item.node, out);
            }
        }
        Expr::Map(entries) => {
            for (_, v) in entries {
                collect_explicit_step_ids(&v.node, out);
            }
        }
        Expr::KeywordLookup {
            target, default, ..
        } => {
            collect_explicit_step_ids(&target.node, out);
            if let Some(d) = default {
                collect_explicit_step_ids(&d.node, out);
            }
        }
        Expr::PureCall { args, .. } | Expr::HelperCall { args, .. } => {
            for a in args {
                collect_explicit_step_ids(&a.node, out);
            }
        }
        Expr::Coll {
            init,
            collection,
            body,
            ..
        } => {
            if let Some(i) = init {
                collect_explicit_step_ids(&i.node, out);
            }
            collect_explicit_step_ids(&collection.node, out);
            collect_explicit_step_ids(&body.node, out);
        }
        Expr::Let { bindings, body } => {
            for b in bindings {
                collect_explicit_step_ids(&b.value.node, out);
                for def in b.pattern.default_exprs() {
                    collect_explicit_step_ids(&def.node, out);
                }
            }
            collect_explicit_step_ids(&body.node, out);
        }
        Expr::Parallel { branches } => {
            for br in branches {
                collect_explicit_step_ids(&br.value.node, out);
            }
        }
        Expr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            collect_explicit_step_ids(&cond.node, out);
            collect_explicit_step_ids(&then_branch.node, out);
            if let Some(el) = else_branch {
                collect_explicit_step_ids(&el.node, out);
            }
        }
        Expr::Case {
            scrutinee,
            arms,
            else_branch,
        } => {
            collect_explicit_step_ids(&scrutinee.node, out);
            for (_, arm) in arms {
                collect_explicit_step_ids(&arm.node, out);
            }
            if let Some(el) = else_branch {
                collect_explicit_step_ids(&el.node, out);
            }
        }
        Expr::Cond { arms, else_branch } => {
            for (c, arm) in arms {
                collect_explicit_step_ids(&c.node, out);
                collect_explicit_step_ids(&arm.node, out);
            }
            if let Some(el) = else_branch {
                collect_explicit_step_ids(&el.node, out);
            }
        }
        Expr::Try {
            body,
            catch_arms,
            else_branch,
            ..
        } => {
            collect_explicit_step_ids(&body.node, out);
            for (c, h) in catch_arms {
                collect_explicit_step_ids(&c.node, out);
                collect_explicit_step_ids(&h.node, out);
            }
            if let Some(el) = else_branch {
                collect_explicit_step_ids(&el.node, out);
            }
        }
        Expr::Call(call) => {
            for a in &call.args {
                collect_explicit_step_ids(&a.node, out);
            }
            for (_, v) in &call.options {
                collect_explicit_step_ids(&v.node, out);
            }
        }
        Expr::Fn { body, .. } => collect_explicit_step_ids(&body.node, out),
        Expr::Split(s) => {
            collect_explicit_step_ids(&s.collection.node, out);
            if let Some(t) = &s.timeout_ms {
                collect_explicit_step_ids(&t.node, out);
            }
            collect_explicit_step_ids(&s.body.node, out);
        }
        Expr::Loop(l) => {
            for b in &l.bindings {
                collect_explicit_step_ids(&b.value.node, out);
                for def in b.pattern.default_exprs() {
                    collect_explicit_step_ids(&def.node, out);
                }
            }
            if let Some(t) = &l.timeout_ms {
                collect_explicit_step_ids(&t.node, out);
            }
            collect_explicit_step_ids(&l.body.node, out);
        }
    }
}

/// A step's id, and whether it was made from a name.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StepId {
    pub id: String,
    /// Made from the step's `:id` or the name it is bound to: not numbered after its kind.
    pub named: bool,
}

/// The id of every step of a workflow (a call, a mapping form, a loop), by where the form
/// is in the source: the start and the end of its span. The ids are [`NodeIdMap`]'s, so a
/// compiled program names a step as a canvas and the analyses do. A branching form, a `try`
/// and a `fail` have ids too, and are no steps: none is here, so no step is given one.
pub fn step_ids(wf: &LispWorkflow) -> std::collections::BTreeMap<(usize, usize), StepId> {
    let map = NodeIdMap::build(wf);
    map.expr_node_ids
        .values()
        .filter(|id| map.steps.contains(*id))
        .filter_map(|id| {
            map.span(id).map(|span| {
                let step = StepId {
                    id: id.clone(),
                    named: map.is_named(id),
                };
                ((span.start, span.end), step)
            })
        })
        .collect()
}

/// Where the pure expression a workflow ends in is, when it ends in one: its output.
pub fn output_span(expr: &Spanned<Expr>) -> Option<Span> {
    match &expr.node {
        Expr::Let { body, .. } => output_span(body),
        Expr::Do(xs) => xs.last().and_then(output_span),
        other if !other.is_effectful() => Some(expr.span),
        _ => None,
    }
}

/// The step ID nearest to `text`: [`normalize_step_id`]'s, or `step` where nothing is left.
/// For a message that says what to write in place of an `:id` that is no step ID.
pub fn nearest_step_id(text: &str) -> String {
    normalize_step_id(text).unwrap_or_else(|| "step".to_string())
}

/// The prefix of the id given to a step with no name: its kind.
pub fn step_prefix(expr: &Expr) -> &'static str {
    match expr {
        Expr::Call(_) => "call",
        Expr::Split(_) => "split",
        Expr::Loop(_) => "while",
        _ => "expr",
    }
}

/// Whether `e` is the `let` that futures are written as: one futures group, and the map of
/// its results.
pub fn is_futures_let(e: &Expr) -> bool {
    let Expr::Let { bindings, body } = e else {
        return false;
    };
    let [group] = bindings.as_slice() else {
        return false;
    };
    let (Expr::Parallel { branches }, Expr::Map(entries)) = (&group.value.node, &body.node) else {
        return false;
    };
    group
        .pattern
        .single_name()
        .is_some_and(|n| n.starts_with(crate::parse::FUTURES_PREFIX))
        && entries.len() == branches.len()
        && entries.iter().zip(branches).all(|((k, v), b)| {
            matches!(&k.node, MapKey::Keyword(k) if *k == b.name.node)
                && matches!(&v.node, Expr::PureCall { op: PureOp::Deref, args }
                    if matches!(args.as_slice(), [a] if matches!(&a.node, Expr::KeywordLookup { key, .. } if *key == b.name.node)))
        })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parse::parse_workflow;

    const SRC: &str = r#"(ns t (:require [runtara.core :as wf] [store :as store]))
(defn run [data]
  (let [order (store/get-order {:id (:id data)})
        total (+ 1 (:total order))
        again (store/get-order {:id 2} {:id "order"})]
    (if (> total 10)
      (wf/log :info "big")
      (store/reserve {:sku "a"}))))"#;

    fn text(span: Span) -> &'static str {
        &SRC[span.start..span.end]
    }

    #[test]
    fn ids_come_from_names_and_explicit_ids_and_are_unique() {
        let wf = parse_workflow(SRC).unwrap();
        let ids = NodeIdMap::build(&wf);
        let mut steps: Vec<&str> = ids.expr_node_ids.values().map(String::as_str).collect();
        steps.sort_unstable();
        // The second step asks for the id `order`, which the first already has. Constructs with
        // no name are numbered in source order, whatever their kind.
        assert_eq!(steps, ["call-2", "call-3", "if-1", "order", "order-2"]);
        assert_eq!(ids.pure_binding_order, ["total"]);
        assert!(ids.pure_binding_ids.contains("total"));
    }

    #[test]
    fn names_are_made_into_step_ids() {
        let wf = parse_workflow(
            r#"(ns t (:require [store :as store]))
(defn run [data]
  (let [order_total (store/get-order {:id 1})
        valid? (store/get-order {:id 2})
        Order-Total (store/get-order {:id 3})]
    (store/reserve {:sku "a"})))"#,
        )
        .unwrap();
        let mut steps: Vec<(String, bool)> = step_ids(&wf)
            .into_values()
            .map(|s| (s.id, s.named))
            .collect();
        steps.sort_unstable();
        let expected = [
            ("call-1", false),
            ("order-total", true),
            ("order-total-2", true),
            ("valid", true),
        ];
        let expected: Vec<(String, bool)> = expected
            .iter()
            .map(|(id, named)| (id.to_string(), *named))
            .collect();
        assert_eq!(steps, expected);
    }

    #[test]
    fn only_steps_are_among_the_step_ids() {
        let wf = parse_workflow(SRC).unwrap();
        let mut steps: Vec<String> = step_ids(&wf).into_values().map(|s| s.id).collect();
        steps.sort_unstable();
        // The `if` has an id, and is no step.
        assert_eq!(steps, ["call-2", "call-3", "order", "order-2"]);
    }

    #[test]
    fn a_fail_has_an_id_and_moves_no_other_construct_s_number() {
        let with = parse_workflow(
            r#"(ns demo (:require [runtara.core :as wf]))
(defn run [data]
  (if (:bad data)
    (fail {:code "BAD"})
    (if (:worse data) (fail {:code "WORSE"}) (wf/log :info "fine"))))"#,
        )
        .unwrap();
        let ids = NodeIdMap::build(&with);
        let mut all: Vec<&str> = ids.expr_node_ids.values().map(String::as_str).collect();
        all.sort_unstable();
        // The call is the third construct with or without the two `fail`s before it.
        assert_eq!(all, ["call-3", "fail-1", "fail-2", "if-1", "if-2"]);
        let span = ids.span("fail-2").unwrap();
        assert_eq!(span.end - span.start, r#"(fail {:code "WORSE"})"#.len());
    }

    #[test]
    fn a_step_inside_a_value_is_named_after_the_constructs_that_stand_alone() {
        let wf = parse_workflow(
            r#"(ns demo (:require [runtara.core :as wf] [store :as store]))
(defn run [data]
  (let [made {:id (wf/random-uuid) :parts [(store/get-order {:id 1})]}]
    (store/reserve {:sku (:id made)})))"#,
        )
        .unwrap();
        let ids = NodeIdMap::build(&wf);
        let mut steps: Vec<String> = step_ids(&wf).into_values().map(|s| s.id).collect();
        steps.sort_unstable();
        // The call that stands alone keeps the number it had before values were looked
        // into; the two inside the map come after it, in the order written.
        assert_eq!(steps, ["call-1", "call-2", "call-3"]);
        let at = |id: &str| {
            let span = ids.span(id).unwrap();
            (span.line, span.col)
        };
        assert_eq!(at("call-1").0, 4);
        assert_eq!(at("call-2").0, 3);
        assert_eq!(at("call-3").0, 3);
        assert!(at("call-2").1 < at("call-3").1);
    }

    #[test]
    fn building_twice_gives_the_same_ids() {
        let wf = parse_workflow(SRC).unwrap();
        let ids = |m: NodeIdMap| {
            let mut all: Vec<String> = m.expr_node_ids.into_values().collect();
            all.sort_unstable();
            all
        };
        assert_eq!(ids(NodeIdMap::build(&wf)), ids(NodeIdMap::build(&wf)));
    }

    #[test]
    fn each_id_knows_where_its_construct_is() {
        let wf = parse_workflow(SRC).unwrap();
        let ids = NodeIdMap::build(&wf);
        assert_eq!(
            text(ids.span("order").unwrap()),
            "(store/get-order {:id (:id data)})"
        );
        assert!(text(ids.span("if-1").unwrap()).starts_with("(if (> total 10)"));
        assert_eq!(text(ids.span("call-2").unwrap()), "(wf/log :info \"big\")");
        assert!(ids.span("total").is_some());
        assert_eq!(ids.span("missing"), None);
        // The workflow's own two ids: its parameters, and its output when it ends in a pure
        // expression. This one ends in a step.
        assert_eq!(text(ids.span("start").unwrap()), "[data]");
        assert_eq!(ids.span("finish"), None);
        let pure_end = parse_workflow("(ns t) (defn run [data] {:id (:id data)})").unwrap();
        let span = NodeIdMap::build(&pure_end).span("finish").unwrap();
        assert_eq!((span.start, span.end), (24, 40));
    }

    #[test]
    fn a_futures_let_is_recognised() {
        let src = r#"(ns t (:require [runtara.core :as wf] [store :as store]))
(defn run [data]
  (let [a (future (store/get-order {:id 1}))
        b (future (store/get-order {:id 2}))]
    {:a @a :b @b}))"#;
        let wf = parse_workflow(src).unwrap();
        fn find(e: &Expr) -> bool {
            match e {
                Expr::Let { bindings, body } => {
                    is_futures_let(e)
                        || bindings.iter().any(|b| find(&b.value.node))
                        || find(&body.node)
                }
                _ => false,
            }
        }
        assert!(find(&wf.body.node), "{:#?}", wf.body.node);
        let plain = parse_workflow(SRC).unwrap();
        assert!(!find(&plain.body.node));
    }

    #[test]
    fn pure_loop_and_default_fails_and_effectful_split_collections_get_ids() {
        let wf = parse_workflow(
            r#"(ns t (:require [store :as store]))
(defn run [data]
  (let [{:keys [x] :or {x (fail "missing")}} data
        y (loop [i 0] (if (= i 0) (fail "zero") i))]
    (mapv (fn [item] (store/reserve {:sku item})) (store/get-order {:id x}))))"#,
        )
        .unwrap();
        let ids = NodeIdMap::build(&wf);
        let mut expr_ids: Vec<&str> = ids.expr_node_ids.values().map(String::as_str).collect();
        expr_ids.sort_unstable();
        assert!(expr_ids.contains(&"fail-1"), "{expr_ids:?}");
        assert!(expr_ids.contains(&"fail-2"), "{expr_ids:?}");
        assert!(
            !expr_ids.iter().any(|id| id.starts_with("if-")),
            "pure loop `if` must not allocate a canvas `if` id: {expr_ids:?}"
        );
        let steps: Vec<String> = step_ids(&wf).into_values().map(|s| s.id).collect();
        assert_eq!(
            steps.len(),
            3,
            "split, body call, and collection call: {steps:?}"
        );
    }

    #[test]
    fn explicit_step_id_is_not_renamed_by_enclosing_non_step_container() {
        let wf = parse_workflow(
            r#"(ns workflow.repro-id
  (:require [runtara.core :as wf]))
(defn run [data]
  (let [summary (try
                  (fn [] (wf/log :info "done" {:id "summary"}))
                  (fn [err] {:ok false}))]
    {:summary summary}))"#,
        )
        .unwrap();
        let ids = NodeIdMap::build(&wf);
        let steps: Vec<String> = step_ids(&wf).into_values().map(|s| s.id).collect();
        assert_eq!(steps, ["summary"]);
        let mut all: Vec<&str> = ids.expr_node_ids.values().map(String::as_str).collect();
        all.sort_unstable();
        assert_eq!(all, ["summary", "summary-2"]);
        assert!(ids.is_named("summary"));
        assert!(ids.is_named("summary-2"));
    }

    #[test]
    fn fail_inside_try_expands_without_becoming_a_runtime_step() {
        let wf = parse_workflow(
            r#"(ns workflow.repro-fail
  (:require [runtara.core :as wf]))
(defn run [data]
  (let [a (try
            (fn [] (fail {:category :permanent :code "E" :message "boom"}))
            (fn [err] {:failed true}))]
    {:a a}))"#,
        )
        .unwrap();
        let ids = NodeIdMap::build(&wf);
        assert!(
            ids.pure_binding_ids.is_empty(),
            "{:?}",
            ids.pure_binding_ids
        );
        let mut all: Vec<&str> = ids.expr_node_ids.values().map(String::as_str).collect();
        all.sort_unstable();
        assert_eq!(all, ["a", "fail-1"]);
        assert!(step_ids(&wf).is_empty());
    }

    #[test]
    fn named_fail_binding_keeps_binding_name_and_marks_named() {
        let wf = parse_workflow(
            r#"(ns workflow.named-fail)
(defn run [data]
  (let [stop (fail {:category :permanent :code "E" :message "boom"})]
    stop))"#,
        )
        .unwrap();
        let ids = NodeIdMap::build(&wf);
        let all: Vec<&str> = ids.expr_node_ids.values().map(String::as_str).collect();
        assert_eq!(all, ["stop"]);
        assert!(ids.is_named("stop"));
        assert!(step_ids(&wf).is_empty());
    }

    #[test]
    fn expand_pure_control_flow_projects_try_and_mapv_over_failing_helper() {
        let wf = parse_workflow(
            r#"(ns workflow.helper-fail)
(defn- priority? [doc] (> (:total doc) 200))
(defn- check-doc [doc]
  (when (empty? (:lines doc))
    (fail {:category :permanent :code "EMPTY" :message "empty"}))
  doc)
(defn run [data]
  (let [results (mapv (fn [doc]
                        (try
                          (fn [] (assoc (check-doc doc) :lane (if (priority? doc) "p" "s")))
                          (fn [err] {:lane (if (priority? doc) "p" "s") :err err})))
                      (:docs data))]
    {:results results}))"#,
        )
        .unwrap();
        assert!(!wf.helpers[0].can_fail());
        assert!(wf.helpers[1].can_fail());

        let default_ids = NodeIdMap::build(&wf);
        assert!(default_ids.pure_binding_ids.contains("results"));

        let expanded = NodeIdMap::build_with_options(
            &wf,
            NodeIdOptions {
                expand_pure_control_flow: true,
            },
        );
        assert!(!expanded.pure_binding_ids.contains("results"));
        let mut all: Vec<&str> = expanded
            .expr_node_ids
            .values()
            .map(String::as_str)
            .collect();
        all.sort_unstable();
        assert_eq!(all, ["results", "try-1"]);
        assert!(step_ids(&wf).is_empty());
    }
}
