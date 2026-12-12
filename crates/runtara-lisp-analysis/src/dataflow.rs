// Copyright (C) 2025 SyncMyOrders Sp. z o.o.
// SPDX-License-Identifier: AGPL-3.0-or-later
//! Static lexical-scope data-flow analyzer for Runtara Lisp.
//!
//! Computes producer→consumer dependencies (`DataFlowRead`, `DataFlowEdge`) aligned
//! 1:1 with `FlowNode.id`s emitted by the canvas, including:
//! - `(defn run [data ctx])` destructuring -> `"start"` (`WorkflowInput`)
//! - `(let [...])` sequential lexical binding, destructuring, and shadowing
//! - future attribution: `@name` reads the branch of its futures group
//! - Container scope variables (`split` item/index, `loop` bindings, `try` err)
//! - `(defn- ...)` helper call attribution (`calls_helpers`) and argument read tracking
//! - Transitive bridging (`"x → y"`) when pure `Binding` chips are collapsed
//! - State a run keeps across its steps, where the embedder has one: a read of it
//!   depends on each write that may come before ([`StateEffects`])

use std::collections::{BTreeMap, BTreeSet, HashMap};

use serde::{Deserialize, Serialize};

use runtara_lisp::ast::*;
use runtara_lisp::node_ids::{NodeIdMap, step_prefix};
use runtara_lisp::span::Spanned;

/// Category of a static data-flow dependency.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[cfg_attr(feature = "json-schema", derive(schemars::JsonSchema))]
#[cfg_attr(feature = "utoipa", derive(utoipa::ToSchema))]
#[serde(rename_all = "camelCase")]
pub enum DataFlowKind {
    /// Lexical binding from an upstream `let` step, pure binding chip, or future.
    Binding,
    /// Workflow input parameter (`data`, `variables`, `run`, or destructured input keys).
    WorkflowInput,
    /// Container-scoped variable (`split` item/index, `loop` bindings, `try` error, a function's parameters).
    ScopeVar,
    /// A key of the state a run keeps across its steps, from a step that writes it to one
    /// that reads the state ([`StateEffects`]).
    State,
}

/// What an effect call does to the state a run keeps across its steps.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum StateAccess {
    /// The call writes these keys of the state.
    Writes(Vec<String>),
    /// The call reads the state, all of it.
    Reads,
}

/// The effects of an embedder that keep state across a run's steps. The language has no such
/// state: an embedder with one says which of its effects write it and which read it, and the
/// analysis draws a [`DataFlowKind::State`] read from every write that may come before a read.
pub trait StateEffects {
    /// What `call` does to the state, if anything.
    fn state_access(&self, call: &EffectCallExpr) -> Option<StateAccess>;
}

/// For each key of the state, the steps whose write of it may be the last one so far.
type StateWriters = BTreeMap<String, Vec<String>>;

/// Every writer of `from` joins `into`'s writers of the same key.
fn join_writers(into: &mut StateWriters, from: &StateWriters) {
    for (key, writers) in from {
        let entry = into.entry(key.clone()).or_default();
        for w in writers {
            if !entry.contains(w) {
                entry.push(w.clone());
            }
        }
    }
}

/// One upstream variable/field read recorded on a `FlowNode`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[cfg_attr(feature = "json-schema", derive(schemars::JsonSchema))]
#[cfg_attr(feature = "utoipa", derive(utoipa::ToSchema))]
#[serde(rename_all = "camelCase")]
pub struct DataFlowRead {
    pub binding: String,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub path: Vec<String>,
    pub producer_node_id: String,
    pub kind: DataFlowKind,
}

/// Directed producer->consumer data-flow edge for canvas overlay rendering.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[cfg_attr(feature = "json-schema", derive(schemars::JsonSchema))]
#[cfg_attr(feature = "utoipa", derive(utoipa::ToSchema))]
#[serde(rename_all = "camelCase")]
pub struct DataFlowEdge {
    pub id: String,
    pub from_node_id: String,
    pub to_node_id: String,
    pub binding: String,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub paths: Vec<Vec<String>>,
    pub kind: DataFlowKind,
    /// True when bridged across one or more hidden pure `Binding` chips (`includePureBindings = false`).
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub transitive: bool,
}

/// Complete static data-flow analysis result for a [`LispWorkflow`].
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
#[cfg_attr(feature = "json-schema", derive(schemars::JsonSchema))]
#[cfg_attr(feature = "utoipa", derive(utoipa::ToSchema))]
#[serde(rename_all = "camelCase")]
pub struct DataFlowAnalysis {
    pub reads_by_node: BTreeMap<String, Vec<DataFlowRead>>,
    /// Per-slot pure return reads keyed by `container_node_id -> slot -> reads`.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub slot_reads_by_node: BTreeMap<String, BTreeMap<String, Vec<DataFlowRead>>>,
    pub writes_by_node: BTreeMap<String, Vec<String>>,
    pub calls_helpers_by_node: BTreeMap<String, Vec<String>>,
    pub edges: Vec<DataFlowEdge>,
    pub pure_binding_nodes: BTreeSet<String>,
}

/// Analyze lexical-scope, container-scope, parallel-branch, and helper data-flow in `wf`.
pub fn analyze_dataflow(wf: &LispWorkflow) -> DataFlowAnalysis {
    let ids = NodeIdMap::build(wf);
    analyze_dataflow_with_ids(wf, &ids)
}

pub fn analyze_dataflow_with_ids(wf: &LispWorkflow, ids: &NodeIdMap) -> DataFlowAnalysis {
    analyze(wf, ids, None)
}

/// [`analyze_dataflow_with_ids`], with the state `state` says the embedder's effects keep:
/// a read of it depends on each write of it that may come before.
pub fn analyze_dataflow_with_state(
    wf: &LispWorkflow,
    ids: &NodeIdMap,
    state: &dyn StateEffects,
) -> DataFlowAnalysis {
    analyze(wf, ids, Some(state))
}

fn analyze(
    wf: &LispWorkflow,
    ids: &NodeIdMap,
    state: Option<&dyn StateEffects>,
) -> DataFlowAnalysis {
    let mut analyzer = Analyzer {
        ids,
        reads_by_node: BTreeMap::new(),
        slot_reads_by_node: BTreeMap::new(),
        writes_by_node: BTreeMap::new(),
        calls_helpers_by_node: BTreeMap::new(),
        pure_binding_nodes: ids.pure_binding_ids.clone(),
        state,
        state_writers: StateWriters::new(),
    };

    let mut scope: HashMap<String, Producer> = HashMap::new();
    let mut start_writes = Vec::new();

    match &wf.run_params.data {
        DataParam::Wildcard => {}
        DataParam::Ident(name) => {
            if name != "_" {
                scope.insert(
                    name.clone(),
                    Producer::node("start", DataFlowKind::WorkflowInput),
                );
                start_writes.push(name.clone());
            }
        }
        DataParam::Destructured { keys, defaults } => {
            for def in defaults.values() {
                analyzer.collect_pure_reads(&def.node, ReadTarget::Node("start"), &scope);
            }
            for k in keys {
                scope.insert(
                    k.clone(),
                    Producer::node("start", DataFlowKind::WorkflowInput),
                );
                start_writes.push(k.clone());
            }
        }
    }
    if let Some(ctx_param) = &wf.run_params.ctx {
        match ctx_param {
            CtxParam::Ident(name) => {
                if name != "_" {
                    scope.insert(
                        name.clone(),
                        Producer::node("start", DataFlowKind::WorkflowInput),
                    );
                    start_writes.push(name.clone());
                }
            }
            CtxParam::Destructured(keys) => {
                for k in keys {
                    scope.insert(
                        k.clone(),
                        Producer::node("start", DataFlowKind::WorkflowInput),
                    );
                    start_writes.push(k.clone());
                }
            }
        }
    }
    if !start_writes.is_empty() {
        analyzer
            .writes_by_node
            .insert("start".to_string(), start_writes);
    }

    analyzer.walk_expr(&wf.body.node, &mut scope, Some(ReadTarget::Node("finish")));

    let edges = build_direct_edges(&analyzer.reads_by_node);
    DataFlowAnalysis {
        reads_by_node: analyzer.reads_by_node,
        slot_reads_by_node: analyzer.slot_reads_by_node,
        writes_by_node: analyzer.writes_by_node,
        calls_helpers_by_node: analyzer.calls_helpers_by_node,
        edges,
        pure_binding_nodes: analyzer.pure_binding_nodes,
    }
}

/// Project `DataFlowEdge`s for the canvas, bridging across hidden pure `Binding` chips when
/// `include_pure_bindings == false`.
pub fn project_dataflow_edges(
    analysis: &DataFlowAnalysis,
    include_pure_bindings: bool,
) -> Vec<DataFlowEdge> {
    if include_pure_bindings {
        return analysis.edges.clone();
    }

    let hidden = &analysis.pure_binding_nodes;
    // Resolve every hidden pure binding node to its visible root producers (in topological order,
    // using fixed-point iteration in case BTreeMap iteration order differs from lexical order).
    // Map: hidden_node_id -> Vec<(root_visible_node_id, chain_string, root_kind)>
    let mut resolved: HashMap<String, Vec<(String, String, DataFlowKind)>> = HashMap::new();
    let max_iters = hidden.len().saturating_add(1);
    for _ in 0..max_iters {
        let mut changed = false;
        for h_id in hidden {
            let mut next_entries: Vec<(String, String, DataFlowKind)> = Vec::new();
            if let Some(reads) = analysis.reads_by_node.get(h_id) {
                for r in reads {
                    if !hidden.contains(&r.producer_node_id) {
                        let entry = (r.producer_node_id.clone(), r.binding.clone(), r.kind);
                        if !next_entries.contains(&entry) {
                            next_entries.push(entry);
                        }
                    } else if let Some(up) = resolved.get(&r.producer_node_id) {
                        for (root_id, chain, kind) in up {
                            let bridged = format!("{chain} → {}", r.binding);
                            let entry = (root_id.clone(), bridged, *kind);
                            if !next_entries.contains(&entry) {
                                next_entries.push(entry);
                            }
                        }
                    }
                }
            }
            if resolved.get(h_id) != Some(&next_entries) {
                resolved.insert(h_id.clone(), next_entries);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    let mut aggregated: Vec<AggregatedEdge> = Vec::new();
    let mut index_map: HashMap<EdgeKey, usize> = HashMap::new();

    for (to_node_id, reads) in &analysis.reads_by_node {
        if hidden.contains(to_node_id) {
            continue;
        }
        for r in reads {
            if !hidden.contains(&r.producer_node_id) {
                if r.producer_node_id == *to_node_id {
                    continue;
                }
                push_aggregated_edge(
                    &mut aggregated,
                    &mut index_map,
                    r.producer_node_id.clone(),
                    to_node_id.clone(),
                    r.binding.clone(),
                    r.kind,
                    false,
                    &r.path,
                );
            } else if let Some(roots) = resolved.get(&r.producer_node_id) {
                for (root_id, chain, root_kind) in roots {
                    if root_id == to_node_id {
                        continue;
                    }
                    let bridged_binding = format!("{chain} → {}", r.binding);
                    push_aggregated_edge(
                        &mut aggregated,
                        &mut index_map,
                        root_id.clone(),
                        to_node_id.clone(),
                        bridged_binding,
                        *root_kind,
                        true,
                        &r.path,
                    );
                }
            }
        }
    }

    finalize_edges(aggregated)
}

type EdgeKey = (String, String, String, DataFlowKind, bool);
type AggregatedEdge = (EdgeKey, Vec<Vec<String>>);

#[allow(clippy::too_many_arguments)]
fn push_aggregated_edge(
    aggregated: &mut Vec<AggregatedEdge>,
    index_map: &mut HashMap<EdgeKey, usize>,
    from_node_id: String,
    to_node_id: String,
    binding: String,
    kind: DataFlowKind,
    transitive: bool,
    path: &[String],
) {
    let key = (from_node_id, to_node_id, binding, kind, transitive);
    let idx = if let Some(&existing) = index_map.get(&key) {
        existing
    } else {
        let i = aggregated.len();
        index_map.insert(key.clone(), i);
        aggregated.push((key, Vec::new()));
        i
    };
    if !path.is_empty() {
        let paths = &mut aggregated[idx].1;
        if !paths.iter().any(|p| p.as_slice() == path) {
            paths.push(path.to_vec());
        }
    }
}

fn finalize_edges(aggregated: Vec<AggregatedEdge>) -> Vec<DataFlowEdge> {
    aggregated
        .into_iter()
        .enumerate()
        .map(
            |(idx, ((from_node_id, to_node_id, binding, kind, transitive), paths))| DataFlowEdge {
                id: format!("df:{idx}:{from_node_id}->{to_node_id}"),
                from_node_id,
                to_node_id,
                binding,
                paths,
                kind,
                transitive,
            },
        )
        .collect()
}

fn build_direct_edges(reads_by_node: &BTreeMap<String, Vec<DataFlowRead>>) -> Vec<DataFlowEdge> {
    let mut aggregated: Vec<AggregatedEdge> = Vec::new();
    let mut index_map: HashMap<EdgeKey, usize> = HashMap::new();

    for (to_node_id, reads) in reads_by_node {
        for r in reads {
            if r.producer_node_id == *to_node_id {
                continue;
            }
            push_aggregated_edge(
                &mut aggregated,
                &mut index_map,
                r.producer_node_id.clone(),
                to_node_id.clone(),
                r.binding.clone(),
                r.kind,
                false,
                &r.path,
            );
        }
    }

    finalize_edges(aggregated)
}

#[derive(Debug, Clone)]
enum Producer {
    Node {
        node_id: String,
        kind: DataFlowKind,
        parallel_branches: BTreeMap<String, String>,
    },
    LambdaLocal,
}

impl Producer {
    fn node(node_id: impl Into<String>, kind: DataFlowKind) -> Self {
        Self::Node {
            node_id: node_id.into(),
            kind,
            parallel_branches: BTreeMap::new(),
        }
    }
}

#[derive(Debug, Clone, Default)]
struct ExprOutcome {
    terminal_node_id: Option<String>,
    parallel_branches: BTreeMap<String, String>,
}

#[derive(Debug, Clone, Copy)]
enum ReadTarget<'a> {
    Node(&'a str),
    Slot { container: &'a str, slot: &'a str },
}

impl<'a> ReadTarget<'a> {
    fn node_id(self) -> &'a str {
        match self {
            Self::Node(id) | Self::Slot { container: id, .. } => id,
        }
    }
}

struct Analyzer<'a> {
    ids: &'a NodeIdMap,
    reads_by_node: BTreeMap<String, Vec<DataFlowRead>>,
    slot_reads_by_node: BTreeMap<String, BTreeMap<String, Vec<DataFlowRead>>>,
    writes_by_node: BTreeMap<String, Vec<String>>,
    calls_helpers_by_node: BTreeMap<String, Vec<String>>,
    pure_binding_nodes: BTreeSet<String>,
    state: Option<&'a dyn StateEffects>,
    /// The state's writers where the walk is: a branch starts from its entry's, and the
    /// writers after a choice are those of every way through it.
    state_writers: StateWriters,
}

impl<'a> Analyzer<'a> {
    fn is_expanded(&self, expr: &Expr) -> bool {
        if self.ids.options().expand_pure_control_flow {
            expr.has_expandable_control_flow()
        } else {
            expr.has_flow_nodes()
        }
    }
    /// What `call` (the step `step_id`) reads of the state, and then writes.
    fn apply_state_access(&mut self, call: &EffectCallExpr, step_id: &str) {
        let Some(access) = self.state.and_then(|s| s.state_access(call)) else {
            return;
        };
        match access {
            StateAccess::Reads => {
                let writers = self.state_writers.clone();
                for (key, ws) in writers {
                    for w in ws {
                        self.record_read(
                            step_id,
                            DataFlowRead {
                                binding: key.clone(),
                                path: Vec::new(),
                                producer_node_id: w,
                                kind: DataFlowKind::State,
                            },
                        );
                    }
                }
            }
            StateAccess::Writes(keys) => {
                for key in keys {
                    self.record_write(step_id, &key);
                    self.state_writers.insert(key, vec![step_id.to_string()]);
                }
            }
        }
    }

    /// Walk each of `ways`, each in its own copy of `scope` and from the state's writers
    /// here, attributing pure return expressions to `(container_id, slot)`. The writers after
    /// are those of every way, and the entry's too when `may_skip` (no way need be taken).
    fn walk_ways(
        &mut self,
        ways: &[(String, &Expr)],
        scope: &HashMap<String, Producer>,
        container_id: &str,
        may_skip: bool,
    ) {
        let entry = self.state_writers.clone();
        let mut after = if may_skip {
            entry.clone()
        } else {
            StateWriters::new()
        };
        for (slot, way) in ways {
            self.state_writers = entry.clone();
            let mut way_scope = scope.clone();
            self.walk_expr(
                way,
                &mut way_scope,
                Some(ReadTarget::Slot {
                    container: container_id,
                    slot: slot.as_str(),
                }),
            );
            join_writers(&mut after, &self.state_writers);
        }
        self.state_writers = after;
    }

    /// Walk a body that may run any number of times (a loop's, a mapping form's, a function's
    /// given to a call): it sees the writes of its own later runs, and may not run at all.
    fn walk_repeated(&mut self, body: &Expr, walk: impl FnOnce(&mut Self)) {
        let entry = self.state_writers.clone();
        let mut seeded = entry.clone();
        self.state_writes_in(body, &mut seeded);
        self.state_writers = seeded;
        walk(self);
        let mut after = entry;
        join_writers(&mut after, &self.state_writers);
        self.state_writers = after;
    }

    /// Every write of the state in `expr`, by key, as `apply_state_access` records it.
    fn state_writes_in(&self, expr: &Expr, out: &mut StateWriters) {
        if let Expr::Call(call) = expr
            && let Some(StateAccess::Writes(keys)) = self.state.and_then(|s| s.state_access(call))
        {
            let step_id = self
                .ids
                .expr_node_ids
                .get(&(expr as *const Expr))
                .cloned()
                .unwrap_or_else(|| step_prefix(expr).to_string());
            let mut writes = StateWriters::new();
            for key in keys {
                writes.insert(key, vec![step_id.clone()]);
            }
            join_writers(out, &writes);
        }
        for_each_child(expr, &mut |child| self.state_writes_in(child, out));
    }

    fn record_target_read(&mut self, target: ReadTarget<'_>, read: DataFlowRead) {
        match target {
            ReadTarget::Node(node_id) => self.record_read(node_id, read),
            ReadTarget::Slot { container, slot } => {
                let slot_entry = self
                    .slot_reads_by_node
                    .entry(container.to_string())
                    .or_default()
                    .entry(slot.to_string())
                    .or_default();
                if !slot_entry.contains(&read) {
                    slot_entry.push(read.clone());
                }
                if read.producer_node_id != container {
                    self.record_read(container, read);
                }
            }
        }
    }

    fn record_read(&mut self, consumer_node_id: &str, read: DataFlowRead) {
        let entry = self
            .reads_by_node
            .entry(consumer_node_id.to_string())
            .or_default();
        if !entry.contains(&read) {
            entry.push(read);
        }
    }

    fn record_write(&mut self, producer_node_id: &str, name: &str) {
        if name.is_empty() || name == "_" {
            return;
        }
        let entry = self
            .writes_by_node
            .entry(producer_node_id.to_string())
            .or_default();
        if !entry.iter().any(|w| w == name) {
            entry.push(name.to_string());
        }
    }

    fn record_helper_call(&mut self, caller_node_id: &str, helper_name: &str) {
        let entry = self
            .calls_helpers_by_node
            .entry(caller_node_id.to_string())
            .or_default();
        if !entry.iter().any(|h| h == helper_name) {
            entry.push(helper_name.to_string());
        }
    }

    fn walk_expr(
        &mut self,
        expr: &Expr,
        scope: &mut HashMap<String, Producer>,
        tail_target: Option<ReadTarget<'_>>,
    ) -> ExprOutcome {
        match expr {
            Expr::Let { bindings, body } => {
                let mut child_scope = scope.clone();
                let mut last_outcome = ExprOutcome::default();
                for b in bindings {
                    if let Some(node_id) = self.ids.let_binding_ids.get(&(b as *const LetBinding)) {
                        let node_id = node_id.clone();
                        self.collect_pure_reads(
                            &b.value.node,
                            ReadTarget::Node(&node_id),
                            &child_scope,
                        );
                        for def in b.pattern.default_exprs() {
                            self.collect_pure_reads(
                                &def.node,
                                ReadTarget::Node(&node_id),
                                &child_scope,
                            );
                        }
                        for name in b.pattern.bound_names() {
                            self.record_write(&node_id, name);
                            child_scope.insert(
                                name.to_string(),
                                Producer::node(node_id.clone(), DataFlowKind::Binding),
                            );
                        }
                        last_outcome = ExprOutcome {
                            terminal_node_id: Some(node_id),
                            parallel_branches: BTreeMap::new(),
                        };
                    } else {
                        let outcome = self.walk_expr(&b.value.node, &mut child_scope, None);
                        if let Some(prod_id) = outcome.terminal_node_id.clone() {
                            for def in b.pattern.default_exprs() {
                                self.collect_pure_reads(
                                    &def.node,
                                    ReadTarget::Node(&prod_id),
                                    &child_scope,
                                );
                            }
                            if let (LetPattern::Keys { keys, .. }, Expr::Parallel { .. }) =
                                (&b.pattern, &b.value.node)
                            {
                                for k in keys {
                                    let target_id = outcome
                                        .parallel_branches
                                        .get(&k.node)
                                        .cloned()
                                        .unwrap_or_else(|| prod_id.clone());
                                    self.record_write(&target_id, &k.node);
                                    child_scope.insert(
                                        k.node.clone(),
                                        Producer::node(target_id, DataFlowKind::Binding),
                                    );
                                }
                            } else {
                                for name in b.pattern.bound_names() {
                                    self.record_write(&prod_id, name);
                                    child_scope.insert(
                                        name.to_string(),
                                        Producer::Node {
                                            node_id: prod_id.clone(),
                                            kind: DataFlowKind::Binding,
                                            parallel_branches: outcome.parallel_branches.clone(),
                                        },
                                    );
                                }
                            }
                        }
                        last_outcome = outcome;
                    }
                }
                let body_outcome = self.walk_expr(&body.node, &mut child_scope, tail_target);
                if body_outcome.terminal_node_id.is_some() {
                    body_outcome
                } else {
                    last_outcome
                }
            }
            // A `recur`'s arguments (a step among them) run before the next iteration.
            Expr::Recur(args) => {
                for a in args {
                    self.walk_expr(&a.node, scope, tail_target);
                }
                ExprOutcome::default()
            }
            Expr::Do(exprs) => {
                let mut last = ExprOutcome::default();
                for (i, e) in exprs.iter().enumerate() {
                    let is_last = i + 1 == exprs.len();
                    let out =
                        self.walk_expr(&e.node, scope, if is_last { tail_target } else { None });
                    if out.terminal_node_id.is_some() {
                        last = out;
                    }
                }
                last
            }
            Expr::Parallel { branches } => {
                let par_id = self
                    .ids
                    .expr_node_ids
                    .get(&(expr as *const Expr))
                    .cloned()
                    .unwrap_or_else(|| "parallel".to_string());
                let mut parallel_branches = BTreeMap::new();
                // Every branch runs, each from the writers before the group.
                let entry = self.state_writers.clone();
                let mut after = StateWriters::new();
                for br in branches {
                    self.state_writers = entry.clone();
                    let mut br_scope = scope.clone();
                    let br_slot = format!("branch:{}", br.name.node);
                    let br_out = self.walk_expr(
                        &br.value.node,
                        &mut br_scope,
                        Some(ReadTarget::Slot {
                            container: &par_id,
                            slot: &br_slot,
                        }),
                    );
                    join_writers(&mut after, &self.state_writers);
                    if let Some(term_id) = br_out.terminal_node_id {
                        parallel_branches.insert(br.name.node.clone(), term_id);
                    }
                }
                if !branches.is_empty() {
                    self.state_writers = after;
                }
                ExprOutcome {
                    terminal_node_id: Some(par_id),
                    parallel_branches,
                }
            }
            Expr::If {
                cond,
                then_branch,
                else_branch,
            } => {
                let if_id = self
                    .ids
                    .expr_node_ids
                    .get(&(expr as *const Expr))
                    .cloned()
                    .unwrap_or_else(|| "if".to_string());
                self.collect_pure_reads(&cond.node, ReadTarget::Node(&if_id), scope);
                let mut ways = vec![("then".to_string(), &then_branch.node)];
                if let Some(el) = else_branch {
                    ways.push(("else".to_string(), &el.node));
                }
                self.walk_ways(&ways, scope, &if_id, else_branch.is_none());
                ExprOutcome {
                    terminal_node_id: Some(if_id),
                    parallel_branches: BTreeMap::new(),
                }
            }
            Expr::Cond { arms, else_branch } => {
                let cond_id = self
                    .ids
                    .expr_node_ids
                    .get(&(expr as *const Expr))
                    .cloned()
                    .unwrap_or_else(|| "cond".to_string());
                for (test_expr, _) in arms {
                    self.collect_pure_reads(&test_expr.node, ReadTarget::Node(&cond_id), scope);
                }
                let mut ways: Vec<(String, &Expr)> = arms
                    .iter()
                    .enumerate()
                    .map(|(idx, (_, arm))| (format!("arm:{idx}"), &arm.node))
                    .collect();
                if let Some(el) = else_branch {
                    ways.push(("else".to_string(), &el.node));
                }
                self.walk_ways(&ways, scope, &cond_id, else_branch.is_none());
                ExprOutcome {
                    terminal_node_id: Some(cond_id),
                    parallel_branches: BTreeMap::new(),
                }
            }
            Expr::Case {
                scrutinee,
                arms,
                else_branch,
            } => {
                let case_id = self
                    .ids
                    .expr_node_ids
                    .get(&(expr as *const Expr))
                    .cloned()
                    .unwrap_or_else(|| "case".to_string());
                self.collect_pure_reads(&scrutinee.node, ReadTarget::Node(&case_id), scope);
                let mut ways: Vec<(String, &Expr)> = arms
                    .iter()
                    .enumerate()
                    .map(|(idx, (_, arm))| (format!("arm:{idx}"), &arm.node))
                    .collect();
                if let Some(el) = else_branch {
                    ways.push(("else".to_string(), &el.node));
                }
                self.walk_ways(&ways, scope, &case_id, else_branch.is_none());
                ExprOutcome {
                    terminal_node_id: Some(case_id),
                    parallel_branches: BTreeMap::new(),
                }
            }
            Expr::Try {
                body,
                error_var,
                catch_arms,
                else_branch,
            } => {
                let try_id = self
                    .ids
                    .expr_node_ids
                    .get(&(expr as *const Expr))
                    .cloned()
                    .unwrap_or_else(|| "try".to_string());
                let entry = self.state_writers.clone();
                let mut body_scope = scope.clone();
                self.walk_expr(
                    &body.node,
                    &mut body_scope,
                    Some(ReadTarget::Slot {
                        container: &try_id,
                        slot: "body",
                    }),
                );
                // A handler runs after any part of the body: what the body wrote may have
                // been written, or not.
                let after_body = std::mem::replace(&mut self.state_writers, entry);
                join_writers(&mut self.state_writers, &after_body);

                let mut catch_scope = scope.clone();
                if error_var.node != "_" {
                    catch_scope.insert(
                        error_var.node.clone(),
                        Producer::node(try_id.clone(), DataFlowKind::ScopeVar),
                    );
                    self.record_write(&try_id, &error_var.node);
                }
                for (cond_expr, _) in catch_arms {
                    self.collect_pure_reads(
                        &cond_expr.node,
                        ReadTarget::Node(&try_id),
                        &catch_scope,
                    );
                }
                let mut handlers: Vec<(String, &Expr)> = catch_arms
                    .iter()
                    .enumerate()
                    .map(|(idx, (_, handler))| (format!("catch:{idx}"), &handler.node))
                    .collect();
                if let Some(el) = else_branch {
                    handlers.push(("catch:else".to_string(), &el.node));
                }
                self.walk_ways(&handlers, &catch_scope, &try_id, false);
                // After the `try`: the body ran through, or a handler did.
                join_writers(&mut self.state_writers, &after_body);
                ExprOutcome {
                    terminal_node_id: Some(try_id),
                    parallel_branches: BTreeMap::new(),
                }
            }
            step if step.is_effect_step() => {
                let step_id = self
                    .ids
                    .expr_node_ids
                    .get(&(expr as *const Expr))
                    .cloned()
                    .unwrap_or_else(|| step_prefix(step).to_string());
                self.walk_effect_step(step, &step_id, scope);
                if let Some(target) = tail_target {
                    self.record_target_read(
                        target,
                        DataFlowRead {
                            binding: step_id.clone(),
                            path: Vec::new(),
                            producer_node_id: step_id.clone(),
                            kind: DataFlowKind::Binding,
                        },
                    );
                }
                ExprOutcome {
                    terminal_node_id: Some(step_id),
                    parallel_branches: BTreeMap::new(),
                }
            }
            Expr::PureCall {
                op: PureOp::Fail,
                args,
            } if self.ids.expr_node_ids.contains_key(&(expr as *const Expr)) => {
                let fail_id = self.ids.expr_node_ids[&(expr as *const Expr)].clone();
                for a in args {
                    if self.is_expanded(&a.node) {
                        let mut arg_scope = scope.clone();
                        self.walk_expr(&a.node, &mut arg_scope, Some(ReadTarget::Node(&fail_id)));
                    } else {
                        self.collect_pure_reads(&a.node, ReadTarget::Node(&fail_id), scope);
                    }
                }
                ExprOutcome {
                    terminal_node_id: Some(fail_id),
                    parallel_branches: BTreeMap::new(),
                }
            }
            Expr::Coll {
                params,
                body,
                collection,
                init,
                ..
            } if self.ids.expr_node_ids.contains_key(&(expr as *const Expr)) => {
                let split_id = self.ids.expr_node_ids[&(expr as *const Expr)].clone();
                if let Some(i) = init {
                    if self.is_expanded(&i.node) {
                        let mut init_scope = scope.clone();
                        self.walk_expr(&i.node, &mut init_scope, Some(ReadTarget::Node(&split_id)));
                    } else {
                        self.collect_pure_reads(&i.node, ReadTarget::Node(&split_id), scope);
                    }
                }
                if self.is_expanded(&collection.node) {
                    let mut coll_scope = scope.clone();
                    self.walk_expr(
                        &collection.node,
                        &mut coll_scope,
                        Some(ReadTarget::Node(&split_id)),
                    );
                } else {
                    self.collect_pure_reads(&collection.node, ReadTarget::Node(&split_id), scope);
                }
                let mut body_scope = scope.clone();
                for p in params.iter().filter(|p| p.node != "_") {
                    body_scope.insert(
                        p.node.clone(),
                        Producer::node(split_id.clone(), DataFlowKind::ScopeVar),
                    );
                    self.record_write(&split_id, &p.node);
                }
                self.walk_repeated(&body.node, |this| {
                    this.walk_expr(
                        &body.node,
                        &mut body_scope,
                        Some(ReadTarget::Slot {
                            container: &split_id,
                            slot: "body",
                        }),
                    );
                });
                ExprOutcome {
                    terminal_node_id: Some(split_id),
                    parallel_branches: BTreeMap::new(),
                }
            }
            Expr::Vector(items) | Expr::Set(items) if self.is_expanded(expr) => {
                let mut last = ExprOutcome::default();
                let mut pure_siblings = Vec::new();
                for item in items {
                    if self.is_expanded(&item.node) {
                        let out = self.walk_expr(&item.node, scope, tail_target);
                        if out.terminal_node_id.is_some() {
                            last = out;
                        }
                    } else {
                        pure_siblings.push(&item.node);
                    }
                }
                if let Some(target) = last
                    .terminal_node_id
                    .as_deref()
                    .map(ReadTarget::Node)
                    .or(tail_target)
                {
                    for sib in pure_siblings {
                        self.collect_pure_reads(sib, target, scope);
                    }
                }
                last
            }
            Expr::Map(entries) if self.is_expanded(expr) => {
                let mut last = ExprOutcome::default();
                let mut pure_siblings = Vec::new();
                for (_, val) in entries {
                    if self.is_expanded(&val.node) {
                        let out = self.walk_expr(&val.node, scope, tail_target);
                        if out.terminal_node_id.is_some() {
                            last = out;
                        }
                    } else {
                        pure_siblings.push(&val.node);
                    }
                }
                if let Some(target) = last
                    .terminal_node_id
                    .as_deref()
                    .map(ReadTarget::Node)
                    .or(tail_target)
                {
                    for sib in pure_siblings {
                        self.collect_pure_reads(sib, target, scope);
                    }
                }
                last
            }
            Expr::PureCall { args, .. } if self.is_expanded(expr) => {
                let mut last = ExprOutcome::default();
                let mut pure_siblings = Vec::new();
                for a in args {
                    if self.is_expanded(&a.node) {
                        let out = self.walk_expr(&a.node, scope, tail_target);
                        if out.terminal_node_id.is_some() {
                            last = out;
                        }
                    } else {
                        pure_siblings.push(&a.node);
                    }
                }
                if let Some(target) = last
                    .terminal_node_id
                    .as_deref()
                    .map(ReadTarget::Node)
                    .or(tail_target)
                {
                    for sib in pure_siblings {
                        self.collect_pure_reads(sib, target, scope);
                    }
                }
                last
            }
            Expr::HelperCall {
                name,
                args,
                inlined,
            } if self.is_expanded(expr) => {
                let mut last = ExprOutcome::default();
                let mut pure_siblings = Vec::new();
                for a in args {
                    if self.is_expanded(&a.node) {
                        let out = self.walk_expr(&a.node, scope, tail_target);
                        if out.terminal_node_id.is_some() {
                            last = out;
                        }
                    } else {
                        pure_siblings.push(&a.node);
                    }
                }
                if let Some(target) = last
                    .terminal_node_id
                    .as_deref()
                    .map(ReadTarget::Node)
                    .or(tail_target)
                {
                    self.record_helper_call(target.node_id(), name);
                    let mut nested = Vec::new();
                    collect_helper_calls_in_expr(&inlined.node, true, &mut nested);
                    for h_name in nested {
                        self.record_helper_call(target.node_id(), &h_name);
                    }
                    for sib in pure_siblings {
                        self.collect_pure_reads(sib, target, scope);
                    }
                }
                last
            }
            Expr::Coll {
                params,
                body,
                collection,
                init,
                ..
            } if self.is_expanded(expr) => {
                let mut last = ExprOutcome::default();
                let mut pure_siblings: Vec<&Expr> = Vec::new();
                if let Some(i) = init {
                    if self.is_expanded(&i.node) {
                        let out = self.walk_expr(&i.node, scope, tail_target);
                        if out.terminal_node_id.is_some() {
                            last = out;
                        }
                    } else {
                        pure_siblings.push(&i.node);
                    }
                }
                if self.is_expanded(&collection.node) {
                    let out = self.walk_expr(&collection.node, scope, tail_target);
                    if out.terminal_node_id.is_some() {
                        last = out;
                    }
                } else {
                    pure_siblings.push(&collection.node);
                }
                if let Some(target) = last
                    .terminal_node_id
                    .as_deref()
                    .map(ReadTarget::Node)
                    .or(tail_target)
                {
                    for sib in pure_siblings {
                        self.collect_pure_reads(sib, target, scope);
                    }
                    let mut inner = scope.clone();
                    for p in params.iter().filter(|p| p.node != "_") {
                        inner.insert(p.node.clone(), Producer::LambdaLocal);
                    }
                    self.collect_pure_reads(&body.node, target, &inner);
                }
                last
            }
            Expr::KeywordLookup {
                target, default, ..
            } if self.is_expanded(expr) => {
                let mut last = ExprOutcome::default();
                let mut pure_siblings = Vec::new();
                if self.is_expanded(&target.node) {
                    let out = self.walk_expr(&target.node, scope, tail_target);
                    if out.terminal_node_id.is_some() {
                        last = out;
                    }
                } else {
                    pure_siblings.push(&target.node);
                }
                if let Some(def) = default {
                    if self.is_expanded(&def.node) {
                        let out = self.walk_expr(&def.node, scope, tail_target);
                        if out.terminal_node_id.is_some() {
                            last = out;
                        }
                    } else {
                        pure_siblings.push(&def.node);
                    }
                }
                if let Some(target) = last
                    .terminal_node_id
                    .as_deref()
                    .map(ReadTarget::Node)
                    .or(tail_target)
                {
                    for sib in pure_siblings {
                        self.collect_pure_reads(sib, target, scope);
                    }
                }
                last
            }
            other => {
                if let Some(target) = tail_target {
                    self.collect_pure_reads(other, target, scope);
                }
                ExprOutcome::default()
            }
        }
    }

    fn walk_effect_step(&mut self, step: &Expr, step_id: &str, scope: &HashMap<String, Producer>) {
        match step {
            Expr::Call(call) => {
                let values = call
                    .args
                    .iter()
                    .map(|v| (None, v))
                    .chain(call.options.iter().map(|(k, v)| (Some(k.as_str()), v)));
                for (opt_key, value) in values {
                    match &value.node {
                        // A function given to the call: its parameters are the step's to
                        // bind, and its body is walked like any body.
                        Expr::Fn { params, body } => {
                            let mut body_scope = scope.clone();
                            for param in params.iter().filter(|p| p.node != "_") {
                                body_scope.insert(
                                    param.node.clone(),
                                    Producer::node(step_id.to_string(), DataFlowKind::ScopeVar),
                                );
                                self.record_write(step_id, &param.node);
                            }
                            let target = match opt_key {
                                Some(slot) => ReadTarget::Slot {
                                    container: step_id,
                                    slot,
                                },
                                None => ReadTarget::Node(step_id),
                            };
                            self.walk_repeated(&body.node, |this| {
                                this.walk_expr(&body.node, &mut body_scope, Some(target));
                            });
                        }
                        other if self.is_expanded(other) => {
                            let mut arg_scope = scope.clone();
                            self.walk_expr(other, &mut arg_scope, Some(ReadTarget::Node(step_id)));
                        }
                        other => {
                            self.collect_pure_reads(other, ReadTarget::Node(step_id), scope);
                        }
                    }
                }
                self.apply_state_access(call, step_id);
            }
            Expr::Split(s) => {
                if self.is_expanded(&s.collection.node) {
                    let mut coll_scope = scope.clone();
                    self.walk_expr(
                        &s.collection.node,
                        &mut coll_scope,
                        Some(ReadTarget::Node(step_id)),
                    );
                } else {
                    self.collect_pure_reads(&s.collection.node, ReadTarget::Node(step_id), scope);
                }
                if let Some(t) = &s.timeout_ms {
                    if self.is_expanded(&t.node) {
                        let mut t_scope = scope.clone();
                        self.walk_expr(&t.node, &mut t_scope, Some(ReadTarget::Node(step_id)));
                    } else {
                        self.collect_pure_reads(&t.node, ReadTarget::Node(step_id), scope);
                    }
                }
                let mut body_scope = scope.clone();
                if s.item_var.node != "_" {
                    body_scope.insert(
                        s.item_var.node.clone(),
                        Producer::node(step_id.to_string(), DataFlowKind::ScopeVar),
                    );
                    self.record_write(step_id, &s.item_var.node);
                }
                if let Some(idx) = &s.index_var
                    && idx.node != "_"
                {
                    body_scope.insert(
                        idx.node.clone(),
                        Producer::node(step_id.to_string(), DataFlowKind::ScopeVar),
                    );
                    self.record_write(step_id, &idx.node);
                }
                self.walk_repeated(&s.body.node, |this| {
                    this.walk_expr(
                        &s.body.node,
                        &mut body_scope,
                        Some(ReadTarget::Slot {
                            container: step_id,
                            slot: "body",
                        }),
                    );
                });
            }
            Expr::Loop(l) => {
                if let Some(t) = &l.timeout_ms {
                    if self.is_expanded(&t.node) {
                        let mut t_scope = scope.clone();
                        self.walk_expr(&t.node, &mut t_scope, Some(ReadTarget::Node(step_id)));
                    } else {
                        self.collect_pure_reads(&t.node, ReadTarget::Node(step_id), scope);
                    }
                }
                let mut loop_scope = scope.clone();
                for b in &l.bindings {
                    if self.is_expanded(&b.value.node) {
                        self.walk_expr(
                            &b.value.node,
                            &mut loop_scope,
                            Some(ReadTarget::Node(step_id)),
                        );
                    } else {
                        self.collect_pure_reads(
                            &b.value.node,
                            ReadTarget::Node(step_id),
                            &loop_scope,
                        );
                    }
                    for def in b.pattern.default_exprs() {
                        self.collect_pure_reads(&def.node, ReadTarget::Node(step_id), &loop_scope);
                    }
                    for name in b.pattern.bound_names() {
                        if name != "_" {
                            loop_scope.insert(
                                name.to_string(),
                                Producer::node(step_id.to_string(), DataFlowKind::ScopeVar),
                            );
                            self.record_write(step_id, name);
                        }
                    }
                }
                self.walk_repeated(&l.body.node, |this| {
                    this.walk_expr(
                        &l.body.node,
                        &mut loop_scope,
                        Some(ReadTarget::Slot {
                            container: step_id,
                            slot: "body",
                        }),
                    );
                });
            }
            _ => {}
        }
    }

    fn collect_pure_reads(
        &mut self,
        expr: &Expr,
        target: ReadTarget<'_>,
        scope: &HashMap<String, Producer>,
    ) {
        if let Some((path_expr, default_exprs)) = extract_static_path_chain(expr) {
            if let Some(Producer::Node {
                node_id,
                kind,
                parallel_branches,
            }) = scope.get(&path_expr.root)
            {
                let resolved_id = path_expr
                    .segments
                    .first()
                    .and_then(|seg| parallel_branches.get(seg))
                    .unwrap_or(node_id);
                self.record_target_read(
                    target,
                    DataFlowRead {
                        binding: path_expr.root,
                        path: path_expr.segments,
                        producer_node_id: resolved_id.clone(),
                        kind: *kind,
                    },
                );
            }
            for def in default_exprs {
                self.collect_pure_reads(def, target, scope);
            }
            return;
        }

        match expr {
            Expr::Nil
            | Expr::Bool(_)
            | Expr::Int(_)
            | Expr::BigInt(_)
            | Expr::Float(_)
            | Expr::Str(_)
            | Expr::Keyword(_) => {}
            Expr::Path(p) => {
                if let Some(Producer::Node {
                    node_id,
                    kind,
                    parallel_branches,
                }) = scope.get(&p.root)
                {
                    let resolved_id = p
                        .segments
                        .first()
                        .and_then(|seg| parallel_branches.get(seg))
                        .unwrap_or(node_id);
                    self.record_target_read(
                        target,
                        DataFlowRead {
                            binding: p.root.clone(),
                            path: p.segments.clone(),
                            producer_node_id: resolved_id.clone(),
                            kind: *kind,
                        },
                    );
                }
            }
            Expr::Vector(items) | Expr::Set(items) | Expr::Do(items) | Expr::Recur(items) => {
                for item in items {
                    self.collect_pure_reads(&item.node, target, scope);
                }
            }
            Expr::Map(entries) => {
                for (_, val) in entries {
                    self.collect_pure_reads(&val.node, target, scope);
                }
            }
            Expr::KeywordLookup {
                target: lookup_target,
                default,
                ..
            } => {
                self.collect_pure_reads(&lookup_target.node, target, scope);
                if let Some(def) = default {
                    self.collect_pure_reads(&def.node, target, scope);
                }
            }
            Expr::PureCall { args, .. } => {
                for a in args {
                    self.collect_pure_reads(&a.node, target, scope);
                }
            }
            Expr::HelperCall {
                name,
                args,
                inlined,
            } => {
                self.record_helper_call(target.node_id(), name);
                let mut nested = Vec::new();
                collect_helper_calls_in_expr(&inlined.node, true, &mut nested);
                for h_name in nested {
                    self.record_helper_call(target.node_id(), &h_name);
                }
                for a in args {
                    self.collect_pure_reads(&a.node, target, scope);
                }
            }
            Expr::Coll {
                params,
                body,
                collection,
                init,
                ..
            } => {
                if let Some(i) = init {
                    self.collect_pure_reads(&i.node, target, scope);
                }
                self.collect_pure_reads(&collection.node, target, scope);
                let mut inner = scope.clone();
                for p in params.iter().filter(|p| p.node != "_") {
                    inner.insert(p.node.clone(), Producer::LambdaLocal);
                }
                self.collect_pure_reads(&body.node, target, &inner);
            }
            Expr::Let { bindings, body } => {
                let mut inner = scope.clone();
                for b in bindings {
                    self.collect_pure_reads(&b.value.node, target, &inner);
                    for def in b.pattern.default_exprs() {
                        self.collect_pure_reads(&def.node, target, &inner);
                    }
                    for n in b.pattern.bound_names() {
                        inner.insert(n.to_string(), Producer::LambdaLocal);
                    }
                }
                self.collect_pure_reads(&body.node, target, &inner);
            }
            Expr::If {
                cond,
                then_branch,
                else_branch,
            } => {
                self.collect_pure_reads(&cond.node, target, scope);
                self.collect_pure_reads(&then_branch.node, target, scope);
                if let Some(el) = else_branch {
                    self.collect_pure_reads(&el.node, target, scope);
                }
            }
            Expr::Case {
                scrutinee,
                arms,
                else_branch,
            } => {
                self.collect_pure_reads(&scrutinee.node, target, scope);
                for (_, arm) in arms {
                    self.collect_pure_reads(&arm.node, target, scope);
                }
                if let Some(el) = else_branch {
                    self.collect_pure_reads(&el.node, target, scope);
                }
            }
            Expr::Cond { arms, else_branch } => {
                for (c, arm) in arms {
                    self.collect_pure_reads(&c.node, target, scope);
                    self.collect_pure_reads(&arm.node, target, scope);
                }
                if let Some(el) = else_branch {
                    self.collect_pure_reads(&el.node, target, scope);
                }
            }
            Expr::Try {
                body,
                error_var,
                catch_arms,
                else_branch,
            } => {
                self.collect_pure_reads(&body.node, target, scope);
                let mut catch_scope = scope.clone();
                if error_var.node != "_" {
                    catch_scope.insert(error_var.node.clone(), Producer::LambdaLocal);
                }
                for (c, arm) in catch_arms {
                    self.collect_pure_reads(&c.node, target, &catch_scope);
                    self.collect_pure_reads(&arm.node, target, &catch_scope);
                }
                if let Some(el) = else_branch {
                    self.collect_pure_reads(&el.node, target, &catch_scope);
                }
            }
            Expr::Loop(l) => {
                let mut inner = scope.clone();
                for b in &l.bindings {
                    self.collect_pure_reads(&b.value.node, target, &inner);
                    for def in b.pattern.default_exprs() {
                        self.collect_pure_reads(&def.node, target, &inner);
                    }
                    for n in b.pattern.bound_names() {
                        inner.insert(n.to_string(), Producer::LambdaLocal);
                    }
                }
                self.collect_pure_reads(&l.body.node, target, &inner);
            }
            _ => {}
        }
    }
}

/// Unwrap nested static map lookups (`(:k target)`, `(get target :k)`, `(get-in target [:a :b])`,
/// and `PathExpr` segments) rooted at a `PathExpr`, returning the flattened path plus any default
/// expressions that must also be scanned for reads.
/// Call `f` with each expression directly inside `expr`.
fn for_each_child(expr: &Expr, f: &mut dyn FnMut(&Expr)) {
    let each = |es: &[Spanned<Expr>], f: &mut dyn FnMut(&Expr)| {
        for e in es {
            f(&e.node);
        }
    };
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
            each(items, f)
        }
        Expr::Map(entries) => {
            for (_, v) in entries {
                f(&v.node);
            }
        }
        Expr::KeywordLookup {
            target, default, ..
        } => {
            f(&target.node);
            if let Some(d) = default {
                f(&d.node);
            }
        }
        Expr::PureCall { args, .. } => each(args, f),
        Expr::HelperCall { inlined, .. } => f(&inlined.node),
        Expr::Coll {
            body,
            collection,
            init,
            ..
        } => {
            f(&collection.node);
            if let Some(i) = init {
                f(&i.node);
            }
            f(&body.node);
        }
        Expr::Let { bindings, body } => {
            for b in bindings {
                for d in b.pattern.default_exprs() {
                    f(&d.node);
                }
                f(&b.value.node);
            }
            f(&body.node);
        }
        Expr::Parallel { branches } => {
            for br in branches {
                f(&br.value.node);
            }
        }
        Expr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            f(&cond.node);
            f(&then_branch.node);
            if let Some(e) = else_branch {
                f(&e.node);
            }
        }
        Expr::Case {
            scrutinee,
            arms,
            else_branch,
        } => {
            f(&scrutinee.node);
            for (_, a) in arms {
                f(&a.node);
            }
            if let Some(e) = else_branch {
                f(&e.node);
            }
        }
        Expr::Cond { arms, else_branch } => {
            for (c, a) in arms {
                f(&c.node);
                f(&a.node);
            }
            if let Some(e) = else_branch {
                f(&e.node);
            }
        }
        Expr::Try {
            body,
            catch_arms,
            else_branch,
            ..
        } => {
            f(&body.node);
            for (c, h) in catch_arms {
                f(&c.node);
                f(&h.node);
            }
            if let Some(e) = else_branch {
                f(&e.node);
            }
        }
        Expr::Call(call) => {
            each(&call.args, f);
            for (_, v) in &call.options {
                f(&v.node);
            }
        }
        Expr::Fn { body, .. } => f(&body.node),
        Expr::Split(s) => {
            f(&s.collection.node);
            if let Some(t) = &s.timeout_ms {
                f(&t.node);
            }
            f(&s.body.node);
        }
        Expr::Loop(l) => {
            for b in &l.bindings {
                f(&b.value.node);
            }
            if let Some(t) = &l.timeout_ms {
                f(&t.node);
            }
            f(&l.body.node);
        }
    }
}

fn extract_static_path_chain<'a>(expr: &'a Expr) -> Option<(PathExpr, Vec<&'a Expr>)> {
    let mut rev_segments: Vec<String> = Vec::new();
    let mut defaults: Vec<&'a Expr> = Vec::new();
    let mut cur = expr;
    loop {
        match cur {
            Expr::Path(p) => {
                let mut segments = p.segments.clone();
                for s in rev_segments.into_iter().rev() {
                    segments.push(s);
                }
                return Some((
                    PathExpr {
                        root: p.root.clone(),
                        segments,
                    },
                    defaults,
                ));
            }
            Expr::KeywordLookup {
                key,
                target,
                default,
            } => {
                rev_segments.push(key.clone());
                if let Some(def) = default {
                    defaults.push(&def.node);
                }
                cur = &target.node;
            }
            // `@x` reads future `x`'s branch: the path through it is the branch's.
            Expr::PureCall {
                op: PureOp::Deref,
                args,
            } if args.len() == 1 => {
                cur = &args[0].node;
            }
            Expr::PureCall {
                op: PureOp::Get,
                args,
            } if args.len() == 2 || args.len() == 3 => {
                let seg = match &args[1].node {
                    Expr::Keyword(k) | Expr::Str(k) => k.clone(),
                    _ => return None,
                };
                rev_segments.push(seg);
                if let Some(def) = args.get(2) {
                    defaults.push(&def.node);
                }
                cur = &args[0].node;
            }
            Expr::PureCall {
                op: PureOp::GetIn,
                args,
            } if args.len() == 2 || args.len() == 3 => {
                let Expr::Vector(keys) = &args[1].node else {
                    return None;
                };
                let mut segs = Vec::with_capacity(keys.len());
                for k in keys {
                    match &k.node {
                        Expr::Keyword(s) | Expr::Str(s) => segs.push(s.clone()),
                        _ => return None,
                    }
                }
                for s in segs.into_iter().rev() {
                    rev_segments.push(s);
                }
                if let Some(def) = args.get(2) {
                    defaults.push(&def.node);
                }
                cur = &args[0].node;
            }
            _ => return None,
        }
    }
}

/// Collect `(defn- ...)` helper names called inside a pure expression.
/// When `include_inlined` is true, also recurses into `HelperCall.inlined` expansions
/// to surface transitive helper dependencies.
pub fn collect_helper_calls_in_expr(expr: &Expr, include_inlined: bool, out: &mut Vec<String>) {
    match expr {
        Expr::HelperCall {
            name,
            args,
            inlined,
        } => {
            if !out.iter().any(|h| h == name) {
                out.push(name.clone());
            }
            for a in args {
                collect_helper_calls_in_expr(&a.node, include_inlined, out);
            }
            if include_inlined {
                collect_helper_calls_in_expr(&inlined.node, include_inlined, out);
            }
        }
        Expr::Vector(items) | Expr::Set(items) | Expr::Do(items) | Expr::Recur(items) => {
            for item in items {
                collect_helper_calls_in_expr(&item.node, include_inlined, out);
            }
        }
        Expr::Map(entries) => {
            for (_, val) in entries {
                collect_helper_calls_in_expr(&val.node, include_inlined, out);
            }
        }
        Expr::KeywordLookup {
            target, default, ..
        } => {
            collect_helper_calls_in_expr(&target.node, include_inlined, out);
            if let Some(def) = default {
                collect_helper_calls_in_expr(&def.node, include_inlined, out);
            }
        }
        Expr::PureCall { args, .. } => {
            for a in args {
                collect_helper_calls_in_expr(&a.node, include_inlined, out);
            }
        }
        Expr::Coll {
            init,
            collection,
            body,
            ..
        } => {
            if let Some(i) = init {
                collect_helper_calls_in_expr(&i.node, include_inlined, out);
            }
            collect_helper_calls_in_expr(&collection.node, include_inlined, out);
            collect_helper_calls_in_expr(&body.node, include_inlined, out);
        }
        Expr::Let { bindings, body } => {
            for b in bindings {
                collect_helper_calls_in_expr(&b.value.node, include_inlined, out);
                for def in b.pattern.default_exprs() {
                    collect_helper_calls_in_expr(&def.node, include_inlined, out);
                }
            }
            collect_helper_calls_in_expr(&body.node, include_inlined, out);
        }
        Expr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            collect_helper_calls_in_expr(&cond.node, include_inlined, out);
            collect_helper_calls_in_expr(&then_branch.node, include_inlined, out);
            if let Some(el) = else_branch {
                collect_helper_calls_in_expr(&el.node, include_inlined, out);
            }
        }
        Expr::Case {
            scrutinee,
            arms,
            else_branch,
        } => {
            collect_helper_calls_in_expr(&scrutinee.node, include_inlined, out);
            for (_, arm) in arms {
                collect_helper_calls_in_expr(&arm.node, include_inlined, out);
            }
            if let Some(el) = else_branch {
                collect_helper_calls_in_expr(&el.node, include_inlined, out);
            }
        }
        Expr::Cond { arms, else_branch } => {
            for (c, arm) in arms {
                collect_helper_calls_in_expr(&c.node, include_inlined, out);
                collect_helper_calls_in_expr(&arm.node, include_inlined, out);
            }
            if let Some(el) = else_branch {
                collect_helper_calls_in_expr(&el.node, include_inlined, out);
            }
        }
        Expr::Try {
            body,
            catch_arms,
            else_branch,
            ..
        } => {
            collect_helper_calls_in_expr(&body.node, include_inlined, out);
            for (c, arm) in catch_arms {
                collect_helper_calls_in_expr(&c.node, include_inlined, out);
                collect_helper_calls_in_expr(&arm.node, include_inlined, out);
            }
            if let Some(el) = else_branch {
                collect_helper_calls_in_expr(&el.node, include_inlined, out);
            }
        }
        Expr::Loop(l) => {
            for b in &l.bindings {
                collect_helper_calls_in_expr(&b.value.node, include_inlined, out);
                for def in b.pattern.default_exprs() {
                    collect_helper_calls_in_expr(&def.node, include_inlined, out);
                }
            }
            collect_helper_calls_in_expr(&l.body.node, include_inlined, out);
        }
        _ => {}
    }
}
