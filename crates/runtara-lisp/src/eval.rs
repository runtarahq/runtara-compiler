// Copyright (C) 2025 SyncMyOrders Sp. z o.o.
// SPDX-License-Identifier: AGPL-3.0-or-later
//! A pure expression lowered to the IR the compiler compiles.
//!
//! Nothing here evaluates. An expression is evaluated in one place, a compiled module:
//! [`lower_pure_expr`] gives what `runtara-compiler`'s `pure::compile` takes.
//!
//! An [`EvalContext`] says how a free name reads. In a workflow `data`, `variables` and `run`
//! are references into the program's input. In form mode, for a schema field's
//! `:visible-when` and `:required-when`, any other name is a field of the form.

use std::collections::{BTreeMap, HashSet};

use serde_json::{Map, Value};

use crate::ast::{Expr, PathExpr};
use crate::pure_expr::{PureExprIr, PureLetBinding, PureLetPattern};
use crate::pure_ir::{expr_to_pure_ir, get_chain};

/// Evaluation context for pure Runtara Lisp expressions.
#[derive(Debug, Clone, Default)]
pub struct EvalContext {
    pub data: Value,
    pub variables: Value,
    pub run: Value,
    pub locals: BTreeMap<String, Value>,
    /// When true (legacy form-mode evaluation), bare symbols also fall back to `data`.
    pub form_mode: bool,
}

impl EvalContext {
    /// Context for evaluating workflow pure expressions.
    pub fn workflow(data: Value, variables: Value, run: Value) -> Self {
        Self {
            data,
            variables,
            run,
            locals: BTreeMap::new(),
            form_mode: false,
        }
    }

    /// Context for evaluating form / `SchemaField` `:visible-when` and `:required-when`.
    pub fn form(form_data: Value) -> Self {
        Self {
            data: form_data,
            variables: Value::Object(Map::new()),
            run: Value::Object(Map::new()),
            locals: BTreeMap::new(),
            form_mode: true,
        }
    }

    pub fn with_local(mut self, name: impl Into<String>, value: Value) -> Self {
        self.locals.insert(name.into(), value);
        self
    }
}

/// Why an expression has no pure IR.
#[derive(Debug, Clone, PartialEq)]
pub enum EvalError {
    /// The expression holds a form that is not pure: its name.
    EffectfulExpression(&'static str),
}

impl std::fmt::Display for EvalError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::EffectfulExpression(kind) => {
                write!(
                    f,
                    "effectful form `{kind}` is not allowed in a pure expression"
                )
            }
        }
    }
}

impl std::error::Error for EvalError {}

/// Lower a pure expression to the IR the compiler compiles. The context decides how a free name reads: `data`, `variables` and `run`
/// are references, by those names, into what the expression is evaluated against.
pub fn lower_pure_expr(expr: &Expr, ctx: &EvalContext) -> Result<PureExprIr, EvalError> {
    let locals: HashSet<String> = ctx.locals.keys().cloned().collect();
    let resolve = |p: &PathExpr| resolve_root(p, ctx);
    let body = expr_to_pure_ir(expr, &resolve, &locals)
        .map_err(|e| EvalError::EffectfulExpression(e.form))?;
    if ctx.locals.is_empty() {
        return Ok(body);
    }
    let bindings = ctx
        .locals
        .iter()
        .map(|(name, value)| PureLetBinding {
            pattern: PureLetPattern::Ident { name: name.clone() },
            value: PureExprIr::Lit {
                value: value.clone(),
            },
        })
        .collect();
    Ok(PureExprIr::Let {
        bindings,
        body: Box::new(body),
    })
}

/// A free name: `data`, `variables` or `run` (in form mode any other name is a form field).
fn resolve_root(path: &PathExpr, ctx: &EvalContext) -> PureExprIr {
    let data = || PureExprIr::Ref {
        path: "data".to_string(),
    };
    let base = match path.root.as_str() {
        "data" => data(),
        "form" if ctx.form_mode => data(),
        "variables" | "run" if !ctx.form_mode => PureExprIr::Ref {
            path: path.root.clone(),
        },
        other if ctx.form_mode => get_chain(data(), &[other.to_string()]),
        _ => PureExprIr::Lit { value: Value::Null },
    };
    get_chain(base, &path.segments)
}
