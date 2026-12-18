// Copyright (C) 2026 SyncMyOrders Sp. z o.o.
// SPDX-License-Identifier: AGPL-3.0-or-later
//! The site, group and fail tables: what is known about each effect site, each group and
//! each `fail` the author wrote before a program runs.
//!
//! A plug is built before any program exists, so it cannot hold a program's ids. The compiler
//! writes the tables into the program as JSON, the program hands them to the runtime when it
//! starts, and a plug reads an entry by the id its hook was called with ([`site`],
//! [`group`], [`fail`]).
//!
//! The tables also hold what the embedder had the program carry to its own runtime module
//! ([`carried`]): a text the compiler was given and does not read.

#[cfg(not(target_arch = "wasm32"))]
use std::cell::RefCell;
#[cfg(target_arch = "wasm32")]
use std::cell::UnsafeCell;

use serde_json::Value;

pub use runtara_durable_keys::Entry;

/// An input an effect's declaration requires.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RequiredInput {
    pub name: String,
    /// The declared type's name, or `any`.
    pub data_type: String,
}

/// What is known of an effect site.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Site {
    /// The effect called, `namespace/member`.
    pub effect: String,
    /// The innermost group the site is in.
    pub group: Option<u32>,
    /// The site's 0-based ordinal within `group`, used for its `_e<ordinal>` durability key.
    pub ordinal: u32,
    /// What each entry of the site's path is, outermost first: its group's path, then a
    /// pass of the group's loop for each loop around the site inside the group.
    pub path: Vec<Entry>,
    /// The inputs the call must give, checked just before the call.
    pub required: Vec<RequiredInput>,
}

/// Where a step's ID came from. It says how the ID was made, not whether the step has a name
/// to show: that is the step's `name`, its `:name`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum IdFrom {
    /// A name the author gave: the step's `:id`, or the name it is bound to.
    Name,
    /// What the step does: a call is named after its effect, a loop `while`, a mapping form
    /// `split`. An edit that adds or removes a step doing the same can make two steps want
    /// one such ID.
    Derived,
}

impl IdFrom {
    /// The name in the tables and the description: `name` or `derived`.
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Name => "name",
            Self::Derived => "derived",
        }
    }

    /// The value of [`as_str`](Self::as_str).
    pub fn parse(text: &str) -> Option<Self> {
        match text {
            "name" => Some(Self::Name),
            "derived" => Some(Self::Derived),
            _ => None,
        }
    }
}

/// What is known of a group: the step it is.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Group {
    pub step_id: String,
    /// The form the step was written as: `Agent`, `Delay`, and so on.
    pub kind: String,
    /// The primary effect this step calls (`namespace/member`), when the step is a call of an
    /// effect. `None` for composite control-flow steps (`Loop`, `Each`).
    pub effect: Option<String>,
    pub name: Option<String>,
    /// What each entry of the group's path is, outermost first: a pass of the group around
    /// the loop or mapping form that counts it, or a parallel body, which the group is the
    /// step of where it is the last entry.
    pub path: Vec<Entry>,
    /// The group this one is directly inside: the step whose recorded outcome stands for
    /// this one's as well. `None` for a group no other is around.
    pub parent: Option<u32>,
    /// Where the step ID came from.
    pub id_from: IdFrom,
    /// Whether any downstream expression reads this step's value (conservative: `true` if
    /// bound to any referenced local, destructured, or in a used tail/argument position).
    pub result_used: bool,
    /// Whether an enclosing `GExpr::Group` has an error handler (`try` or custom form handler).
    pub caught: bool,
}

/// What is known of a `fail` the author wrote. It is no step and has no key: nothing records
/// it, and a plug is only told it ran ([`crate::hook::Hook::fail`]).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Fail {
    /// The `fail`'s id, as a canvas has it: the name it is bound to, or a number (`fail-1`).
    pub id: String,
    pub id_from: IdFrom,
    /// The innermost group the `fail` is in.
    pub group: Option<u32>,
    /// What each entry of the `fail`'s path is, outermost first, as a site's.
    pub path: Vec<Entry>,
    /// Whether its failure is held where it is raised: a `try` around it catches it, or a
    /// `future` keeps it until `@` reads it. One that is not ends the run there.
    pub caught: bool,
}

/// A program's tables.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Tables {
    pub sites: Vec<Site>,
    pub groups: Vec<Group>,
    /// Every `fail` the author wrote, by its id. Not part of any key.
    pub fails: Vec<Fail>,
    /// What the embedder had the program carry to its runtime module: a text of the
    /// embedder's own, which nothing here reads. `None` where it gave none.
    pub carried: Option<String>,
}

impl Tables {
    /// The JSON the compiler writes: `{"sites": [...], "groups": [...]}`, `"fails"` where
    /// the program has any, and `"carried"` where the embedder gave a text to carry.
    pub fn to_json(&self) -> Value {
        let sites: Vec<Value> = self
            .sites
            .iter()
            .map(|site| {
                let required: Vec<Value> = site
                    .required
                    .iter()
                    .map(|r| serde_json::json!({"name": r.name, "type": r.data_type}))
                    .collect();
                serde_json::json!({
                    "effect": site.effect,
                    "group": site.group,
                    "ordinal": site.ordinal,
                    "path": entries_json(&site.path),
                    "required": required,
                })
            })
            .collect();
        let groups: Vec<Value> = self
            .groups
            .iter()
            .map(|g| {
                serde_json::json!({
                    "stepId": g.step_id,
                    "kind": g.kind,
                    "effect": g.effect,
                    "name": g.name,
                    "path": entries_json(&g.path),
                    "parent": g.parent,
                    "idFrom": g.id_from.as_str(),
                    "resultUsed": g.result_used,
                    "caught": g.caught,
                })
            })
            .collect();
        let mut tables = serde_json::json!({"sites": sites, "groups": groups});
        if !self.fails.is_empty() {
            let fails: Vec<Value> = self
                .fails
                .iter()
                .map(|f| {
                    serde_json::json!({
                        "id": f.id,
                        "idFrom": f.id_from.as_str(),
                        "group": f.group,
                        "path": entries_json(&f.path),
                        "caught": f.caught,
                    })
                })
                .collect();
            tables["fails"] = Value::Array(fails);
        }
        if let Some(carried) = &self.carried {
            tables["carried"] = Value::String(carried.clone());
        }
        tables
    }

    /// Read the tables back from [`Tables::to_json`]'s text.
    pub fn parse(json: &[u8]) -> Result<Self, String> {
        let value: Value =
            serde_json::from_slice(json).map_err(|e| format!("invalid tables: {e}"))?;
        let text = |v: &Value, key: &str| -> Result<String, String> {
            v.get(key)
                .and_then(Value::as_str)
                .map(str::to_string)
                .ok_or_else(|| format!("invalid tables: no `{key}`"))
        };
        let list = |key: &str| -> Result<&Vec<Value>, String> {
            value
                .get(key)
                .and_then(Value::as_array)
                .ok_or_else(|| format!("invalid tables: no `{key}`"))
        };
        let mut tables = Self::default();
        for (index, site) in list("sites")?.iter().enumerate() {
            let mut required = Vec::new();
            for r in site
                .get("required")
                .and_then(Value::as_array)
                .into_iter()
                .flatten()
            {
                required.push(RequiredInput {
                    name: text(r, "name")?,
                    data_type: text(r, "type")?,
                });
            }
            tables.sites.push(Site {
                effect: text(site, "effect")?,
                group: opt_u32(site, "group")?,
                ordinal: match site.get("ordinal") {
                    None | Some(Value::Null) => index as u32,
                    Some(v) => v
                        .as_u64()
                        .and_then(|o| u32::try_from(o).ok())
                        .ok_or_else(|| format!("invalid tables: bad `ordinal` `{v}`"))?,
                },
                path: entries(site)?,
                required,
            });
        }
        for group in list("groups")? {
            tables.groups.push(Group {
                step_id: text(group, "stepId")?,
                kind: text(group, "kind")?,
                effect: group
                    .get("effect")
                    .and_then(Value::as_str)
                    .map(str::to_string),
                name: group
                    .get("name")
                    .and_then(Value::as_str)
                    .map(str::to_string),
                path: entries(group)?,
                // And tables written before a group had this say of no group around it.
                parent: opt_u32(group, "parent")?,
                id_from: match group.get("idFrom") {
                    Some(from) => from
                        .as_str()
                        .and_then(IdFrom::parse)
                        .ok_or_else(|| format!("invalid tables: bad `idFrom` `{from}`"))?,
                    // Tables written before it said so as `named`.
                    None => match group.get("named").and_then(Value::as_bool) {
                        Some(true) => IdFrom::Name,
                        _ => IdFrom::Derived,
                    },
                },
                // Fail-closed defaults for older tables: assume used and caught.
                result_used: group
                    .get("resultUsed")
                    .and_then(Value::as_bool)
                    .unwrap_or(true),
                caught: group.get("caught").and_then(Value::as_bool).unwrap_or(true),
            });
        }
        // Tables written before a `fail` had a place have none.
        for fail in value
            .get("fails")
            .and_then(Value::as_array)
            .into_iter()
            .flatten()
        {
            tables.fails.push(Fail {
                id: text(fail, "id")?,
                id_from: fail
                    .get("idFrom")
                    .and_then(Value::as_str)
                    .and_then(IdFrom::parse)
                    .ok_or_else(|| "invalid tables: a fail has no `idFrom`".to_string())?,
                group: opt_u32(fail, "group")?,
                path: entries(fail)?,
                caught: fail.get("caught").and_then(Value::as_bool).unwrap_or(true),
            });
        }
        // Tables written before a program could carry anything carry nothing.
        tables.carried = value
            .get("carried")
            .and_then(Value::as_str)
            .map(str::to_string);
        Ok(tables)
    }
}

/// Path entries in JSON: a pass as the number of the group that counts it, a parallel body as
/// `null`.
fn entries_json(path: &[Entry]) -> Vec<Value> {
    path.iter()
        .map(|entry| match entry {
            Entry::Pass(group) => Value::from(*group),
            Entry::Branch => Value::Null,
        })
        .collect()
}

fn opt_u32(value: &Value, key: &str) -> Result<Option<u32>, String> {
    match value.get(key) {
        None | Some(Value::Null) => Ok(None),
        Some(v) => v
            .as_u64()
            .and_then(|n| u32::try_from(n).ok())
            .map(Some)
            .ok_or_else(|| format!("invalid tables: bad `{key}` `{v}`")),
    }
}

/// The path entries of a group or a site in JSON: none, in tables written before it had them.
fn entries(value: &Value) -> Result<Vec<Entry>, String> {
    let Some(raw) = value.get("path") else {
        return Ok(Vec::new());
    };
    let arr = raw
        .as_array()
        .ok_or_else(|| "invalid tables: `path` must be an array".to_string())?;
    arr.iter()
        .map(|entry| {
            if entry.is_null() {
                Ok(Entry::Branch)
            } else if let Some(group) = entry.as_u64().and_then(|g| u32::try_from(g).ok()) {
                Ok(Entry::Pass(group))
            } else {
                Err(format!("invalid tables: bad path entry `{entry}`"))
            }
        })
        .collect()
}

impl runtara_durable_keys::Tables for Tables {
    fn group(&self, id: u32) -> Option<runtara_durable_keys::Group<'_>> {
        self.groups
            .get(id as usize)
            .map(|group| runtara_durable_keys::Group {
                step_id: &group.step_id,
                parent: group.parent,
                path: &group.path,
            })
    }

    fn site(&self, id: u32) -> Option<runtara_durable_keys::Site<'_>> {
        self.sites
            .get(id as usize)
            .map(|site| runtara_durable_keys::Site {
                group: site.group,
                ordinal: site.ordinal,
                path: &site.path,
            })
    }
}

impl Tables {
    /// Whether the tables give every place a key of its own:
    /// [`runtara_durable_keys::check_tables`], which is proved to mean it.
    pub fn check_keys(&self) -> Result<(), String> {
        runtara_durable_keys::check_tables(&runtara_durable_keys::KeyTables::new(self))
            .map_err(|e| format!("invalid tables: {e}"))
    }
}

#[cfg(not(target_arch = "wasm32"))]
thread_local! {
    static TABLES: RefCell<Tables> = RefCell::new(Tables::default());
    static KEY_TABLES: RefCell<runtara_durable_keys::KeyTables> =
        RefCell::new(runtara_durable_keys::KeyTables::new(&Tables::default()));
}

#[cfg(target_arch = "wasm32")]
struct WasmTables(UnsafeCell<Tables>);

// SAFETY: `wasm32-unknown-unknown` is single-threaded.
#[cfg(target_arch = "wasm32")]
unsafe impl Sync for WasmTables {}

#[cfg(target_arch = "wasm32")]
static TABLES: WasmTables = WasmTables(UnsafeCell::new(Tables {
    sites: Vec::new(),
    groups: Vec::new(),
    fails: Vec::new(),
    carried: None,
}));

/// The running program's tables as keys are made from them: made when the tables are set.
#[cfg(target_arch = "wasm32")]
struct WasmKeyTables(UnsafeCell<Option<runtara_durable_keys::KeyTables>>);

// SAFETY: `wasm32-unknown-unknown` is single-threaded.
#[cfg(target_arch = "wasm32")]
unsafe impl Sync for WasmKeyTables {}

#[cfg(target_arch = "wasm32")]
static KEY_TABLES: WasmKeyTables = WasmKeyTables(UnsafeCell::new(None));

/// Make `tables` the running program's.
pub fn set(tables: Tables) {
    let keys = runtara_durable_keys::KeyTables::new(&tables);
    #[cfg(not(target_arch = "wasm32"))]
    {
        KEY_TABLES.with(|slot| *slot.borrow_mut() = keys);
        TABLES.with(|slot| *slot.borrow_mut() = tables);
    }
    #[cfg(target_arch = "wasm32")]
    // SAFETY: single-threaded wasm; no reference to `TABLES` or `KEY_TABLES` is live across
    // `set`.
    unsafe {
        *KEY_TABLES.0.get() = Some(keys);
        *TABLES.0.get() = tables;
    }
}

/// `f` of the running program's tables as keys are made from them, without a copy.
pub fn with_keys<R>(f: impl FnOnce(&runtara_durable_keys::KeyTables) -> R) -> R {
    #[cfg(not(target_arch = "wasm32"))]
    {
        KEY_TABLES.with(|slot| f(&slot.borrow()))
    }
    #[cfg(target_arch = "wasm32")]
    {
        // SAFETY: single-threaded wasm; shared read reference only.
        match unsafe { &*KEY_TABLES.0.get() } {
            Some(keys) => f(keys),
            None => f(&runtara_durable_keys::KeyTables::new(&Tables::default())),
        }
    }
}

/// The entry of an effect site.
pub fn site(id: u32) -> Option<Site> {
    with(|tables| tables.sites.get(id as usize).cloned())
}

/// The entry of a group.
pub fn group(id: u32) -> Option<Group> {
    with(|tables| tables.groups.get(id as usize).cloned())
}

/// The running program's `fail` with this id.
pub fn fail(id: u32) -> Option<Fail> {
    with(|tables| tables.fails.get(id as usize).cloned())
}

/// `f` of the running program's tables, without a copy.
pub fn with<R>(f: impl FnOnce(&Tables) -> R) -> R {
    #[cfg(not(target_arch = "wasm32"))]
    {
        TABLES.with(|slot| f(&slot.borrow()))
    }
    #[cfg(target_arch = "wasm32")]
    {
        // SAFETY: single-threaded wasm; shared read reference only.
        f(unsafe { &*TABLES.0.get() })
    }
}

/// What the embedder had the running program carry, once the program has handed over its
/// tables: before that, and where the embedder gave nothing, `None`.
pub fn carried() -> Option<String> {
    with(|tables| tables.carried.clone())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn tables_read_back_as_written() {
        let tables = Tables {
            sites: vec![
                Site {
                    effect: "store/get-order".to_string(),
                    group: Some(0),
                    ordinal: 0,
                    path: vec![Entry::Pass(3), Entry::Branch, Entry::Pass(0)],
                    required: vec![RequiredInput {
                        name: "id".to_string(),
                        data_type: "string".to_string(),
                    }],
                },
                Site {
                    effect: "clock/now".to_string(),
                    group: None,
                    ordinal: 0,
                    path: Vec::new(),
                    required: Vec::new(),
                },
            ],
            groups: vec![Group {
                step_id: "order".to_string(),
                kind: "Agent".to_string(),
                effect: Some("store/get-order".to_string()),
                name: None,
                path: vec![Entry::Pass(3), Entry::Branch],
                parent: Some(3),
                id_from: IdFrom::Name,
                result_used: true,
                caught: false,
            }],
            fails: vec![Fail {
                id: "fail-1".to_string(),
                id_from: IdFrom::Derived,
                group: Some(0),
                path: vec![Entry::Pass(3), Entry::Branch],
                caught: true,
            }],
            carried: Some("report-steps".to_string()),
        };
        let text = tables.to_json().to_string();
        assert_eq!(Tables::parse(text.as_bytes()).unwrap(), tables);
        assert!(Tables::parse(b"{}").is_err());

        set(tables.clone());
        assert_eq!(site(0), Some(tables.sites[0].clone()));
        assert_eq!(group(0), Some(tables.groups[0].clone()));
        assert_eq!(fail(0), Some(tables.fails[0].clone()));
        assert_eq!(fail(1), None);
        assert_eq!(site(2), None);
        assert_eq!(carried().as_deref(), Some("report-steps"));
    }

    #[test]
    fn where_a_step_id_came_from_is_read_and_older_tables_say_it_as_named() {
        let id_from = |group: &str| {
            let text = format!(r#"{{"sites": [], "groups": [{group}]}}"#);
            Tables::parse(text.as_bytes()).map(|t| t.groups[0].id_from)
        };
        let base = r#""stepId": "a", "kind": "Call", "path": []"#;
        assert_eq!(
            id_from(&format!(r#"{{{base}, "idFrom": "name"}}"#)),
            Ok(IdFrom::Name)
        );
        assert_eq!(
            id_from(&format!(r#"{{{base}, "idFrom": "derived"}}"#)),
            Ok(IdFrom::Derived)
        );
        assert!(id_from(&format!(r#"{{{base}, "idFrom": "binding"}}"#)).is_err());
        assert_eq!(
            id_from(&format!(r#"{{{base}, "named": true}}"#)),
            Ok(IdFrom::Name)
        );
        assert_eq!(
            id_from(&format!(r#"{{{base}, "named": false}}"#)),
            Ok(IdFrom::Derived)
        );
        assert_eq!(id_from(&format!("{{{base}}}")), Ok(IdFrom::Derived));
    }

    #[test]
    fn tables_that_could_give_two_places_one_key_are_refused() {
        let group = |step_id: &str, parent: Option<u32>, path: Vec<Entry>| Group {
            step_id: step_id.to_string(),
            kind: "Call".to_string(),
            effect: None,
            name: None,
            path,
            parent,
            id_from: IdFrom::Name,
            result_used: true,
            caught: false,
        };
        let good = Tables {
            groups: vec![group("a", None, vec![]), group("b", None, vec![])],
            ..Tables::default()
        };
        assert_eq!(good.check_keys(), Ok(()));
        // Two steps of one ID outside every step: both keyed `a`.
        let twins = Tables {
            groups: vec![group("a", None, vec![]), group("a", None, vec![])],
            ..Tables::default()
        };
        assert!(twins.check_keys().is_err());
        // A loop no step counts: every pass keyed alike.
        let uncounted = Tables {
            groups: vec![group("a", None, vec![Entry::Pass(0)])],
            ..Tables::default()
        };
        assert!(uncounted.check_keys().is_err());
    }

    #[test]
    fn tables_that_carry_nothing_say_nothing_of_it() {
        let tables = Tables::default();
        let json = tables.to_json();
        assert!(json.get("carried").is_none());
        assert_eq!(Tables::parse(json.to_string().as_bytes()).unwrap(), tables);
    }

    #[test]
    fn tables_with_no_fail_say_nothing_of_fails() {
        let json = Tables::default().to_json();
        assert!(json.get("fails").is_none());
        let read = Tables::parse(br#"{"sites": [], "groups": []}"#).unwrap();
        assert!(read.fails.is_empty());
    }
}
