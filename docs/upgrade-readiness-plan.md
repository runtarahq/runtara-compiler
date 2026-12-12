# Plan: compiler and runtime readiness for workflow run upgrades

Status: design, nothing implemented. Written 2026-12-12.

Target repository: **`runtara-compiler`** (base `main` at `c005462b`).
Downstream consumers: **`runtara`** (currently pinned at `4f457dd0`), **`runtara-frontend`** (validation WASM + canvas snapshots), and **`runtara-cloud`** (pin bump).

## 1. Goal

Close every gap in `runtara-compiler` that blocks engine-owned upgrades of sleeping workflow runs (shadow replay of a new deploy artifact over a sleeping run's records, followed by rebinding the run to the new image), while keeping `runtara-compiler` completely effect-agnostic and improving canvas/studio stability as a direct byproduct.

Specifically, this plan addresses six compiler/runtime gaps:

1. **Positional global effect-site numbers (`_e<site>`)** break replay of in-progress steps whenever an effect is added or removed earlier in the workflow.
2. **Positional `~<branch>` segments for `Parallel` (`future`) inside a step** shift durability keys when parallel branches are added or reordered.
3. **Shared ID space between pure/control constructs and effect steps (`NodeIdMap`)** lets pure edits silently renumber unnamed steps (`call-1` → `call-2`) and even hijack binding-derived step IDs (`charge` → `charge-2`); `E152` also misses normalized duplicates (`order_total` vs `order-total`).
4. **No step provenance (`effect`) or post-expansion per-step value liveness (`resultUsed` / `caught`)** in `Description`/`Tables`, and two blind spots in `runtara-lisp-analysis::dataflow` (tail-position effect steps and inline effect steps inside literals/arguments).
5. **Unversioned durable records and limited `Hook` outcomes**: `runtara-plug-durable` has no format version, no provenance check, no `Skipped` sentinel, silently treats unknown record tags as absent (re-executing steps), and `Hook` has no uncatchable `Abort` (so shadow-replay refusals and format/provenance mismatches can be caught by `try` or cleared during parallel wave-ahead).
6. **`required::check` runs before `hook.before_effect`** in `rt_effect_begin`, causing in-progress steps with recorded `_e<site>` outcomes to fail if a new required input was added before the plug can serve the record.

All changes remain pure Rust, dependency-free in `runtara-durable-keys`, free of clock/random/env in `runtara-lisp-rt`, and free of hardcoded effect names or WIT.

---

## 2. Design decisions

- **D1 — Keep the `runtara-durable-keys` grammar and prefix shape unchanged.**
  - Character set remains `a-z`, `0-9`, `-`, `.`, `~`, `_` (RFC 3986 unreserved lowercase, never percent-encoded).
  - `Frame::passes()` remains `Vec<u32>`, and `inside()` remains `[Prefix; 2]` (`X.` and `X~`).
  - Downstream stores (`runtara-core::persistence::checkpoint_scope`, PostgreSQL `COLLAPSE` CTE, `runtara-workflow-api`, `runtara-workflow-sdk`, `mcp::loop_index_from_scope_id`) require **zero** grammar, SQL, or URL-extractor changes.
- **D2 — Per-group effect-site ordinals (`_e0`, `_e1`, … within each step).**
  - `tables::Site` gains `ordinal: u32`, numbered from `0` per enclosing `group` (with a separate counter for `group: None`).
  - `runtara-durable-keys::Tables` replaces `site_group` with `site(&self, id: u32) -> Option<keys::Site>` (`{ group, ordinal }`), and `keys::site_key` writes `Record::effect(site.ordinal)`.
  - Global `site: u32` still indexes `tables::Tables::sites` at runtime (in Wasm instructions and `Place::id`); only the durability key uses `ordinal`.
- **D3 — Drop `Parallel` (`future`) branch indices from durability keys everywhere.**
  - Today, a top-level `Parallel` already omits its branch index from durability keys (`path_groups` entry is `None`) because each branch runs once and its steps have distinct IDs (`docs/embedding.md`, `validate.rs` checks `checkpoint_ids` across sibling `Parallel` branches).
  - A `Parallel` *inside* a step currently pushes `Some(enclosing_group)` onto `path_groups` (`emit.rs:532`), accidentally appending `~0`, `~1`, … onto the enclosing loop/step frame (`each-order~0~2.charge`).
  - Changing `Emit::parallel` to push `None` onto `path_groups` (while still pushing the runtime branch index `k` onto `PATH` for `abi.rs`'s `tickets` and `entered` tables) makes keys inside a `Parallel` inside a loop identical in structure to top-level `Parallel` (`each-order~0.charge`), completely resilient to branch insertion or reordering, and stops `~<branch>` from masquerading as a loop pass in `scope_id`.
  - `workflow::compile_kernel_carrying` actively validates every `GExpr::Parallel` and rejects (via a new `CompileError` variant) any hand-built or form-expanded `GExpr` where two sibling branches introduce the same direct-child `step_id` under the same enclosing parent step, preventing silent checkpoint overwrites in custom `Forms`.
- **D4 — Two-pass ID allocation in `NodeIdMap`: steps first, non-steps second.**
  - Pass 1 walks the AST and allocates IDs for **effect steps only** (`Call`, `Split`, `Loop`) using `step_synthetic_counter` and `used_ids`.
  - Pass 2 walks the AST and allocates IDs for **non-step constructs** (`bind-*`, `if-*`, `cond-*`, `case-*`, `try-*`, `parallel-*`, `fail-*`) using `non_step_synthetic_counter` and the same `used_ids`.
  - Result: every canvas `FlowNode.id` remains globally unique, while **no insertion, deletion, or renaming of any pure `let`, `if`, `cond`, `case`, `try`, or `fail` can ever shift or steal any step's ID** (explicit, binding-derived, synthetic, or cross-branch collision).
  - Normalize step IDs in `E152` duplicate checks (`validate.rs`) so `order_total` and `order-total` at the same position are rejected as duplicates instead of silently colliding.
- **D5 — Step provenance (`effect`) and post-expansion liveness (`resultUsed`, `caught`) in `Description`/`Tables`.**
  - `runtara-lisp-forms::Step` gains `effect: Option<String>` (`Some("namespace/member")` in `Lower::call`, preserved by `FormCall::as_step`; `None` for `Loop`/`Each`).
  - `tables::Group` gains `effect: Option<String>`, `result_used: bool`, and `caught: bool` (whether an enclosing `GExpr::Group` has a `Handler`).
  - `result_used` and `caught` are computed by a static pass over the lowered `GExpr` in `runtara-compiler` (after `Forms::expand`), so they cover both surface steps and embedder-form-expanded steps (child workflows, loops, handlers).
  - **`result_used` is strictly conservative (no dead-code elimination):** any lexical reference to a step's bound local—even from an otherwise unused pure `let` binding—marks `result_used = true`. Because `emit.rs` evaluates pure bindings eagerly and pure expressions in Runtara Lisp can fail (`fail`, type errors, division by zero, `NoMatchingClause`) or diverge (`Iterate`), skipping a step referenced by a dead pure binding could cause runtime crashes. Only discarded (`_`) or completely unreferenced steps get `result_used = false`.
  - Default when deserializing older `Tables` JSON: `effect = None`, `result_used = true`, `caught = true` (fail-closed: never authorizes an unsafe skip on older tables).
- **D6 — Versioned durable record envelope (`v1`) and fail-closed `Durable` plug.**
  - Binary envelope (zero new crate dependencies in `runtara-plug-durable`):
    ```text
    [version: u8 = 0x01] [kind: u8 = b'v' | b'e' | b's'] [meta_len: u16 LE] [meta: UTF-8] [payload: ...]
    ```
  - `meta` for an effect site is `site.effect` (e.g., `"store/get-order"`).
  - `meta` for a group is `group_meta(&group.kind, group.effect.as_deref())`: `"{kind}:{effect}"` when `effect` is `Some(e)` and `e != kind` (e.g., `"Agent:billing/charge"`, `"Delay:clock/delay"`), else `"{kind}"` (e.g., `"Loop"`, `"Each"`, or `"workflow.x/run"` when `kind == effect`).
  - `Durable::new` **always fails closed** via `Abort` (no separate legacy/lenient mode) on:
    - unknown version byte, legacy unversioned `b'v'`/`b'e'` record, or truncated/invalid UTF-8 header (`RECORD_FORMAT_INCOMPATIBLE`);
    - `meta` mismatch against the current site or group (`RECORD_PROVENANCE_MISMATCH`).
  - `kind == b's'` (`Skipped`) verifies `meta` and returns `GroupEnter::Skipped` / `Before::Skipped` (which yields `RValue::Nil` to compiled code while letting wrapper plugs distinguish skipped from a recorded `nil`).
  - Export public codec functions (`decode_record`, `encode_value`, `encode_error`, `encode_skipped`, `group_meta`) from `runtara-plug-durable` so embedders never re-implement the binary format.
- **D7 — Uncatchable `Abort` and `Skipped` on `Hook`, and `required::check` ordering.**
  - Add `Skipped` and `Abort(Vec<u8>)` to `Before` and `GroupEnter`, and `Abort(Vec<u8>)` to `After`.
  - Add `Raised::Aborted(Vec<u8>)` in `runtara-lisp-rt/src/abi.rs`:
    - `rt_catch` does **not** catch `Raised::Aborted` (passes through `try`).
    - `rt_suspension_hold` does **not** hold `Raised::Aborted` (returns `0`, aborting parallel forms immediately).
    - `rt_ahead_stopped` does **not** wipe `Raised::Aborted`, `rt_group_enter` and `rt_effect_begin` short-circuit immediately without invoking `hook` or starting imports whenever `Raised::Aborted` is already set, and `rt_ahead_end` returns `0` when aborted so parallel wave-ahead halts without starting remaining calls.
    - `rt_failure_status` returns **`3`** (`Aborted`) for `Raised::Aborted` (alongside `1` value, `0` error, `2` suspended), making plug aborts unambiguous and unspoofable by workflow `(fail ...)` calls. `rt_failure_text` returns the abort payload bytes (JSON if valid, else refusal envelope).
  - In `rt_effect_begin`, keep encoding `arguments` before calling `hook.before_effect`, and move `required::check` to run **only when `before_effect` returns `Before::Run`**.

---

## 3. Changes inside `runtara-compiler`

Work order: **C1 → C2 → C3 → C4 → C5 → C6** (can land as one PR or stacked PRs in this order).

### C1. Per-group site ordinals & `Parallel` path handling

| Crate / File | Change |
|---|---|
| `crates/runtara-durable-keys/src/lib.rs` | Add `pub struct Site { pub group: Option<u32>, pub ordinal: u32 }`. Replace `Tables::site_group(&self, site: u32) -> Option<Option<u32>>` with `Tables::site(&self, site: u32) -> Option<Site>`. Update `site_key` to emit `Record::effect(site.ordinal)`. Update unit & property tests. |
| `crates/runtara-lisp-rt/src/tables.rs` | Add `pub ordinal: u32` to `Site`. Emit `"ordinal"` in `Tables::to_json()`; parse in `Tables::parse()` (defaulting to the site's array index if absent for older JSON). |
| `crates/runtara-compiler/src/emit.rs` | Track per-group site counters (`site_ordinals: HashMap<Option<u32>, u32>`) in `Module::site` and populate `Site::ordinal`. Add `Emit::enter_parallel_path()` (pushes `None` to `path_groups` while still incrementing `path_depth`) and call it in `Emit::parallel`. |
| `crates/runtara-compiler/src/workflow.rs` | Add a compile-time `GExpr::Parallel` validation pass rejecting duplicate sibling `step_id`s under the same enclosing parent step (new `CompileError` variant), catching buggy custom `Forms` before emission. Document the invariant in `docs/embedding.md`. |
| `crates/runtara-plug-durable/src/lib.rs` | Update `impl keys::Tables for View<'_>` to implement `site()`. Update tests (`each-order~0~2.charge_e3` → `each-order~0.charge_e0`, etc.). |

### C2. Stable step IDs & normalized `E152`

| Crate / File | Change |
|---|---|
| `crates/runtara-lisp/src/node_ids.rs` | Replace single-pass allocation and `reserved_explicit_step_ids` with two-pass allocation: Pass 1 allocates IDs for `is_effect_step()` nodes only (`step_synthetic_counter`), Pass 2 allocates IDs for all non-step constructs (`non_step_synthetic_counter`, sharing `used_ids` for canvas uniqueness). Update pinned unit tests in `node_ids.rs`. |
| `crates/runtara-lisp-analysis/src/validate.rs` | Normalize step IDs (`normalize_step_id`) before inserting into `checkpoint_ids` for `E152` (`validate.rs:581-596`), so `order_total` and `order-total` at the same position produce `E152`. Add regression tests. |

### C3. Step provenance (`effect`), `GExpr` liveness (`result_used`, `caught`), and `dataflow.rs` fixes

| Crate / File | Change |
|---|---|
| `crates/runtara-lisp-forms/src/general.rs` | Add `pub effect: Option<String>` to `Step`. |
| `crates/runtara-lisp-forms/src/lower.rs` | Set `effect: Some(effect.to_string())` in `Lower::call` and `effect: None` in `Lower::step` (`Loop`/`Each`). |
| `crates/runtara-lisp-rt/src/tables.rs` | Add `pub effect: Option<String>`, `pub result_used: bool`, `pub caught: bool` to `Group`. Emit `"effect"`, `"resultUsed"`, `"caught"` in `Tables::to_json()`; parse with fail-safe defaults (`None`, `true`, `true`) in `Tables::parse()`. |
| `crates/runtara-compiler/src/liveness.rs` (new) & `emit.rs` | Walk `GExpr` before emission to compute conservative `(result_used, caught)` for each `GExpr::Group { step: Some(_), .. }` (no DCE: any lexical reference to a step's bound local marks `result_used = true`). Propagate value consumption (`used: bool`) through `Let`, `If`, `Loop`, `Each`, `Parallel`, `Iterate`, `Recur`, `Coll`, `Vector`, `Set`, `Entries`, `GetKey`, `Call`, `Effect` args/options, `Deadline`, `Group`, `Handler`, and track enclosing `Handler`s for `caught`. Pass into `Module::group`. |
| `crates/runtara-lisp-analysis/src/dataflow.rs` | Fix two AST data-flow blind spots: (1) record a read edge to `tail_target` when an effect step (or expanded control form) is itself in tail position (`walk_expr` at `step if step.is_effect_step()` and expanded forms); (2) record a read edge from inline effect steps inside `Vector`/`Set`/`Map`/`PureCall`/`KeywordLookup`/effect arguments into their enclosing consumer. Add tests covering tail-position returns and inline effect arguments. |

### C4. `Hook` (`Skipped`, `Abort`), `abi.rs` unwinding, and `required::check` ordering

| Crate / File | Change |
|---|---|
| `crates/runtara-lisp-rt/src/hook.rs` | Add `Before::Skipped`, `Before::Abort(Vec<u8>)`, `After::Abort(Vec<u8>)`, `GroupEnter::Skipped`, `GroupEnter::Abort(Vec<u8>)`. Update doc comments and unit tests. |
| `crates/runtara-lisp-rt/src/abi.rs` | Add `Raised::Aborted(Vec<u8>)`. Short-circuit `rt_group_enter` and `rt_effect_begin` immediately when `Raised::Aborted` is already set. Handle `Skipped` (yields `RValue::Nil`) and `Abort(bytes)` (sets `Raised::Aborted(bytes)`) in `rt_effect_begin`, `rt_effect_end`, `rt_group_enter`, `rt_group_skipped`. Update `rt_catch` (do not catch `Aborted`), `rt_suspension_hold` (return `0` on `Aborted`), `rt_ahead_stopped` (preserve `Aborted` so waves stop immediately), `rt_ahead_end` (return `0` when `Aborted`), `rt_failure_status` (return `3` for `Aborted`), `rt_failure_text` (emit abort payload). Move `required::check` in `rt_effect_begin` to run only after `before_effect` returns `Before::Run`. |
| `crates/runtara-compiler/src/emit.rs` | Verify `waves_ahead` / `ahead_body` stops immediately on `Raised::Aborted` without launching remaining parallel calls in the wave, and passes the abort out through `ordered`. |
| `crates/runtara-test-host/src/lib.rs` | Handle run status `3` (`Aborted`) cleanly in `Host` / test outcomes, and add helpers to seed raw store records (including `Skipped` and mismatched provenance) for upgrade-replay tests. |

### C5. Versioned records & provenance checks in `runtara-plug-durable`

| Crate / File | Change |
|---|---|
| `crates/runtara-plug-durable/src/lib.rs` | Implement v1 framing (`0x01`, kind `b'v'\|b'e'\|b's'`, `u16 LE` meta length, UTF-8 meta, payload). Export `RecordKind`, `RecordView`, `RecordError`, `decode_record`, `encode_value`, `encode_error`, `encode_skipped`, `group_meta`. Update `Durable::before_effect`, `after_effect`, `group_enter`, `group_exit` to read/write v1 records, verify `meta` against `tables::site(id)` / `tables::group(id)`, return `Skipped` on `b's'`, and return `Abort` (JSON error payload with `code`, `key`, `expected`, `found`) on format or provenance mismatch. |
| `crates/runtara-rt-durable/src/lib.rs` | Rebuild for `wasm32-unknown-unknown` (no API change to `durable.get`/`durable.put`). |

### C6. Tests, `examples/embedder`, and documentation

| Crate / File | Change |
|---|---|
| `crates/runtara-lisp/tests/language_cases/effect_cases.txt` & `crates/runtara-compiler/tests/effect_cases.rs` | Add effect cases covering: per-group site ordinals across inserted effects; `Parallel` inside a loop with reordered branches; `Skipped` step yielding `nil`; `Abort` bypassing `try` and halting parallel waves; `required::check` skipped when `_e<ordinal>` is already recorded; provenance mismatch and unknown/legacy record format aborting fail-closed. |
| `crates/runtara-compiler/tests/workflow.rs` | Update pinned store keys (`_e0`, etc.) and `Description` JSON assertions (`ordinal`, `effect`, `resultUsed`, `caught`). Add `liveness` unit/integration tests covering discarded bindings, tail returns, closures/maps/vectors, loops, `Each`, `Parallel`, `try`, and `Forms`-expanded steps. |
| `examples/embedder/runtime-module/src/lib.rs` & `examples/embedder/host/src/main.rs` | Update `StepEvents` `Hook` match arms for `Skipped` and `Abort`, handle run status `3`, and update/extend the embedder scenario (matching `docs/workflow-upgrade-example.md` Q1–Q5 with generic `store`/`billing`/`mail` effects). |
| `docs/embedding.md` | Document per-group site ordinals, `Parallel` keys inside steps, `Step::effect`, `Description` fields (`ordinal`, `effect`, `resultUsed`, `caught`), `Hook` `Skipped`/`Abort` and run status `3`, v1 durable record format, and `required::check` ordering. |
| `docs/workflow-upgrade-example.md` | Record resolved findings for Q1–Q5 (notably Q4: per-group ordinals eliminate cross-step site shifts). |

---

## 4. Breaking changes & downstream migration guide (for updating `runtara`, `runtara-frontend`, `runtara-cloud`)

Everything below must be applied together when `runtara` bumps its `runtara-compiler` git pin from `4f457dd0` to the new `main` commit.

### 4.1 Summary of breaking changes

| Area | Change | Breaking? | Severity |
|---|---|---|---|
| `runtara-durable-keys::Tables` | `site_group` replaced by `site(&self, id) -> Option<keys::Site>` | **Compile break** | Small (2 impls in `runtara`) |
| `runtara-durable-keys` grammar | Unchanged (`a-z0-9-.~_`, `Frame::passes() -> &[u32]`, `inside() -> [Prefix; 2]`) | **None** | Zero changes in `runtara-core`, `runtara-store-postgres`, `runtara-workflow-api`, `runtara-workflow-sdk`, `mcp` |
| Durable key values | `_e<site>` becomes per-group `_e<ordinal>`; `Parallel` inside a step drops `~<branch>` | **Runtime / test break** | Requires `direct_lowering_tag()` bump (`module-v8` → `module-v9`) + test updates |
| Durable record bytes (`checkpoints.state`) | v0 (`b'v'`/`b'e'` + raw bytes) → v1 (`0x01` + kind + meta + payload); fail-closed on v0 | **Runtime break for cross-epoch replay** | Handled by `module-v9` epoch bump; existing `module-v8` runs finish on their pinned `module-v8` image; zero store/server byte-decoder breaks (`checkpoints.state` is opaque in `runtara`) |
| `runtara-lisp-rt::Hook` | New `Skipped` and `Abort(Vec<u8>)` variants on `Before`/`GroupEnter`/`After` | **Compile break** | Small (2 `Hook` impls in `runtara`) |
| Module `run` status | New status `3` (`Aborted`) alongside `0`/`1`/`2` | **ABI break** | Small (`runtara-lisp-component`, `runtara-component-host/src/lisp_module.rs`) |
| `runtara-lisp-forms::Step` & `tables::Group` | New fields `effect: Option<String>`, `result_used: bool`, `caught: bool` | **Compile break on struct literals** | Small (`lisp_forms.rs`, `ai_agent.rs`; JSON parse is backward-compatible) |
| `NodeIdMap` synthetic IDs & `E152` | Step synthetic counter & IDs decoupled from non-step constructs; normalized `E152` | **Behavioral / snapshot break** | Medium: pinned synthetic-ID tests in `runtara` & `runtara-frontend`; saved dry-run mocks keyed by old synthetic IDs shift; workflows with colliding `foo_bar`/`foo-bar` steps now fail validation with `E152` |
| `DataFlowAnalysis` edges | New edges for tail-position and inline effect steps | **Behavioral (additive)** | Small: check canvas rendering & `flow_projection.rs` tests |
| Prebuilt runtime modules | `runtara_rt_plain.wasm`, `runtara_lisp_component.wasm`, `runtara_lisp_module.wasm` | **Rebuild required** | Run `scripts/build-agent-components.sh` + bump `direct_lowering_tag()` |

### 4.2 Exact `runtara` files to update when bumping the pin

1. **`Cargo.toml` / `Cargo.lock`:**
   - Update all 8 `runtara-compiler` git dependencies (`Cargo.toml:123-133`: `runtara-lisp`, `runtara-lisp-analysis`, `runtara-lisp-forms`, `runtara-lisp-rt`, `runtara-plug-durable`, `runtara-compiler`, `runtara-rt-plain`, `runtara-durable-keys`) to the new commit.
2. **`crates/runtara-lisp-component/src/lib.rs`:**
   - `impl keys::Tables for View<'_>` (`L183-195`): implement `site()` returning `keys::Site { group: site.group, ordinal: site.ordinal }`.
   - `impl Hook for Steps` (`L421-514`): handle `Before::Skipped`, `Before::Abort`, `After::Abort`, `GroupEnter::Skipped` (emit `step_skipped` or skip `step_debug_start`), `GroupEnter::Abort`.
   - Entry `invoke`: handle `rt_failure_status == 3` (`Aborted`) as a permanent, non-retryable abort (and wire cleanly into shadow/dry-run mode).
   - Rebuild `runtara_lisp_component.wasm` via `scripts/build-agent-components.sh`.
3. **`crates/runtara-lisp-module/src/lib.rs`:**
   - Update `impl Hook for Steps` (`L86-148`) for `Skipped` and `Abort`.
   - Rebuild `runtara_lisp_module.wasm` via `scripts/build-agent-components.sh`.
4. **`crates/runtara-component-host/src/lisp_module.rs`:**
   - `impl keys::Tables for ModuleDescription` (`L167-180`): implement `site()` using `Site::ordinal`.
   - Parse `ordinal`, `effect`, `resultUsed`, `caught` in `ModuleDescription::from_json` (`L213-338`).
   - Handle run status `3` (`Aborted`) in module execution.
5. **`crates/runtara-workflows/src/`:**
   - `lisp_forms.rs` & `lisp_forms/ai_agent.rs`: populate `effect: Option<String>` on `Step` struct literals (e.g., `None` for composite AI agent outer step or `Some(...)` for inner calls).
   - `direct_wasm/compile.rs:197-216` & `direct_wasm/compile/tests.rs:43-51`: bump `direct_lowering_tag()` from `module-v8` to **`module-v9`**.
6. **`crates/runtara-server/src/api/services/lisp_module_steps.rs`:**
   - Extend `LispModuleStep` / `LispModuleSite` to preserve `effect`, `result_used`, `caught`, and `ordinal` from `description.json` in `images.metadata["workflow"]["lispModule"]` (ready for `check_upgrade` / `apply_upgrade`).
7. **Pinned tests to update in `runtara`:**
   - **Synthetic node/step IDs:**
     - `crates/runtara-workflows/src/lisp_component.rs` (`L540-760`)
     - `crates/runtara-workflows/tests/lisp_component/mod.rs` (`L1601-1701, 1764-1769`)
     - `crates/runtara-server/src/api/services/lisp_module_steps.rs` (`L333-565`)
     - `crates/runtara-server/src/api/handlers/step_summaries.rs` (`L2209-2252`)
     - `crates/runtara-server/src/workers/execution_engine.rs` (`L4630-4658`)
     - `crates/runtara-dsl/src/lisp_steps/flow_projection.rs` (`L2426-2474`)
     - `crates/runtara-dsl/src/lisp_steps/source_map.rs` (`L76-99`)
     - `crates/runtara-dsl/src/lisp_steps/ui_edits_tests.rs` (`L1484-4153`)
   - **Durability keys (only tests asserting multi-step `_e<N>` or nested `Parallel` `~<branch>`):**
     - `crates/runtara-workflows/tests/lisp_component/mod.rs`
     - `crates/runtara-server/src/api/services/lisp_module_steps.rs` (`L442-443, 558-588`)
     - `crates/runtara-core/src/persistence/checkpoint_scope.rs` (stays valid — grammar unchanged)
   - **Data-flow edges:**
     - `crates/runtara-dsl/src/lisp_steps/flow_projection.rs` (`L2479-2514`, plus add cases for tail-position and inline effect edges).
8. **Generated / frontend artifacts:**
   - Rebuild `runtara_rt_plain.wasm`, `runtara_lisp_component.wasm`, `runtara_lisp_module.wasm` (`scripts/build-agent-components.sh`).
   - Rebuild `runtara-validation-wasm` (`wasm-pack build crates/runtara-validation-wasm --target web`) for `runtara-frontend` (picks up updated `NodeIdMap`, normalized `E152`, and improved `DataFlowEdge`s).
   - Check `runtara-frontend` canvas/studio tests & e2e flows that pin synthetic IDs (`call-N`, `if-N`) or `DataFlowEdge` snapshots.
9. **In-flight runs during deployment (`runtara-cloud`):**
   - No database migration or table truncation is needed!
   - Existing sleeping runs stay pinned to their `module-v8` image and finish cleanly on `module-v8`.
   - New runs compiled after the release use `module-v9` (v1 versioned records + per-group ordinals + stable keys) and are upgradable going forward.
   - Any attempt to check/upgrade a legacy `module-v8` run against a `module-v9` image fails closed cleanly (lowering-tag mismatch / `RECORD_FORMAT_INCOMPATIBLE`).

---

## 5. Verification

In `runtara-compiler` (per `AGENTS.md`):

```sh
cargo fmt --all -- --check
cargo clippy --workspace --all-targets -- -D warnings
cargo clippy --workspace --all-targets --all-features -- -D warnings
cargo test --workspace
```

Plus standalone embedder verification (also covered by `repo-checks`'s `example_embedder` test):

```sh
cd examples/embedder
cargo build --locked -p embedder-runtime-module --target wasm32-unknown-unknown --profile wasm-release
cargo run --locked -p embedder-host -- target/wasm32-unknown-unknown/wasm-release/embedder_runtime_module.wasm
```

Downstream verification once `runtara` bumps the pin:
- `scripts/build-agent-components.sh`
- `cargo fmt --all -- --check`
- `cargo test -p runtara-dsl -p runtara-core -p runtara-component-host -p runtara-workflows -p runtara-server`
- `RUNTARA_AGENT_COMPONENTS_DIR=target/agent-components cargo test -p runtara-workflows --features direct-wasm-integration-tests --test direct_wasm_execute`
- `wasm-pack build crates/runtara-validation-wasm --target web`

---

## 6. Settled decisions

All design questions are resolved:

1. **Duplicate sibling `step_id`s in `GExpr::Parallel`:** actively rejected at compile time in `workflow::compile_kernel_carrying` (`CompileError`), preventing silent key collisions in custom `Forms`.
2. **`result_used` liveness:** strictly conservative with no dead-code elimination (any lexical reference marks `result_used = true`, preserving eager evaluation and error semantics of pure `let` bindings).
3. **`Abort` exit status:** separate `run` status **`3`** (`Aborted`), keeping plug aborts unambiguous and unspoofable by `(fail ...)`.
4. **`Durable::new` strictness:** always fail closed (`Abort`) on unversioned, unknown-version, corrupt, or provenance-mismatched records; no lenient mode.
