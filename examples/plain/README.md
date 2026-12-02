# Plain Runtara Lisp Examples

Self-contained Runtara Lisp workflows (`.rt`) that call no external effects and run on the plain runtime module (`runtara-rt-plain`) via `runtara-lisp-run`.

Every workflow in this directory is paired with test inputs and expected outputs (or errors) in [`cases.json`](cases.json).

## Workflows

| File | Description |
| --- | --- |
| [`01_binary_search.rt`](01_binary_search.rt) | Binary search for `target` in sorted ascending `items`, returning `found`, `index` (when found), and `steps`. |
| [`02_stable_sort.rt`](02_stable_sort.rt) | Stable sort with a custom comparator (descending `score`, then ascending `group`), preserving input order on ties. |
| [`03_group_and_aggregate.rt`](03_group_and_aggregate.rt) | Groups order lines by SKU and by `(sku, warehouse)`, summing quantities and rounding amounts with `runtara.math/round`. |
| [`04_hash_join_diff.rt`](04_hash_join_diff.rt) | Hash join comparing store and ERP quantities by SKU, reporting matched counts, mismatches with deltas, and side-only SKUs. |
| [`05_tree_walk_with_cycles.rt`](05_tree_walk_with_cycles.rt) | Level-by-level walk of a bill-of-materials graph that aggregates leaf part quantities and detects cycles without infinite loops. |
| [`06_levenshtein_distance.rt`](06_levenshtein_distance.rt) | Computes character-level Levenshtein edit distance and normalized similarity using `runtara.string/chars` and `runtara.math/round`. |
| [`07_largest_remainder_allocation.rt`](07_largest_remainder_allocation.rt) | Allocates an integer `total` across weighted lines using exact integer quotients and remainders, failing with `NO_WEIGHT` if all weights are zero. |
| [`08_greedy_fifo_allocation.rt`](08_greedy_fifo_allocation.rt) | Greedy first-in-first-out allocation of stock lots (by `received` date) to orders (by `placed` date), returning allocations, backorders, and remaining stock. |

## Running the Examples

Run any workflow from the repository root with `cargo run -p runtara-lisp-run -- <workflow.rt> --data '<json>'` (pass `--help` for all CLI flags such as `--data-file`, `--runtime`, and `-o`, or add `--release` for faster execution):

```sh
cargo run -p runtara-lisp-run -- --help
```

```sh
cargo run -p runtara-lisp-run -- examples/plain/01_binary_search.rt \
  --data '{"items": [1, 3, 5, 7, 9, 11], "target": 7}'
```

```sh
cargo run -p runtara-lisp-run -- examples/plain/02_stable_sort.rt \
  --data '{"items": [{"name": "a", "group": "x", "score": 2}, {"name": "b", "group": "y", "score": 5}, {"name": "c", "group": "x", "score": 2}, {"name": "d", "group": "x", "score": 5}, {"name": "e", "group": "w", "score": 2}]}'
```

```sh
cargo run -p runtara-lisp-run -- examples/plain/03_group_and_aggregate.rt \
  --data '{"lines": [{"sku": "B-2", "warehouse": "north", "qty": 3, "price": 1.1}, {"sku": "A-1", "warehouse": "south", "qty": 1, "price": 20}, {"sku": "B-2", "warehouse": "north", "qty": 2, "price": 1.1}, {"sku": "A-1", "warehouse": "north", "qty": 4, "price": 19.5}, {"sku": "B-2", "warehouse": "south", "qty": 10, "price": 1}]}'
```

```sh
cargo run -p runtara-lisp-run -- examples/plain/04_hash_join_diff.rt \
  --data '{"store": [{"sku": "A-1", "qty": 5}, {"sku": "B-2", "qty": 0}, {"sku": "C-3", "qty": 7}, {"sku": "A-1", "qty": 2}], "erp": [{"sku": "B-2", "qty": 4}, {"sku": "A-1", "qty": 7}, {"sku": "D-4", "qty": 1}]}'
```

```sh
cargo run -p runtara-lisp-run -- examples/plain/05_tree_walk_with_cycles.rt \
  --data '{"root": "cart", "qty": 2, "parts": {"cart": [{"part": "wheel", "qty": 4}, {"part": "deck", "qty": 1}], "wheel": [{"part": "tyre", "qty": 1}, {"part": "bolt", "qty": 5}], "deck": [{"part": "board", "qty": 3}, {"part": "bolt", "qty": 8}, {"part": "cart", "qty": 1}]}}'
```

```sh
cargo run -p runtara-lisp-run -- examples/plain/06_levenshtein_distance.rt \
  --data '{"a": "kitten", "b": "sitting"}'
```

```sh
cargo run -p runtara-lisp-run -- examples/plain/07_largest_remainder_allocation.rt \
  --data '{"total": 1000, "weights": [{"id": "line-1", "weight": 4999}, {"id": "line-2", "weight": 4999}, {"id": "line-3", "weight": 2500}, {"id": "line-4", "weight": 0}]}'
```

```sh
cargo run -p runtara-lisp-run -- examples/plain/08_greedy_fifo_allocation.rt \
  --data '{"lots": [{"lot": "L2", "sku": "A-1", "qty": 5, "received": "2026-03-04"}, {"lot": "L1", "sku": "A-1", "qty": 4, "received": "2026-03-01"}, {"lot": "L3", "sku": "B-2", "qty": 2, "received": "2026-03-02"}], "orders": [{"order": "O1", "sku": "A-1", "qty": 6, "placed": "2026-03-05"}, {"order": "O2", "sku": "B-2", "qty": 3, "placed": "2026-03-06"}, {"order": "O3", "sku": "A-1", "qty": 5, "placed": "2026-03-07"}]}'
```

## Testing

Verify all 8 workflows against every recorded case in [`cases.json`](cases.json):

```sh
cargo test -p runtara-lisp-run
```
