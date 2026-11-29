# jam-collections: ordered maps, sets and sorting

jam-lean's state holds dictionaries as `Std.ExtTreeMap` and sets as `Std.ExtTreeSet` (accounts,
storage, preimages, χ, statistics), and several paper steps sort or deduplicate a sequence. Aeneas
models neither std's `BTreeMap`/`BTreeSet` nor `slice::sort`, so this crate provides them in provable
Rust:

- `SortedMap<K, V>`, entries in strictly ascending key order;
- `SortedSet<K>`, elements in strictly ascending order;
- `merge_sort` and `sort_dedup`.

The fields of the map and set are private.

| Rust (`crates/jam-collections`) | Std / jam-lean | Theorem (`lean/Refines/JamCollections.lean`, namespace `Refines.JamCollections`) |
|---|---|---|
| `SortedMap::empty` | `∅` | `sortedMap_empty_spec` |
| `SortedMap::from_sorted` | `Some v` iff the keys are strictly ascending, else `None` | `sortedMap_from_sorted_spec` |
| `SortedMap::get` | `m[k]?` | `sortedMap_get_spec` (instance: `sortedMap_get_octets32`) |
| `SortedMap::contains` | `m.contains k` | `sortedMap_contains_spec` |
| `SortedMap::insert` | `m.insert k v` | `sortedMap_insert_spec` (instance: `sortedMap_insert_u32`) |
| `SortedMap::remove` | `m.erase k`, plus whether `k` was present | `sortedMap_remove_spec` (instance: `sortedMap_remove_octets32_bytes`) |
| `SortedMap::len`, `is_empty` | `m.size`, `m.isEmpty` | `sortedMap_len_spec`, `sortedMap_is_empty_spec` |
| `SortedMap::as_slice` (iteration) | `m.toList` (so `keys`, `values`, folds) | `sortedMap_as_slice_spec` |
| `SortedSet::empty`, `from_sorted`, `contains`, `insert`, `remove`, `len`, `is_empty`, `as_slice` | `∅`, …, `s.contains k`, `s.insert k`, `s.erase k`, `s.size`, `s.isEmpty`, `s.toList` | `sortedSet_empty_spec`, `sortedSet_from_sorted_spec`, `sortedSet_contains_spec`, `sortedSet_insert_spec` (instance: `sortedSet_insert_octets32`), `sortedSet_remove_spec`, `sortedSet_len_spec`, `sortedSet_is_empty_spec`, `sortedSet_as_slice_spec` |
| `SortedSet::from_vec` | `ExtTreeSet.ofList v` | `sortedSet_from_vec_spec` |
| `merge_sort` | `List.mergeSort` (order `leK`: not above) | `merge_sort_spec` |
| `sort_dedup` | `l.eraseDups.mergeSort`, as in `JAM.Accumulation` | `sort_dedup_spec` (instance: `sort_dedup_u32`; `leK_nat`: on `Nat`, `leK` is mergeSort's default `≤`) |
| the `Key` instances | `u32` ↦ `Nat`, `[u8; 32]` ↦ `List UInt8` (lexicographic) | `u32_keyRefines`, `octets32_keyRefines` |

Each theorem says the function returns without panicking. Read through the bridges, its result is
the Std operation's result, and the result keeps the invariant.

**Bridges** (`lean/Bridge/JamCollections.lean`). The key and value bridges `bk`, `bv` are
parameters. The instances are:

- `u32Nat`: a `u32` as its `Nat` value;
- `octets32`: a `[u8; 32]` as its octets, `List UInt8`.

Both are logic-free and proved injective (`u32Nat_injective`, `octets32_injective`).

`sortedMap bk bv m` is `ExtTreeMap.ofList` of the bridged entries, and `sortedSet bk s` is
`ExtTreeSet.ofList`. These use CLAUDE.md's ofList-under-invariant exception: `ofList` forgets order
and duplicates, so the bridges are injective only on values satisfying the invariant (`MapInv` /
`SetInv`: bridged keys strictly ascending in `compare`). Injectivity under that invariant is proved,
for injective `bk` and `bv`, by `sortedMap_injective` and `sortedSet_injective`. On such values,
`toList` of the bridge is exactly the Rust sequence (`sortedMap_toList`, `sortedSet_toList`).

**The invariant is discharged for every value the API builds.**

- `empty`, `from_sorted` and `from_vec` establish it.
- `insert` and `remove` preserve it (each theorem's `MapInv`/`SetInv` conclusion).
- `mapBuilt_inv` and `setBuilt_inv` state it for every value derived from `empty`/`from_sorted`
  (and `from_vec`) by `insert`/`remove`: the inductive predicates `MapBuilt` and `SetBuilt`.

**Hypotheses** (all in README's preconditions table):

- `KeyRefines inst bk`: the Rust `key_cmp` returns `compare (bk a) (bk b)`, without panicking.
  - Proved for both instances (`u32_keyRefines`, `octets32_keyRefines`).
  - The instance corollaries apply the theorems to them.
- `CloneTotal cv`, only for `SortedMap::remove`: the value type's `clone` does not fail.
  - Aeneas models no shrinking `Vec` operation but `resize`. It models no `pop`, `truncate`,
    `remove`, `swap_remove`, `split_off` or `into_iter`. `resize` takes a placeholder element and
    drops it when shrinking.
  - So `remove` moves the entry to the end by adjacent swaps, clones an entry's value as the
    placeholder, and `resize`s. The clone's value is never used.
  - Witnesses: `cloneTotal_vec_u8` (`Vec<u8>` values) and `cloneTotal_u32`.
    `sortedMap_remove_octets32_bytes` applies the theorem to the first.
  - Set `remove` copies a key as the placeholder and has no such hypothesis.
- `hcap`, only for `insert`: the collection has fewer than `usize::MAX` elements, so `Vec::push` /
  `Vec::insert` can grow it. This is a physical memory bound, not discharged.
- The target key type needs `Ord` with `TransCmp` and `LawfulEqCmp` instances, and `BEq` with
  `LawfulBEq`. `Nat` and `List UInt8` have all of these.

**Not proved / not provided.**

- Complexity: lookups are binary searches (O(log n)), `insert`/`remove` are O(n) shifts, and
  `merge_sort` is O(n log n). Nothing here proves these bounds.
- Not yet provided:
  - `filter`, `fold`, `union` and `diff`, all derivable from `as_slice`/`toList`;
  - sorting with a custom comparator (`JAM.Safrole`);
  - order-preserving `eraseDups` (`JAM.Statistics`, `JAM.Refine`);
  - pair keys (`Nat × List UInt8`, `Provisions`);
  - key types other than `u32` and `[u8; 32]`.
- The theorems are about Std's `ExtTreeMap`/`ExtTreeSet`, which jam-lean's state uses directly. No
  jam-lean definition is unfolded, and the `Spec` layer here (`lean/Spec/JamCollections.lean`) is
  about Std alone.

**Tests.**

- `cargo test`:
  - randomized comparisons of map, set and sort against std's `BTreeMap`, `BTreeSet` and `sort`
    (test-only);
  - insert at each position (empty, end, front, middle, replace);
  - removal of the first, last and only element;
  - a unit test for each `from_sorted` rejection alone (a repeated key; a descending pair), for both
    maps and sets.
- The differential test (`crates/jam-difftest/src/collections.rs`,
  `lean/DiffTest/JamCollections.lean`):
  - replays random operation sequences on a `SortedMap<u32, u32>` and a `SortedSet<[u8; 32]>`
    (hashes differing late or early), comparing every result and the final contents;
  - runs `merge_sort`/`sort_dedup`;
  - runs `from_sorted` on accepted inputs and on each rejection path alone.
- `cargo mutants --package jam-collections`: 187 mutants, all caught (148 by tests, 15 by timeout),
  24 unviable, none surviving.
