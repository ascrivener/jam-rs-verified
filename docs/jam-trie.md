# jam-trie: state Merklization (GP Appendix D)

| Rust (`crates/jam-trie`) | jam-lean | Theorem (`lean/Refines/JamTrie.lean`) |
|---|---|---|
| `jam_trie::branch` | `JAM.Trie.branch` ($B$, GP D.2) | `Refines.JamTrie.branch_spec` |
| `jam_trie::leaf` | `JAM.Trie.leaf` ($L$, GP D.2), for any `Blake2b256` instance refining $\mathcal{H}$ | `Refines.JamTrie.leaf_spec`, `Refines.JamTrie.leaf_model` |
| `jam_trie::bit` | `JAM.Trie.bit` (bits most significant first, GP §3) | `Refines.JamTrie.bit_spec` |
| `jam_trie::merkle` | `JAM.Trie.merkle` ($M$, GP D.2), any fuel and depth | `Refines.JamTrie.merkle_spec` |
| `jam_trie::root` | `JAM.Trie.merkle 248 0` of the entries, in order | `Refines.JamTrie.root_spec`, `Refines.JamTrie.root_model` |
| `jam_trie::root`, entries in key order | `JAM.Trie.root` of the dictionary they list | `Refines.JamTrie.root_dict_spec` |
| `jam_trie::SortedEntries::from_sorted` | keeps exactly the entries in strictly ascending key order, else `None` | `Refines.JamTrie.from_sorted_spec` |
| `jam_trie::root_sorted` | `JAM.Trie.root` of the dictionary, for every `SortedEntries` built by `from_sorted` | `Refines.JamTrie.root_sorted_spec`, `Refines.JamTrie.root_sorted_model` |

Each theorem says the function returns without panicking and equals jam-lean's, read through the
bridge `Bridge.octets` (an Aeneas `u8` list as `List UInt8`, proved injective by
`Bridge.octets_injective`). `branch_spec` and `bit_spec` have no hypotheses.

**Keys.** Trie keys are `[u8; 31]` in Rust, so the theorems cover jam-lean's definitions on
31-octet keys, the paper's state keys $\mathbb{B}_{31}$ (GP §D.1). jam-lean's functions also accept
other key lengths; those are not covered.

**Hashes are parameters.** The Rust takes the hash through the trait `jam_hash::Blake2b256`.
`leaf_spec`, `merkle_spec`, `root_spec`, `root_dict_spec` and `root_sorted_spec` assume
`Bridge.HashRefines inst.hash256`: the instance returns exactly `JAM.Blake2b.hash256` of every
input, without panicking. For the proved Rust Blake2b-256, `jam_hash::Blake2b`, that is a theorem
(`Refines.JamHash.Blake2b.blake2b_hashRefines`, docs/jam-hash.md), so `leaf_blake2b`,
`root_blake2b`, `root_dict_blake2b` and `root_sorted_blake2b` hold with no hash hypothesis.
`leaf_model`, `root_model` and `root_sorted_model` apply the theorems to `Bridge.model` (jam-lean's
own hash) as well.

**$M$ and its fuel.** $M$ is refined as jam-lean defines it, with fuel and a depth counter:
`merkle_spec` holds for every fuel and depth, given indices in bounds and `depth + fuel ≤ usize::MAX`
(both supplied by `root`), and `root` uses fuel 248 as `JAM.Trie.root` does. That fuel 248 suffices
for the paper's unbounded $M$ on distinct 31-octet keys is **not** proved here. The Rust passes
children as index vectors into the entry slice (`select`), since Aeneas does not translate vectors
of references. `root_spec` covers any list of entries, duplicates included.

**Dictionaries.** `root_dict_spec` equates `root` with `JAM.Trie.root` of the dictionary when the
keys are strictly ascending in the map's order (`KeysAscending`), using
`Spec.toList_ofList_of_sorted_keys`. The checked newtype `SortedEntries` carries that invariant: its
field is private and it is built only by `from_sorted` (or `empty`); `from_sorted_spec` proves it
returns the entries exactly when their keys are strictly ascending, and `None` otherwise, so
`root_sorted_spec` has no order hypothesis. The entry view `Refines.JamTrie.entry` (key and value
as octets) is injective (`entry_injective`).

**Tests.** `cargo test` checks the node layouts. The differential test
(`crates/jam-difftest/src/trie.rs`, `lean/DiffTest/JamTrie.lean`) runs `branch`, `leaf` (every
value length up to 70, both leaf kinds) and `bit` (every index up to 300) on boundary and
pseudo-random inputs; it hashes with the proved `jam_hash::Blake2b` on the Rust side and jam-lean's
Blake2b on the Lean side, so it also checks one against the other. It also runs `root` on up to 12 entries
whose keys often share long prefixes or coincide, and `from_sorted` on the same entries as drawn,
sorted and reversed. `cargo test` checks `root` and `root_sorted` against the davxy trie vectors
(v0.8.0, fetched by `scripts/fetch-vectors.sh`), using each key's first 31 octets as jam-lean's trie
test does, checks that `from_sorted` rejects each vector's entries reversed, and has a unit test for
each rejection alone (descending keys; a repeated key).

**Mutation testing.** `cargo mutants` (the mutants workflow) leaves one surviving mutant in
`jam-trie`, and it is equivalent: in `key_lt`, `a[i] < b[i]` → `a[i] <= b[i]`. That comparison runs
only when `a[i] != b[i]`, where `<` and `<=` agree, so no input can tell them apart. The mutants
`fuel - 1` → `fuel + 1` / `fuel / 1` in `merkle`'s two recursive calls are caught by
`merkle_fuel_left` and `merkle_fuel_right`, one test per call: two entries that separate only past
the fuel must give $\mathcal{H}(B(\zerohash, \zerohash))$.
