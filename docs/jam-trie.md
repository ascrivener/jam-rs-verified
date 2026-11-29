# jam-trie: state Merklization (GP Appendix D)

| Rust (`crates/jam-trie`) | jam-lean | Theorem (`lean/Refines/JamTrie.lean`) |
|---|---|---|
| `jam_trie::branch` | `JAM.Trie.branch` ($B$, GP D.2) | `Refines.JamTrie.branch_spec` |
| `jam_trie::leaf` | `JAM.Trie.leaf` ($L$, GP D.2), for any `Hasher` refining $\mathcal{H}$ | `Refines.JamTrie.leaf_spec`, `Refines.JamTrie.leaf_model` |
| `jam_trie::bit` | `JAM.Trie.bit` (bits most significant first, GP §3) | `Refines.JamTrie.bit_spec` |

Each theorem says the function returns without panicking and equals jam-lean's, read through the
bridge `Bridge.octets` (an Aeneas `u8` list as `List UInt8`, proved injective by
`Bridge.octets_injective`). `branch_spec` and `bit_spec` have no hypotheses.

**Keys.** Trie keys are `[u8; 31]` in Rust, so the theorems cover jam-lean's definitions on
31-octet keys, the paper's state keys $\mathbb{B}_{31}$ (GP §D.1). jam-lean's functions also accept
other key lengths; those are not covered.

**Hashes are parameters.** The Rust takes the hash through the trait `jam_trie::Hasher` (the same
shape as `jam_shuffle::Hasher`). `leaf_spec` assumes `Bridge.HashRefines inst.hash256`: the instance
returns exactly `JAM.Blake2b.hash256` of every input, without panicking. `leaf_model` applies it to
`Bridge.model` (jam-lean's own hash), so the hypothesis is satisfiable. No Blake2b implementation
is verified here.

**Tests.** `cargo test` checks the node layouts. The differential test
(`crates/jam-difftest/src/trie.rs`, `lean/DiffTest/JamTrie.lean`) runs `branch`, `leaf` (every
value length up to 70, both leaf kinds) and `bit` (every index up to 300) on boundary and
pseudo-random inputs; it hashes with the `blake2` crate on the Rust side and jam-lean's Blake2b on
the Lean side, so it also checks one against the other.
