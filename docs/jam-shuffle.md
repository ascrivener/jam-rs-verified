# jam-shuffle: the Fisher–Yates shuffle (GP Appendix F)

| Rust (`crates/jam-shuffle`) | jam-lean | Theorem (`lean/Refines/JamShuffle.lean`) |
|---|---|---|
| `jam_shuffle::shuffle` | `JAM.Shuffle.shuffle` ($\mathcal{F}$, GP F.1) | `Refines.JamShuffle.shuffle_spec` |
| `jam_shuffle::seq_from_hash` | `JAM.Shuffle.seqFromHash` ($\mathcal{Q}_l$, GP F.3), for any `Hasher` refining $\mathcal{H}$ | `Refines.JamShuffle.seq_from_hash_spec` |
| `jam_shuffle::shuffle_hash` | `JAM.Shuffle.shuffleHash` ($\mathcal{F}(\mathbf{s}, h)$, GP F.3), likewise | `Refines.JamShuffle.shuffle_hash_spec` |

`shuffle_spec` says `shuffle` returns without panicking and equals jam-lean's $\mathcal{F}$, with no
hypotheses. Its entropy is a `u32` slice, so it covers jam-lean's $\mathcal{F}(\mathbf{s}, \mathbf{r})$
for every $\mathbf{r}$ whose entries are below $2^{32}$, which is what $\mathcal{Q}_l$ produces.

**Hashes are parameters.** The Rust takes the hash through the trait `jam_shuffle::Hasher`, and
`seq_from_hash_spec` and `shuffle_hash_spec` assume the instance computes jam-lean's function: they
hold for every `Hasher` whose `hash256` returns, on every input and without panicking, exactly
`JAM.Blake2b.hash256` (`Bridge.HashRefines`, `lean/Bridge/Hash.lean`), and for every `h` with
`|h| + 4 ≤ usize::MAX`. The hypothesis is consistent: `Spec.Blake2b.hash256_size` proves
$\mathcal{H}$ always yields 32 octets, and `Bridge.hashRefines_model` is an instance satisfying it.
No Blake2b implementation is verified here. The tests use the `blake2` crate
(a dev-dependency); the differential test checks it against jam-lean's Blake2b. `cargo test` runs
the davxy shuffle vectors (v0.8.0, vendored in `crates/jam-shuffle/tests/vectors`).
