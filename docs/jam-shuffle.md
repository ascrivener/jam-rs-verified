# jam-shuffle: the Fisher–Yates shuffle (GP Appendix F)

| Rust (`crates/jam-shuffle`) | jam-lean | Theorem (`lean/Refines/JamShuffle.lean`) |
|---|---|---|
| `jam_shuffle::shuffle` | `JAM.Shuffle.shuffle` ($\mathcal{F}$, GP F.1) | `Refines.JamShuffle.shuffle_spec` |
| `jam_shuffle::seq_from_hash` | `JAM.Shuffle.seqFromHash` ($\mathcal{Q}_l$, GP F.3), for any `Blake2b256` instance refining $\mathcal{H}$ | `Refines.JamShuffle.seq_from_hash_spec` |
| `jam_shuffle::shuffle_hash` | `JAM.Shuffle.shuffleHash` ($\mathcal{F}(\mathbf{s}, h)$, GP F.3), likewise | `Refines.JamShuffle.shuffle_hash_spec` |

`shuffle_spec` says `shuffle` returns without panicking and equals jam-lean's $\mathcal{F}$, with no
hypotheses. Its entropy is a `u32` slice, so it covers jam-lean's $\mathcal{F}(\mathbf{s}, \mathbf{r})$
for every $\mathbf{r}$ whose entries are below $2^{32}$, which is what $\mathcal{Q}_l$ produces.

**Hashes are parameters.** The Rust takes the hash through the trait `jam_hash::Blake2b256`, and
`seq_from_hash_spec` and `shuffle_hash_spec` assume the instance computes jam-lean's function: they
hold for every instance whose `hash256` returns, on every input and without panicking, exactly
`JAM.Blake2b.hash256` (`Bridge.HashRefines`, `lean/Bridge/Hash.lean`), and for every `h` with
`|h| + 4 ≤ usize::MAX`. For the proved Rust Blake2b-256, `jam_hash::Blake2b`, the hypothesis is a
theorem (`Refines.JamHash.Blake2b.blake2b_hashRefines`, docs/jam-hash.md), so
`Refines.JamShuffle.seq_from_hash_blake2b` and `shuffle_hash_blake2b` hold with no hash hypothesis.
`Bridge.hashRefines_model` (jam-lean's own hash) also satisfies it (`shuffle_hash_model`). The tests
and the differential test use `jam_hash::Blake2b`; the differential test's Lean side uses jam-lean's
Blake2b. `cargo test` runs the davxy shuffle vectors (v0.8.0, vendored in
`crates/jam-shuffle/tests/vectors`).

**Mutation testing.** `cargo mutants` (the `mutants` workflow) leaves 6 surviving mutants in this
crate. All are in `seq_from_hash`'s counter octets $\mathcal{E}_4(\lfloor i/8 \rfloor)$, and the tests cannot catch them:
- 4 are equivalent: `% 256` → `+ 256` in each of the four octets. The value is cast with `as u8`,
  which keeps only the low 8 bits, so adding 256 changes nothing.
- 2 change only octet 3: `q / 16777216 % 256` with `%` → `/`, or `/` → `*`. That octet is nonzero
  only for $i \ge 2^{27}$, so a test would need a sequence of over 134 million elements.
  `Refines.JamShuffle.seq_from_hash_spec` covers them: it equates the function, as written, with
  jam-lean's `seqFromHash` for every `l`.

Octets 0 to 2 are tested by `seq_counter_octets`, up to $\lfloor i/8 \rfloor = 2^{16} + 1$.
