# jam-hash: the hash functions (GP §3.8)

`crates/jam-hash` holds the hash traits that the other crates take as parameters, and the proved
implementations that discharge their hypotheses.

| Trait (`crates/jam-hash/src/lib.rs`) | jam-lean | Hypothesis (`lean/Bridge/Hash.lean`) | Proved implementation |
|---|---|---|---|
| `jam_hash::Blake2b256` (`hash256`) | `JAM.Blake2b.hash256` ($\mathcal{H}$, Blake2b-256) | `Bridge.HashRefines` | `jam_hash::Blake2b`: `Refines.JamHash.Blake2b.blake2b_hashRefines` |
| `jam_hash::Keccak256` (`keccak256`) | `JAM.Keccak.keccak256` ($\mathcal{H}_K$, Keccak-256) | `Bridge.KeccakRefines` | to come |

SHA-512's trait (`Sha512`, hypothesis `Bridge.Sha512Refines`) moves here from `jam-crypto-field`,
with its proved implementation, in a later change.

## Blake2b-256

| Rust (`crates/jam-hash/src/blake2b.rs`) | jam-lean (`JAM/Blake2b.lean`) | Theorem (`lean/Refines/JamHash/Blake2b.lean`) |
|---|---|---|
| `rotr` | `rotr` | `rotr_spec` |
| `mix` | `mix` ($G$) | `mix_spec` |
| `round` | one iteration of `compress`'s loop (`Spec.Blake2b.roundWith`) | `round_spec` |
| `word`, `words` | `words` | `word_spec`, `words_spec` |
| `compress` | `compress` ($F$) | `compress_spec` (and the round loop, `compress_loop_spec`) |
| `block_at` | `msg.extract (128k) (128k + 128)` | `block_at_spec` |
| `hash256` | `hash 32` = `hash256` | **`hash256_spec`** |
| `impl Blake2b256 for Blake2b` | | **`blake2b_hashRefines`** |

**`Refines.JamHash.Blake2b.hash256_spec`** (no hypotheses): for every input slice `m`, the Rust
`hash256 m` returns, without panicking, an array `b` with `byteArr b = JAM.Blake2b.hash256 (byteArr m)`.
The function terminates (an `ok` result), so the generated loops' `partial_fixpoint` costs
nothing here.

**`Refines.JamHash.Blake2b.blake2b_hashRefines`**: the `Blake2b` instance of `Blake2b256` satisfies
`Bridge.HashRefines`. Every theorem that takes a `Blake2b256` instance with that hypothesis
therefore holds, with no hash hypothesis, for this instance. (The consumers move from their own
`Hasher` traits to `Blake2b256`, with such corollaries, in their own changes.)

**Bridges.** Only `Bridge.byteArr` (Aeneas `u8` list → `ByteArray`, octet by octet; injective,
`Bridge.byteArr_injective`). Inside the proof, `toU` reads an Aeneas `u64` as a `UInt64` (the same
bit vector) and `vec` an array of them as a `Vector`; they are proof internals and appear in no
theorem statement outside the file's helper lemmas.

**Spec layer.** The proof uses jam-lean only through `lean/Spec/Blake2b.lean`: `iv_eq`, `sigma_eq`,
`rotr_eq`, `mix_eq`, `words_getElem`, `compress_eq` (the loop as a fold of `roundAt`) and
`hash256_eq` (`blocks` inlined), each a restatement proved once by unfolding.

**What it does not prove.** Blake2b with other digest lengths or a key (block import uses neither),
anything about speed or constant-time behaviour.

**Written for the proof.** The Rust follows `docs/binary-friendly.md`: plain loops, `u64`
`wrapping_add`, explicit shifts (no `rotate_right`), no SIMD. `block_at`'s bound is written
`j < |msg| - lo` rather than `lo + j < |msg|`, so that no addition can overflow even for a slice within
128 octets of `usize::MAX`; the theorem covers every slice.

**Tests.** `cargo test` checks two RFC known answers and every length from 0 to 520 against the
`blake2` crate (a dev-dependency, used only as a test oracle). The differential test (`blake2b256`
cases, `crates/jam-difftest/src/hash.rs`) checks the compiled Rust against both the generated Lean
and jam-lean's own `JAM.Blake2b.hash256` at the block boundaries and random lengths.
