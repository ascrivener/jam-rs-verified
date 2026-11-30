# jam-hash: the hash functions (GP §3.8)

`crates/jam-hash` holds the hash traits that the other crates take as parameters, and the proved
implementations that discharge their hypotheses.

| Trait (`crates/jam-hash/src/lib.rs`) | jam-lean | Hypothesis (`lean/Bridge/Hash.lean`) | Proved implementation |
|---|---|---|---|
| `jam_hash::Blake2b256` (`hash256`) | `JAM.Blake2b.hash256` ($\mathcal{H}$, Blake2b-256) | `Bridge.HashRefines` | `jam_hash::Blake2b`: `Refines.JamHash.Blake2b.blake2b_hashRefines` |
| `jam_hash::Keccak256` (`keccak256`) | `JAM.Keccak.keccak256` ($\mathcal{H}_K$, Keccak-256) | `Bridge.KeccakRefines` | `jam_hash::Keccak`: `Refines.JamHash.Keccak.keccak_keccakRefines` |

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

**Tests (Blake2b).** `cargo test` checks two RFC known answers and every length from 0 to 520 against the
`blake2` crate (a dev-dependency, used only as a test oracle). The differential test (`blake2b256`
cases, `crates/jam-difftest/src/hash.rs`) checks the compiled Rust against both the generated Lean
and jam-lean's own `JAM.Blake2b.hash256` at the block boundaries and random lengths.

## Keccak-256

| Rust (`crates/jam-hash/src/keccak.rs`) | jam-lean (`JAM/Keccak.lean`) | Theorem (`lean/Refines/JamHash/Keccak.lean`) |
|---|---|---|
| `rotl` | `rotl` | `rotl_spec` |
| `theta` (three loops) | θ in `round` (`Spec.Keccak.theta`) | `theta_loop0_spec`, `theta_loop1_spec`, `theta_loop2_spec`, `theta_spec` |
| `rho_pi` (nested loops) | ρ∘π in `round` (`Spec.Keccak.rhoPi`) | `rho_pi_loop0_loop0_spec`, `rho_pi_loop0_spec`, `rho_pi_spec` |
| `chi` | χ in `round` (`Spec.Keccak.chi`) | `chi_loop_spec`, `chi_spec` |
| `round` | `round` (with ι) | `round_spec` |
| `permute` | `permuteLanes` | `permute_loop_spec`, `permute_spec` |
| `lane`, `absorb` | `absorbLanes` | `lane_spec`, `absorb_loop_spec`, `absorb_spec` |
| `full_block`, `last_block` | the sponge's blocks and its padded last block | `full_block_spec`, `last_block_spec` |
| `keccak256` | `keccak256` = `sponge256 0x01` | **`keccak256_spec`** |
| `impl Keccak256 for Keccak` | | **`keccak_keccakRefines`** |

**`Refines.JamHash.Keccak.keccak256_spec`** (no hypotheses): for every input slice `m`, the Rust
`keccak256 m` returns, without panicking, an array `b` with
`byteArr b = JAM.Keccak.keccak256 (byteArr m)`. It terminates.

**`Refines.JamHash.Keccak.keccak_keccakRefines`**: the `Keccak` instance of `Keccak256` satisfies
`Bridge.KeccakRefines`, so a theorem taking a `Keccak256` instance with that hypothesis holds for it
with no hash hypothesis.

**Bridges and Spec layer.** As for Blake2b: only `Bridge.byteArr` in the statement; the proof
internals of `Refines.JamHash.Blake2b` (`toU`, `vec`) are reused. jam-lean is used only through
`lean/Spec/Keccak.lean`: `rc_eq`, `rotations_eq`, `rotl_eq`, `round_eq` (the round's `for` loops as
folds of named steps `theta`, `rhoPi`, `chi`), `permuteLanes_eq`, `absorbLanes_eq` and
`keccak256_eq`, each proved once by unfolding.

**What it does not prove.** SHA3-256 (jam-lean's `sha3_256`, FIPS padding; block import does not use
it), speed or constant-time behaviour.

**Tests (Keccak).** `cargo test` checks three Keccak-256 known answers and SHA3-256("abc") (FIPS 202),
which shares the permutation. The differential test (`keccak256` cases) checks the compiled Rust
against both the generated Lean and jam-lean's own `JAM.Keccak.keccak256` at the rate boundaries
(134 to 137, 271 to 273 octets, ...) and random lengths up to 600.

## SHAKE128

`crates/jam-hash/src/shake.rs`: `shake128(msg, n) -> Vec<u8>`, FIPS 202 SHAKE128 (rate 168, domain bits
0x1F, padding 0x80), squeezing `n` octets. It mirrors jam-lean's `JamCrypto.Ring.shake128`
(`JamCrypto/RingTranscript.lean`) step by step, and reuses the proved Keccak-f[1600] of `keccak.rs`
(`permute`). The rate-168 block functions (`lane`, `absorb`, `full_block`, `last_block`) are
separate from Keccak-256's rate-136 ones, so `keccak256_spec` is unchanged. The number of squeeze
blocks is computed as `n / 168` plus one if `n % 168 ≠ 0`, which cannot overflow.

The `Shake128` trait (`fn shake128(m: &[u8], n: usize) -> Vec<u8>`) is the parameter the ring-proof
verifier takes; `Shake` implements it.

**`Refines.JamHash.Shake.shake128_spec`** (no hypotheses): for every input slice `msg` and output
length `n`, `shake128 msg n` returns, without panicking, `v` with
`bytes v = JamCrypto.Ring.shake128 (sbytes msg) n.val`.

**`Refines.JamHash.Shake.shake_shake128Refines`**: the `Shake` instance satisfies
`Bridge.Shake128Refines` (`lean/Bridge/Hash.lean`), so every theorem taking a `Shake128` instance with
that hypothesis holds for it. This is also the hypothesis's satisfiability witness.

**Bridges.** Only `Bridge.bytes` and `Bridge.sbytes` (octet by octet; injective).

**Spec layer.** `lean/Spec/Shake128.lean`:
- `shake128_eq` restates jam-lean's loops as folds (`sqOctet`, `sqBlock` for the squeeze);
- `absorbAll_eq` gives the full-block absorption on 25 lanes;
- `absorb_toArray` and `permute_toArray` relate jam-lean's array-based `absorb`/`permute` to the
  lane vectors (`absorbV`, `permuteLanes`).

**What it does not prove.** The ring transcript or ring verification that use SHAKE128.

**Tests (SHAKE128).** `cargo test` checks two FIPS 202 sample values, that longer outputs extend
shorter ones across squeeze blocks, and messages at the rate boundary. Difftest tag `shake128`:
messages of 0–337 octets around the rate boundaries with outputs of 0–337 octets around the squeeze
boundaries, then random messages and lengths, checked against both the generated `shake128` and
jam-lean's `JamCrypto.Ring.shake128`.
