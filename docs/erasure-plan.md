# jam-erasure: plan (deferred, 2026-11-29)

Status: work in progress on branch `claude/erasure-wip`, deferred while the PVM milestone goes first.
The parent approved this plan as written: option (a) for the import, and the `2v ≤ usize::MAX`
hypothesis. **No proofs exist yet.**

## What's on the branch

- `crates/jam-erasure`: GP v0.8.1 Appendix H in Aeneas-translatable Rust. It mirrors jam-lean's
  `JAM/Erasure.lean` function by function (`lagrange`, `interpolate`, `encode_with`,
  `encode_weights`, `encode`, `recover`, `original_shards`, `padded_shards`, `code_index`),
  including the `getD … 0` reads.
  - Field elements are `u16`, so the GF theorems will need no hypotheses.
  - Unit tests: `gf_mul` against an independent carry-less reference; `gf_inv` for every nonzero
    value (with `gf_inv 0 = 1`, as in jam-lean); the Cantor bijection on all 2¹⁶ words; d, d′ and
    g(j); a roundtrip; each `recover` rejection on its own.
  - `tests/erasure_vectors.rs` runs the davxy erasure vectors v0.8.0 (tiny and full, vendored in
    `tests/vectors`) as jam-lean's `Tests/ErasureTest.lean` does. All pass, in about 30 s in debug
    builds.
- `lean/Generated/JamErasure`: the Aeneas output. It builds, and it uses no standard-library
  axioms (only `Vec` new/push/len/index and `Slice.is_empty`). Loops are `partial_fixpoint`.
- Difftest: `crates/jam-difftest/src/erasure.rs` and `lean/DiffTest/JamErasure.lean`. Locally,
  59,707 cases with 0 failures, in about 50 s.
- Shared-file lines: `Cargo.toml` members, the `scripts/extract.sh` CRATES list, and the
  `lean/DiffTest.lean` checker list.

Aeneas restrictions found on the way (the code is already shaped around them):
- no `return` inside nested loops, nor inside a loop in a function with code after the loop. Such
  checks are split into helpers (`repeated_later`, `distinct`, `all_below_and_of_length`);
- an internal join failure (`match_symbolic_with_other`) on a loop whose body was a nested `if`
  with an `if`-expression. `original_shards` is therefore written as "last candidate found"
  (candidates are visited in increasing order). Its proof needs the small lemma that
  `foldl max 0` of an increasing filtered range is its last element.

## Field arithmetic method

jam-lean's `GF.mul` and `GF.inv` read 65535-entry exp/log tables built by loops, and
`toField`/`ofField` read 65536-entry tables. The Rust does not build tables:
- `gf_mul` is shift-and-add, exactly ErasureProofs' `gmul`;
- `gf_inv a` is a^65534 by square-and-multiply, with `gf_inv 0 = 1`;
- `to_field` and `of_field` are the 16-column linear maps `lin cantorC` and `lin cantorInvC`.

`lean/Spec/JamErasure.lean` will prove that jam-lean's ops equal these on every 16-bit input. The
proofs use ErasureProofs (`φ_mul`, `φ_inv`, `φ_gmul`, `φ_gpow`, `φ_injOn`, `toField_eq`,
`lin_inv_lin`, `cantor_check₂`, `ofField_toField`, `logTable_zero`, `expTable_get`). Refines
never unfolds jam-lean.

## Importing jam-lean's ErasureProofs

- At the current pin (224d892) jam-lean's `proofs/` package is on Lean/Mathlib v4.36.0-rc1, and it
  fails against our Mathlib (v4.36.0, fc4f59e). One API change breaks it: the argument order of
  `orderOf_eq_of_pow_and_pow_div_prime` at `ErasureProofs/Field.lean:336`.
- At jam-lean 8525c994 (#359, toolchain to v4.36.0 stable) it builds against our Mathlib and our
  jam-lean model, in about 30 s. `#print axioms` on `recover_encode`, `φ_mul` and `toField_eq` gives
  only propext, Classical.choice and Quot.sound. `JAM/Erasure.lean` is identical at 224d892 and
  at 8525c994.
- **Plan (a):** bump the jam-lean pin to ≥ 8525c994 in its own PR. Then apply
  `docs/erasure-jam-proofs.patch`: a `require «jam-proofs» … / "proofs"` at the same rev, plus one
  manifest entry. The require must come **before** `require aeneas`: Lake gives later requires
  precedence for shared dependencies, and otherwise jam-proofs's rc1 Mathlib wins.

## Theorem statements (approved)

These go in `Refines.JamErasure`, as ⦃⦄ triples like jam-shuffle's:

- `gf_add_spec (a b : U16) : gf_add a b ⦃ r => r.val = GF.add a.val b.val ⦄`
- `gf_mul_spec (a b : U16) : gf_mul a b ⦃ r => r.val = GF.mul a.val b.val ⦄`
- `gf_inv_spec (a : U16) : gf_inv a ⦃ r => r.val = GF.inv a.val ⦄`, including a = 0
- `to_field_spec`, `of_field_spec`: the same shape, with `toField` and `ofField`
- `lagrange_spec (src tgt : Slice Usize) : lagrange src tgt ⦃ m => Bridge.weights m = JAM.Erasure.lagrange (nats src) (nats tgt) ⦄`.
  No hypotheses; it is exact even for duplicate sources.
- `interpolate_spec (m : Slice (Vec U16)) (w : Slice U16) : interpolate m w ⦃ r => Bridge.words r = JAM.Erasure.interpolate (Bridge.weightsS m) (Bridge.wordsS w) ⦄`.
  No hypotheses.
- `original_shards_spec (v : Usize) : … d.val = originalShards v.val`
- `padded_shards_spec (d) (h : 2 * d.val ≤ Usize.max) : … = paddedShards d.val`
- `code_index_spec (d j) (hd : 2 * d.val ≤ Usize.max) (h : j.val + (paddedShards d.val - d.val) ≤ Usize.max) : … = codeIndex d.val j.val`
- `encode_with_spec (d) (m) (data) (h : 2 * d.val ≤ Usize.max) : encode_with d m data ⦃ r => Bridge.chunksOut r = encodeWith d.val (Bridge.weightsS m) (Bridge.blob data) ⦄`
- `encode_weights_spec (v) (hv : 2 * v.val ≤ Usize.max) : … Bridge.weights m = encodeWeights v.val`
- `encode_spec (v) (data) (hv : 2 * v.val ≤ Usize.max) : encode v data ⦃ r => Bridge.chunksOut r = JAM.Erasure.encode v.val (Bridge.blob data) ⦄`
- `recover_spec (v) (c : Slice (Vec U8 × Usize)) (hv : 2 * v.val ≤ Usize.max) : recover v c ⦃ r => Bridge.blobOut r = JAM.Erasure.recover v.val (Bridge.chunksIn c) ⦄`
- Corollary `recover_encode_rust`. Suppose v ≤ 32768, `encode v data` returns `some chunks`, and
  J is Nodup with |J| = originalShards v and every j < v. Then Rust `recover` on
  [(chunks[j], j) | j ∈ J] returns `some data`. It follows from `encode_spec`, `recover_spec`,
  ErasureProofs' `recover_encode` and bridge injectivity. Optionally also `erasure_recovery_rust`,
  the existence form.

Hypotheses:
- `2 * v ≤ usize::MAX`, approved. It is needed because `codeIndex j = j + (d′ − d)` for j < v
  reaches about v + v/3 in `usize`. The tight bound is v + v/3 + 1 ≤ MAX.
- `2 * d ≤ usize::MAX` on `encode_with` and `padded_shards`. It is discharged inside `encode`,
  since d ≤ v/3 + 1.
- No type invariants are assumed.

## Bridges

These go in a new `lean/Bridge/JamErasure.lean`. Each is a field-by-field map with an
`_injective` lemma:

- `words` / `wordsS`: `Vec`/`Slice U16 → Array Nat`
- `weights` / `weightsS`: `Vec`/`Slice (Vec U16) → Array (Array Nat)`
- `nats`: `Slice Usize → List Nat` (reuse jam-shuffle's if it fits)
- `chunksOut`: `Option (Vec (Vec U8)) → Option (List ByteArray)`
- `chunksIn`: `Slice (Vec U8 × Usize) → List (ByteArray × Nat)`
- `blobOut`: `Option (Vec U8) → Option ByteArray`
- `blob` (existing) for the input data

## Resumption order

1. jam-lean pin bump PR to ≥ 8525c994.
2. PR: the crate, Generated, the difftest and vectors, plus `original_shards`, `padded_shards`,
   `code_index` and the bridges with their proofs. The jam-proofs require goes in here too.
3. PR: the Spec GF lemmas from ErasureProofs and the GF op refinements; then `lagrange` and
   `interpolate`.
4. PR: `encode_with`, `encode_weights`, `encode` and `recover`, then the corollary. Add README
   rows, `docs/jam-erasure.md`, and the AxiomCheck coverage (automatic via `Refines.lean`).
