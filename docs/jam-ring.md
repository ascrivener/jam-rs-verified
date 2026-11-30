# jam-ring: the ring root $\mathcal{O}$ (GP v0.8.1 Appendix G)

The ring root of the Bandersnatch ring VRF: the KZG commitments, over BLS12-381 G1 with the ring SRS,
of the ring's $x$, $y$ and selector columns, compressed and concatenated (144 octets). Written from
the Gray Paper and jam-lean's model (`JamCrypto/RingRoot.lean`, `RingCurve.lean`, `RingSrs.lean`) only.
It targets exactly what jam-lean's closed model `JAM.crypto` fixes for `bsRingRoot`: GP v0.8.1, the
domain of 2048 (`Ring.domain081`, rings of up to `keysetSize 2048` = 1791 keys) and the Draft 35
constants under `Reading.vectors` (`Consts.v081 .vectors`). Ring VRF verification comes in a later PR.

## Layout

| Rust | What it is | Lean |
|---|---|---|
| `field.rs` | jam-lean's Tonelli–Shanks `Fr.sqrt?` step for step; batch inversion `Fr.batchInv` | `Refines/JamRing/Field.lean` |
| `curve.rs` | Bandersnatch in extended coordinates over 𝔽_r (`Ring.Curve`): add, dbl, `normalize`, the 4-bit windowed `smulW`, the subgroup check, key decoding, the v0.8.1 constants | `Curve.lean` |
| `ntt.rs` | radix-2 NTT, $\omega$, interpolation | `Ntt.lean` |
| `srs.rs` | the SRS file parser | `Srs.lean` |
| `root.rs` | blinding multiples, the points and selector columns, column commitments, the root | `Root.lean` |

## What is proved

**Relations.** `FrRepr` (jam-crypto-field), `CAff`, `CExt` (coordinate by coordinate), `FrVec` and
`VRel` (vectors entry by entry), `OptCAff`; `SrsRepr S s`: the G1 points `List.Forall₂ AffRepr`, the
G2 encodings equal through `Bridge.byteArr`, and no selector cache. Octets go through
`Bridge.abytes` (keys), `Bridge.sbytes` (the root) and `Bridge.byteArr` (the SRS file). No new bridge.

**Main theorems** (all `Refines.JamRing.*`):

| Rust | jam-lean | Theorem | Hypotheses |
|---|---|---|---|
| `root::root` | `Ring.root s (keysetSize domain081) keys (Consts.v081 .vectors)` (= `bsRingRoot`) | `ring_root_spec` | `SrsRepr S s` |
| `root::root` | the same for `Ring.withSelectors s sizes` | `ring_root_withSelectors_spec` | `SrsRepr S s` |
| `srs::parse` | `Ring.Srs.parse` (`some` exactly on `.ok`, `none` exactly on a throw) | `srs_parse_spec` | none |

`ring_root_empty` applies `ring_root_spec` to the empty SRS (`srsRepr_empty`), so `SrsRepr` is
satisfiable; `srs_parse_spec` establishes it for every parsed file.

**Components:** `sqrt_spec` (= `Fr.sqrt?`), `batch_inv_spec` (= `Fr.batchInv`); `add_e_spec`,
`dbl_e_spec`, `to_aff_spec`, `normalize_spec`, `smul_w_spec` (= `smulW`), `in_subgroup_spec`,
`decode_unchecked_spec`, `decode_spec` (= `Curve.decode`), `blinding_base_spec`, `padding_spec`,
`accumulator_base_spec`; `ntt_spec` (= `Ring.ntt`, at most $2^{30} - 1$ entries), `omega_spec`,
`interpolate_spec`; `commit_column_spec`, `blinding_multiples_spec`, `points_column_spec`,
`selector_column_spec`, `commit_points_spec`, `root_with_spec`.

**Spec layer.** `lean/Spec/Ring.lean`: `JamCrypto.Fr`'s operations against jam-crypto-field's
(`fr_add_eq`, …), `sqrt_eq` (an iterate of `sqrtStep`), `batchInv_eq`, `smulW_eq`, `nextPow2_eq`,
`bitrev_eq`, `ntt_eq` (stages as folds), `blindingMultiples_eq`, `parse_toOption` (`Srs.parse` as an
`Option`), `commitPoints_nil`, `root_withSelectors` (the selector cache is only a cache), and `rfl`
restatements of the curve and root definitions. jam-lean's `u64LE` is private, so `Spec.Ring.parseAlt`
restates `Srs.parse` with a copy of it, and `parse_alt` proves the two equal by `rfl`.

## Hypotheses

- `SrsRepr S s` (`ring_root_spec`): the Rust SRS represents jam-lean's. Discharged by
  `srs_parse_spec` for every SRS the Rust parser returns; satisfiable (`ring_root_empty`).
- Keys are 32 octets (the Rust type `[[u8; 32]]`, not a hypothesis): JAM's Bandersnatch keys are
  the first 32 octets of a validator key; jam-lean's `Ring.root` also accepts other lengths, which
  these theorems do not cover.

## Tests

- `cargo test` (`tests/root.rs`): the 9 Draft 35 ring roots (ring sizes 255 and 1791), the SRS
  parses (6145 G1, 2 G2 points) and each rejection (too short, truncated G1, truncated G2, a point
  off the curve), domain sizes, interpolation inverts evaluation, the constants are on the curve and
  in the subgroup, a $y \ge r$ key is rejected, the empty root for a short SRS.
- Differential test: the generated Lean against the Rust on key decoding (`ring_decode`: the Draft 35
  keys, each with one octet changed, a $y \ge r$ key) and interpolation (`ring_interp`), about 10 s a
  case. A whole root (`ring_root`) takes over half an hour interpreted, so it runs only nightly
  (`DIFFTEST_SCALE=full`, the first vector, SRS cut to 512 points).
- Oracle (`oracle/`): jam-lean's compiled `Ring.Srs.parse` and `Ring.root` on 29 cases, including the
  ring-size-1791 (domain 2048) vectors with a 2048-point SRS, reordered and changed keys, no keys, and
  a broken SRS.

## What it does not prove

- That the shipped SRS is the right one (provenance and sha256 in `crates/jam-bls12381/data/README.md`).
- Keys of other lengths than 32 octets; the v0.8.0 path; `Reading.prose`.
- Anything about ring VRF verification (`bsRingVerify`) or the output $\mathcal{Y}$ (the Thin VRF's
  `output_spec` covers `output081`); those come later.
- Performance.
