# jam-ring: the ring root $\mathcal{O}$ and ring VRF verification (GP v0.8.1 Appendix G)

The ring root of the Bandersnatch ring VRF: the KZG commitments, over BLS12-381 G1 with the ring SRS,
of the ring's $x$, $y$ and selector columns, compressed and concatenated (144 octets). Written from
the Gray Paper and jam-lean's model (`JamCrypto/RingRoot.lean`, `RingCurve.lean`, `RingSrs.lean`) only.
It targets exactly what jam-lean's closed model `JAM.crypto` fixes for `bsRingRoot`: GP v0.8.1, the
domain of 2048 (`Ring.domain081`, rings of up to `keysetSize 2048` = 1791 keys) and the Draft 35
constants under `Reading.vectors` (`Consts.v081 .vectors`). Ring VRF verification ($x \in
\bsringproofbase{}_r^{m}\langle c\rangle$, `bsRingVerify`) is `verify.rs`: the Pedersen VRF proof
(`jam-bandersnatch`'s `pedersen.rs`), then the ring proof (w3f ring-proof: the Fiat–Shamir transcript
over SHAKE128, the seven PIOP constraints at $\zeta$, and the two KZG openings in one pairing
check), written from jam-lean's `JamCrypto/RingVerify.lean`, `RingVerify081.lean` and
`RingTranscript.lean`. SHA-512 and SHAKE128 are trait parameters.

## Layout

| Rust | What it is | Lean |
|---|---|---|
| `field.rs` | jam-lean's Tonelli–Shanks `Fr.sqrt?` step for step; batch inversion `Fr.batchInv` | `Refines/JamRing/Field.lean` |
| `curve.rs` | Bandersnatch in extended coordinates over 𝔽_r (`Ring.Curve`): add, dbl, `normalize`, the 4-bit windowed `smulW`, the subgroup check, key decoding, the v0.8.1 constants | `Curve.lean` |
| `ntt.rs` | radix-2 NTT, $\omega$, interpolation | `Ntt.lean` |
| `srs.rs` | the SRS file parser | `Srs.lean` |
| `root.rs` | blinding multiples, the points and selector columns, column commitments, the root | `Root.lean` |
| `verify.rs` | the transcript, ring proof decoding, the challenges, the domain at $\zeta$, the constraints, the linearization, the KZG check, `verify081`, `verify` | `Transcript.lean`, `Verify.lean`, `VerifyCheck.lean` |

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

| `verify::verify` | `Ring.verify081 s (keysetSize domain081) root ctx msg proof .vectors` (= `bsRingVerify`) | `ring_verify_spec` | `Sha512Refines`, `Shake128Refines`, `SrsRepr S s`, $\lvert ctx\rvert + 156$ and $\lvert msg\rvert + 300 \le$ `usize::MAX` |
| `verify::verify081` | `Ring.verify081 s ringSize … .vectors` | `verify081_spec` | the same, and `ringSize + 257 ≤ 2^30` |
| `verify::verify` | the same for `Ring.withSelectors s sizes` | `ring_verify_withSelectors_spec` | as `ring_verify_spec` |
| `verify::ring_proof_ok` | `Ring.ringProofOk s dom cx cy csel result p k` | `ring_proof_ok_spec` | `Shake128Refines`, `SrsRepr`, `0 < dom`, a 7-evaluation proof |
| `verify::decode_ring_proof` | `Ring.decodeRingProof` | `decode_ring_proof_spec` | none |

`ring_verify_model` applies `ring_verify_spec` with the model SHA-512 and SHAKE128 instances
(`Bridge.sha512Inst`, `Bridge.shake128Inst`: jam-lean's own functions), so the hash hypotheses are
satisfiable. `ring_verify_proved` applies it with jam-hash's proved `Sha512Impl` and `Shake`
(`sha512_sha512Refines`, `shake_shake128Refines`), so no hash hypothesis remains. `ring_root_empty` applies `ring_root_spec` to the empty SRS (`srsRepr_empty`), so `SrsRepr` is
satisfiable; `srs_parse_spec` establishes it for every parsed file.

**Components:** `sqrt_spec` (= `Fr.sqrt?`), `batch_inv_spec` (= `Fr.batchInv`); `add_e_spec`,
`dbl_e_spec`, `to_aff_spec`, `normalize_spec`, `smul_w_spec` (= `smulW`), `in_subgroup_spec`,
`decode_unchecked_spec`, `decode_spec` (= `Curve.decode`), `blinding_base_spec`, `padding_spec`,
`accumulator_base_spec`; `ntt_spec` (= `Ring.ntt`, at most $2^{30} - 1$ entries), `omega_spec`,
`interpolate_spec`; `commit_column_spec`, `blinding_multiples_spec`, `points_column_spec`,
`selector_column_spec`, `commit_points_spec`, `root_with_spec`.

**Verification components:** the transcript (`TRel`: the octets written, the open write's length)
`separate_spec`, `write_spec`, `label_spec`, `new_transcript_spec`, `challenge_spec`,
`fr_challenge_spec`, `fr_challenges_spec`; `g1_at_spec`, `fr_at_spec` (= `decodeFr`),
`ring_challenges_spec` (the whole transcript replay, = `Spec.RingVerify.challengesOf`),
`domain_at_spec`, `constraints_at_spec`, `lin_scalars_spec`, `dot_spec`, `combine_spec`
(= `Ring.combine`), `kzg_ok_spec`. The Pedersen VRF is `Refines.JamBandersnatch.proof_decode_spec`
and `pedersen_verify_spec`.

**Spec layer.** `lean/Spec/RingVerify.lean`: `shake128_length` (SHAKE128 returns exactly the octets
asked for), the transcript's operations on its octets, `frChallenges_eq` (an iterate), the label
strings' UTF-8 octets, `ringProofOk_eq` and `verify081_eq` (the verifier from named pieces:
`challengesOf`, `domainAt`, `constraintsAt`, `linScalars`, `kzgOk`, `dot`), `decodeRingProof_eq`,
`decodeRingProof_evals`, `verify081_withSelectors`. `lean/Spec/Pedersen.lean`: the Pedersen VRF.
`lean/Spec/Ring.lean`: `JamCrypto.Fr`'s operations against jam-crypto-field's
(`fr_add_eq`, …), `sqrt_eq` (an iterate of `sqrtStep`), `batchInv_eq`, `smulW_eq`, `nextPow2_eq`,
`bitrev_eq`, `ntt_eq` (stages as folds), `blindingMultiples_eq`, `parse_toOption` (`Srs.parse` as an
`Option`), `commitPoints_nil`, `root_withSelectors` (the selector cache is only a cache), and `rfl`
restatements of the curve and root definitions. jam-lean's `u64LE` is private, so `Spec.Ring.parseAlt`
restates `Srs.parse` with a copy of it, and `parse_alt` proves the two equal by `rfl`.

## Hypotheses

- `SrsRepr S s` (`ring_root_spec`): the Rust SRS represents jam-lean's. Discharged by
  `srs_parse_spec` for every SRS the Rust parser returns; satisfiable (`ring_root_empty`).
- `Bridge.Shake128Refines` (verification): the SHAKE128 instance returns jam-lean's `Ring.shake128`;
  discharged for jam-hash's proved `Shake` by `shake_shake128Refines` (`ring_verify_proved`); also
  met by jam-lean's own function (`Bridge.shake128Refines_model`, used in `ring_verify_model`).
- `Bridge.Sha512Refines` (verification: hash to curve, the Pedersen challenge): as in
  jam-bandersnatch; discharged for jam-hash's proved `Sha512Impl` by `sha512_sha512Refines`
  (`ring_verify_proved`); also met by `Bridge.sha512Refines_model`.
- Length bounds (verification): $\lvert ctx\rvert + 156$ and $\lvert msg\rvert + 300 \le$
  `usize::MAX` so the octet vectors fit a `usize`; for `verify081_spec`, `ringSize + 257 ≤ 2^30`.
  Safrole's ticket context is 48 octets and its message empty.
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
- `cargo test` (`tests/verify.rs`): the 15 Draft 35 ring proof lines of jam-lean's
  `JamCryptoTest/ring/ring-d35.txt` (7 valid vectors at ring size 255, 2 at 1791, and mutations:
  output, Pedersen $R$ and $s$, ring proof, additional data, another ring), the outputs, and each
  rejection alone (proof length, root length, a root that does not decompress, an evaluation
  $\ge r$, another context, an SRS too small for the domain); SHAKE128 against FIPS 202 values.
- Differential test `ring_verify`: two rejections by default (one-point SRS), the first vector
  nightly.
- Oracle `ring_verify`: jam-lean's compiled `Ring.verify081` agrees on 122 cases (the 15 proof lines,
  each with 7 one-bit changes; 10 valid).
- Oracle (`oracle/`): jam-lean's compiled `Ring.Srs.parse` and `Ring.root` on 29 cases, including the
  ring-size-1791 (domain 2048) vectors with a 2048-point SRS, reordered and changed keys, no keys, and
  a broken SRS.

## What it does not prove

- That the shipped SRS is the right one (provenance and sha256 in `crates/jam-bls12381/data/README.md`).
- Keys of other lengths than 32 octets; the v0.8.0 path; `Reading.prose`.
- The ring VRF output $\mathcal{Y}$ here: `output081` is the Thin VRF's `vrfOutput`, which
  `Refines.JamBandersnatch.output_spec` covers.
- That SHAKE128 and SHA-512 are implemented correctly (parameters until the hash child's proofs).
- Soundness of the ring VRF itself (that an accepted proof implies ring membership): the theorems
  say the Rust computes jam-lean's verifier, not that the verifier is cryptographically sound.
- Performance.
