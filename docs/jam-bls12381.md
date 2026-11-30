# jam-bls12381: BLS12-381 for the ring VRF (GP v0.8.1 Appendix G)

The pairing-friendly curve the Bandersnatch ring VRF commits with (KZG over BLS12-381): the
extension tower, G1, the uncompressed G2 decoding, the optimal ate pairing check, multi-scalar
multiplication and the zcash point encodings. Written from the Gray Paper and jam-lean's model
(`JamCrypto/Bls12381Field.lean`, `Bls12381G1.lean`, `Bls12381Pairing.lean`) only, formula for formula.
The base field is `crates/jam-crypto-field`'s 𝔽_q (Montgomery form, `FqRepr`); inversion is jam-lean's
extended Euclidean algorithm (`fq::inv_euclid`, `Refines.JamCryptoField.inv_euclid_spec`).

## Layout

| Rust | What it is | Lean |
|---|---|---|
| `fq2.rs`, `fq6.rs`, `fq12.rs` | $\mathbb{F}_{q^2} = \mathbb{F}_q[u]/(u^2+1)$, $\mathbb{F}_{q^6} = \mathbb{F}_{q^2}[v]/(v^3-\xi)$, $\mathbb{F}_{q^{12}} = \mathbb{F}_{q^6}[w]/(w^2-v)$; `pow` | `Refines/JamBls12381/Fq2.lean`, `Fq6.lean`, `Fq12.lean` |
| `g1.rs` | Jacobian and affine G1: dbl, add_mixed, add_j, neg, to_aff, smul, on_curve, in_subgroup; Pippenger `msm`; zcash encodings | `G1.lean`, `Msm.lean`, `Codec.lean` |
| `pairing.rs` | G2 decoding, line coefficients, Miller loop, Frobenius, final exponentiation, `pairing_check` | `Pairing.lean`, `Codec.lean` |
| `data/` | the KZG SRS file (provenance and sha256 in `data/README.md`) | |

## What is proved

**Relations.** `FqRepr` (from jam-crypto-field), and componentwise `Fq2Repr`, `Fq6Repr`, `Fq12Repr`,
`JacRepr`, `AffRepr` (coordinates and the identity flag), `G2Repr`, `LRepr`, `PairRepr`; optional
results `OptAff`, `OptG2` (both `none`, or both `some` of represented points). Octets go through
`Bridge.abytes` (arrays), `Bridge.sbytes` (slices) and `Bridge.byteArr` (to `ByteArray`), all
octet-by-octet and injective. No new bridge.

**Main theorems** (all `Refines.JamBls12381.*`):

| Rust | jam-lean | Theorem | Hypotheses |
|---|---|---|---|
| tower: `fq2::*`, `fq6::*`, `fq12::*` | `Pairing.Fq2/Fq6/Fq12` operations | `fq2_*_spec`, `fq6_*_spec`, `fq12_*_spec` | none (`fq12_pow_spec`, `fq2_pow_spec`: exponent limbs `0 < K`, `64 K ≤ usize::MAX`) |
| `g1::{dbl, add_mixed, add_j, neg_j, to_aff, smul, on_curve, in_subgroup}` | `G1.*` | `dbl_spec`, `add_mixed_spec`, `add_j_spec`, `neg_j_spec`, `to_aff_spec`, `smul_spec`, `on_curve_spec`, `in_subgroup_spec` | none |
| `g1::msm` | `G1.msm pts ks` | `msm_spec` | `min(points.len(), scalars.len()) ≤ 2^16` |
| `g1::encode_uncompressed`, `compress` | `G1.encodeUncompressed`, `G1.compress` | `encode_uncompressed_spec`, `compress_spec` | none |
| `g1::decode_uncompressed`, `decompress` | `G1.decodeUncompressed`, `G1.decompress` (with the subgroup check) | `decode_uncompressed_spec`, `decompress_spec` | none |
| `pairing::g2_decode` | `Pairing.G2.decode` | `g2_decode_spec` | none |
| `pairing::{lines, miller, frob, final_exp}` | `Pairing.*` | `lines_spec`, `miller_spec`, `frob_spec`, `final_exp_spec` | none |
| `pairing::pairing_check` | `Pairing.pairingCheck` | `pairing_check_spec` | none |

**Spec layer.** `lean/Spec/Bls12381.lean` (field restatements, the tower, G1, the windowed and
Pippenger loops as folds, the Miller loop and final exponentiation) and `lean/Spec/Bls12381Codec.lean`
(the encodings without loops: `be48`, `leDigits`, `decodeUncompressed_eq`, `compress_eq`,
`decompress_eq`, `G2.g2_decode_eq`). Each is proved once, by `rfl` or by restating a `for` loop.

## Hypotheses

- `msm_spec`: at most $2^{16}$ pairs are used (the window choice and the bucket count stay in
  range). Discharged at the call sites: the ring commits 2048 scalars.
- `fq12_pow_spec`, `fq2_pow_spec`: the exponent's limb count `K` satisfies `0 < K` and
  `64 K ≤ usize::MAX`; the call sites use fixed exponents (`BLS_X`, `GAMMA_EXP`).

## Tests

- `cargo test`: the tower's algebra (`tests/tower.rs`); every SRS point decodes and re-encodes
  (`srs_points_decode_and_round_trip`), the group law, each decoder rejection path on its own
  (`rejections`), Pippenger against naive multiplication (`msm_matches_naive`) (`tests/g1.rs`); the
  KZG identity with the shipped SRS (`kzg_identity`) and each G2 decoding rejection
  (`g2_decode_rejections`) (`tests/pairing.rs`).

## What it does not prove

- That the SRS file is the right one (its provenance and sha256 are recorded; only tests use it).
- Round trips (decode after encode) are not stated; each encoder and decoder equals jam-lean's.
- Performance: inversion is jam-lean's extended Euclid (about a second per pairing); see
  docs/jam-bandersnatch.md, "Known hot spot".
