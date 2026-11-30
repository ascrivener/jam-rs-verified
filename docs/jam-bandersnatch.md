# jam-bandersnatch: the Bandersnatch Thin VRF (GP v0.8.1 Appendix G)

Verification and output of the singly-contextualized Bandersnatch signatures
$\bar{\mathbb{V}}_k^m\langle c\rangle$ of GP v0.8.1: the **Thin VRF** of the Bandersnatch VRF-AD
specification, Draft 35, suite `Bandersnatch-SHA512-ELL2-v1`. The crate is written from the Gray Paper
and jam-lean's model (`JamCrypto.Bandersnatch`, `JamCrypto/ThinVrf.lean`) only. It targets exactly
what jam-lean's closed model `JAM.crypto` fixes: `Reading.vectors`, under which hash_to_curve's zero
prefix is 48 octets (the reading the draft's vectors need). The field arithmetic is
`crates/jam-crypto-field` (𝔽_r, Montgomery form); SHA-512 is a parameter (`jam_crypto_field::Sha512`).

The ring VRF (`bsRingRoot`, `bsRingVerify`, `bsRingOut`) comes in later PRs.

## Layout

| Rust | What it is | Lean |
|---|---|---|
| `edwards.rs` | extended twisted Edwards points over 𝔽_r: add (`add-2008-hwcd`, with jam-lean's exceptional case), neg, sub, eq, affine maps, double-and-add `smul` over 256 bits | `Refines/JamBandersnatch/Edwards.lean` |
| `codec.rs` | point encoding (y with the sign of x in the top bit), decoding onto the curve and into the prime subgroup, scalar decoding | `Codec.lean`, `Decode.lean` |
| `bytes.rs`, `transcript.rs` | octet vectors; the SHA-512 transcript and its counter-mode squeeze | `VecBytes.lean`, `Transcript.lean` |
| `h2c.rs` | expand_message_xmd, 48-octet field elements, Elligator 2, hash_to_curve | `H2c.lean` |
| `thin.rs` | the transcript, delinearization, challenge, signature decoding, verification and output | `Thin.lean` |

## What is proved

**The relation.** `PtRepr P p`: the four coordinates of the Rust point represent (`FrRepr`, from
`jam-crypto-field`) those of jam-lean's projective point `p`. Octet strings are compared through
`Bridge.sbytes` (slices) and `Bridge.abytes` (arrays), both octet-by-octet and injective.

**Main theorems** (all `Refines.JamBandersnatch.*`):

| Rust | jam-lean | Theorem | Hypotheses |
|---|---|---|---|
| `thin::verify` | `Thin.verify key ctx msg sig .vectors` | `verify_spec` | `Sha512Refines`; $\lvert ctx\rvert + 156 \le$ `usize::MAX`, $\lvert msg\rvert + 205 \le$ `usize::MAX` |
| `thin::output` | `Thin.vrfOutput sig` ($\mathcal{Y}$) | `output_spec` | `Sha512Refines` |
| `h2c::hash_to_curve` | `Thin.hashToCurve data .vectors` | `hash_to_curve_spec` | `Sha512Refines`; $\lvert data\rvert + 156 \le$ `usize::MAX` |
| `pedersen::proof_decode` | `Pedersen.Proof.decode` (Draft 35 §4, the 160-octet proof) | `proof_decode_spec` | none |
| `pedersen::verify` | `Pedersen.verify I O ad p .vectors` | `pedersen_verify_spec` | `Sha512Refines`; $\lvert ad\rvert + 300 \le$ `usize::MAX` |

Each holds for every input: the Rust returns `ok` (no panic, no overflow) and its result equals
jam-lean's. `verify_model`, `output_model` and `hash_to_curve_model` apply them to
`Bridge.sha512Inst` (jam-lean's own SHA-512 as a Rust trait instance), so the hash hypothesis is
satisfiable.

**Components:** `add_spec`, `neg_spec`, `sub_spec`, `eq_spec`, `is_zero_spec`, `valid_spec`,
`to_affine_spec`, `of_affine_spec`, `smul_spec` (= `curve.smul`); `encode_spec` (= `encode`),
`decode_on_curve_spec` (= `decodeOnCurve`), `in_subgroup_spec`, `decode_at_spec` (= `decode`),
`decode_scalar_at_spec`, `decode_scalar16_at_spec`; `squeeze_spec` (= `Transcript.squeeze`);
`elligator2_spec` (= `elligator2`), `field_from_be48_spec`, `expand_message_xmd96_spec`;
`vrf_transcript_spec`, `delinearize_spec`, `challenge_spec`, `thin_decode_spec` (= `thinDecode`),
`check_spec`; Pedersen `blinding_base_spec` (the printed $B$ of `Reading.vectors`),
`proof_challenge_spec`. The Pedersen VRF is the inner proof of the ring VRF (`jam-ring`'s
`verify081_spec`); its own spec lemmas are `lean/Spec/Pedersen.lean` (`verify_eq`, `decode_eq`,
`blindingBase_eq`). Tests: `tests/pedersen.rs` (the Draft 35 Pedersen vectors and each rejection).

**Spec layer.** The proofs use jam-lean only through `lean/Spec/Bandersnatch.lean`: the curve
constants, `add_eq`, `smul_eq` (double-and-add over the bits), `encode_eq`, `decodeOnCurve_eq`,
`decode_eq`, `squeeze_eq`, `expandMessage_eq`, `elligator2_eq` (with its square root, Euler test and
inverse as parameters), `hashToCurve_eq`, `verify_eq`, `thinDecode_eq`, `vrfOutput_eq` and their
`let`-free helpers (`thinT`, `thinZ`, `thinC`, `thinCheck`, `ell2With`, …), each proved once by `rfl` or
case analysis; and `lean/Spec/Sha512.lean` (`hash_length`).

## Hypotheses

- `Bridge.Sha512Refines inst.sha512`: the hash instance returns jam-lean's `JAM.Sha512.hash` of every
  input without panicking. Satisfiable (`Bridge.sha512Refines_model`). SHA-512 itself is a later,
  separate task.
- Length bounds: the octet vectors the Rust builds (the hash_to_curve message, the transcript) must
  fit a `usize`, since Aeneas models `Vec::push` as failing at `usize::MAX`. Discharged at the
  Safrole/block-import call sites, where the contexts are fixed and the messages bounded.

## Testing

- `cargo test` (`tests/thin.rs`): the 7 Draft 35 Thin VRF vectors (input point, verification, output),
  the RFC 9380 expand_message_xmd SHA-512 vectors, and each rejection path on its own: key length,
  signature length, $s \ge r$, a key or output point off the curve, a key, output point or $R$
  outside the subgroup, the identity as key or output, and a changed $s$, $R$, message or context;
  plus the output's fallback for octets off the curve. SHA-512 is a test-only FIPS 180-4 implementation
  (`tests/common`), checked by the RFC vectors.
- Differential test (`crates/jam-difftest/src/bandersnatch.rs`, `lean/DiffTest/JamBandersnatch.lean`):
  hash_to_curve, verification and output on the vectors and on cases with one octet of the key,
  context, message or signature changed, compiled Rust (test SHA-512) against the generated Lean
  (jam-lean's SHA-512). The generated Lean runs interpreted, about a minute per full verification,
  so CI runs a reduced set of 15 cases (about 4 minutes) in the parallel difftest job with the
  memory-heavy PVM tags (`BANDERSNATCH_TAGS` in `.github/workflows/ci.yml`); the nightly
  `DIFFTEST_SCALE=full` run checks all 93.
- Oracle (`oracle/`): the same case lines at `DIFFTEST_SCALE=oracle` (the 7 vectors and 1000 changed
  cases), checked against jam-lean's `Thin.verify`, `Thin.vrfOutput` and `Thin.hashToCurve`,
  natively compiled (CI job `oracle`, about 15 seconds of checking).

## Known hot spot: inversion in 𝔽_q and 𝔽_r of BLS12-381

jam-lean's `Fq.inv` and BLS12-381 `Fr.inv` are the extended Euclidean algorithm with a fixed fuel
(`Field.invMod`), not Fermat. The Rust (`jam_crypto_field::mont::inv_euclid`) runs that algorithm
step for step, with a bit-serial long division, so that it is proved equal to jam-lean's definition
with no primality certificate and no new hypothesis (`Refines.JamCryptoField.inv_euclid_spec`).
It is slow: jam-lean's Miller loop takes an 𝔽_{q²} inverse per step, so a pairing (ring VRF
verification) costs on the order of a second, times up to a full tickets extrinsic per block. It is
to be replaced by a faster inverse proved equal to `inv_euclid`.

## What it does not prove

- Nothing about SHA-512 (a parameter).
- Only `Reading.vectors` (48-octet zero prefix), the reading jam-lean's closed model fixes.
- Signing: the crate verifies; it has no secret-key operations.
- Side channels and performance: the code is plain, not constant-time.
