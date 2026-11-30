# jam-crypto-field: the prime fields of the Bandersnatch and ring VRF crypto (GP v0.8.1 Appendix G)

𝔽_r (the BLS12-381 scalar field, which is Bandersnatch's base field; 4 limbs) and 𝔽_q (the
BLS12-381 base field; 6 limbs), in Montgomery form on 64-bit limbs with `u64 × u64 → u128`
products (allowed by Adam, `docs/binary-friendly.md`). The arithmetic is generic over the limb
count (`limbs.rs`, `mont.rs`), so one set of proofs covers both fields, and further moduli (such as
2^255 − 19 for Ed25519) are instances of the same code. The crate also re-exports jam-hash's `Sha512`
trait, shared by the crates that hash with SHA-512.

## What is proved

**The relation.** Limbs `a` *represent* $x \in [0, p)$ when
$\text{limbsVal}(a) = x \cdot 2^{64N} \bmod p$ (`Refines.JamCryptoField.Repr`). For 𝔽_r this is
`FrRepr a x` with $p$ = jam-lean's `JamCrypto.Bandersnatch.q`. The only bridge is `Bridge.limbsVal`
(`lean/Bridge/CryptoField.lean`), the positional sum $\sum_i a_i 2^{64i}$: logic-free, and injective
on `[u64; N]` (`Bridge.arrVal_injective`). Montgomery form is stated explicitly in `Repr`, not hidden
in the bridge.

**𝔽_r, with no hypotheses** (`lean/Refines/JamCryptoField/Fr.lean`, all `Refines.JamCryptoField.*`):

| Rust (`fr.rs`) | jam-lean | Theorem |
|---|---|---|
| `add`, `sub`, `neg` | $(x + y) \bmod q$, `Modular.subMod x y q`, `subMod 0 x q` | `fr_add_spec`, `fr_sub_spec`, `fr_neg_spec` |
| `mul`, `sq` | $x y \bmod q$, $x^2 \bmod q$ | `fr_mul_spec`, `fr_sq_spec` |
| `inv` | `Modular.invMod x q` (Fermat, 0 for 0) | `fr_inv_spec` |
| `eq`, `is_zero` | $x = y$, $x = 0$ | `fr_eq_spec`, `fr_is_zero_spec` |
| `is_square` | `Modular.isSquare x q` (Euler) | `fr_is_square_spec` |
| `sqrt` | `Bandersnatch.sqrt x` (Tonelli–Shanks: the same root, or `none`) | `fr_sqrt_spec` |
| `from_le_checked` | the 32-octet little-endian value, if below $q$, else `none` | `fr_from_le_checked_spec` |
| `to_le` | the 32 little-endian octets of the value | `fr_to_le_spec` |
| `from_int`, `to_int`, `from_u64`, `zero`, `one` | the value ↔ plain integer limbs | `fr_from_int_spec`, `fr_to_int_spec`, `fr_from_u64_spec`, `fr_zero_spec`, `fr_one_spec` |
| `gt_half`, `is_odd` | $x > (q-1)/2$, $x \bmod 2 = 1$ | `fr_gt_half_spec`, `fr_is_odd_spec` |

**Generic layer** (`Limbs.lean`, `Mont.lean`, `Bytes.lean`): `add_n_spec`, `sub_n_spec`,
`mont_mul_spec` ($c < p$ and $c \cdot 2^{64N} \equiv a b \pmod p$), `add_mod_spec`, `sub_mod_spec`,
`lt_n_spec`, `eq_n_spec`; on represented values `mul_spec`, `sq_spec`, `add_spec`, `sub_spec`,
`neg_spec`, `from_int_spec`, `to_int_spec`, `eq_spec`, `is_zero_spec`, `pow_spec` ($x^e \bmod p$),
`is_square_spec`, `sqrt_ts_spec` (the Rust Tonelli–Shanks returns exactly jam-lean's `sqrtTS`);
octets `limbs_from_le_spec`, `limbs_from_be_spec`, `limbs_to_le_spec`. Their hypotheses are facts about
the modulus constant, collected in `ModOk m p` (limbs equal $p$, $2p < 2^{64N}$, $p$ odd,
$p_0 \cdot n' \equiv -1 \pmod{2^{64}}$, the constants $R \bmod p$ and $R^2 \bmod p$). They are proved
by computation for 𝔽_r and 𝔽_q (`fr_modOk`, `fq_modOk`), so the 𝔽_r theorems above carry none.
𝔽_q is used by the ring VRF (later PRs); its instance theorems come with them.

**Spec layer.** The proofs use jam-lean only through `lean/Spec/CryptoField.lean` (`powMod_eq`:
`powMod a e m = a^e % m`; `invMod_eq`; `subMod_eq`; `isSquare_eq`; `sqrtTS_eq`, which restates
Tonelli–Shanks' nested loops as a recursive function) and `lean/Spec/Bandersnatch.lean` (the
constants $q$, $r$ and `Bandersnatch.sqrt`).

**𝔽_q against jam-lean's `JamCrypto.Fq`** (`Fq.lean`): `FqRepr a x` with $P$ = `JamCrypto.Fq.P`;
`fq_add_spec`, `fq_sub_spec`, `fq_neg_spec`, `fq_mul_spec`, `fq_sq_spec` (= `Fq.add`, `Fq.sub`,
`Fq.neg`, `Fq.mul`, `Fq.sq`), `fq_eq_spec`, `fq_is_zero_spec`, `fq_from_int_spec`, `fq_to_int_spec`,
`fq_zero_spec`, `fq_one_spec`, no hypotheses.

**The extended Euclidean inverse** (`Divide.lean`, `Euclid.lean`). jam-lean's BLS12-381 `Fq.inv` and
`Fr.inv` are `Field.invMod`, the extended Euclidean algorithm with fuel $2 \lfloor \log_2 p \rfloor + 4$.
`mont::inv_euclid` runs it step for step: the remainders as plain integers with a proved
shift-and-subtract long division (`divmod_n_spec`: $\lfloor a/b \rfloor$ and $a \bmod b$), and the
Bezout coefficients mod $p$ as elements, which is exact since the recurrence is linear.
`inv_euclid_spec` proves it returns `Field.invMod x p` for any `ModOk` modulus, with no primality
assumption; `fq_inv_euclid_spec` (= `JamCrypto.Fq.inv`) and `fr_inv_euclid_spec` (= BLS12-381
`Fr.inv`) instantiate it. The Spec lemma `Spec.Bls12381.invMod_eq` restates `Field.invMod` as an
iterate of one step. The Fermat `inv` stays, proved against `Modular.invMod`. `inv_euclid` is slow
(a bit-serial division per Euclidean step); see the hot spot in `docs/jam-bandersnatch.md`.

## The SHA-512 parameter

`jam_crypto_field::Sha512` (a re-export of `jam_hash::Sha512`) is the hash parameter of the
Bandersnatch VRFs and Ed25519. Its
hypothesis is `Bridge.Sha512Refines` (`lean/Bridge/Sha512.lean`): on every input the instance
returns, without panicking, the 64 octets of jam-lean's `JAM.Sha512.hash`. It is satisfiable:
`Bridge.sha512Refines_model` (with `Spec.Sha512.hash_length`: digests are 64 octets). No theorem in
this crate uses it; the VRF theorems will. SHA-512 itself is proved in jam-hash
(`Refines.JamHash.Sha512.sha512_sha512Refines` for `jam_hash::Sha512Impl`).

## Testing

- `cargo test`: Fr and Fq operations against values computed independently (Python big integers),
  square roots, and `from_le_checked` rejecting exactly the values ≥ p.
- Differential test (`crates/jam-difftest/src/crypto_field.rs`, `lean/DiffTest/JamCryptoField.lean`):
  add, sub, mul, inv, square and negation in both fields and Fr square roots, on boundary and
  pseudo-random octets, compiled Rust against the generated Lean.

## What it does not prove

- Nothing about SHA-512 (a parameter).
- 𝔽_q is proved only through the generic theorems with `fq_modOk`; its users state their own
  instance theorems.
- Performance: inversion is Fermat ($x^{p-2}$, 256 or 384 squarings), and the square root mirrors
  jam-lean's Tonelli–Shanks step for step. Faster algorithms come later, each with its own proof.
