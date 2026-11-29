import Refines.JamCryptoField.Fr
import Refines.JamCryptoField.Euclid

/-! # 𝔽_q of BLS12-381 (`crates/jam-crypto-field/src/fq.rs`), against jam-lean's `JamCrypto.Fq`

`FqRepr a x`: the Rust element `a` represents $x \in [0, P)$, $P$ = jam-lean's `JamCrypto.Fq.P`
(Montgomery form, `Repr`). Each theorem states the jam-lean operation (`Fq.add`, `Fq.sub`,
`Fq.neg`, `Fq.mul`, `Fq.sq`, `Fq.inv`) that the Rust computes, with no hypotheses. Also the
extended Euclidean inverses against jam-lean's `Fq.inv` and BLS12-381 `Fr.inv` (`Field.invMod`). -/

open Aeneas Aeneas.Std Result

namespace Refines.JamCryptoField

open jam_crypto_field Bridge

/-- The Rust 𝔽_q element `a` represents $x$: $\text{limbsVal}(a) = x \cdot 2^{384} \bmod P$, $x < P$. -/
def FqRepr (a : fq.Fq) (x : Nat) : Prop := Repr JamCrypto.Fq.P a.l x

theorem qQ_eq : qQ = JamCrypto.Fq.P := by rw [Spec.Bls12381.P_eq]; rfl

theorem fq_ok : ModOk fq.FQ JamCrypto.Fq.P := qQ_eq ▸ fq_modOk

theorem P_gt_one : 1 < JamCrypto.Fq.P := by rw [Spec.Bls12381.P_eq]; norm_num

@[step] theorem fq_add_spec {a b : fq.Fq} {x y : Nat} (ha : FqRepr a x) (hb : FqRepr b y) :
    fq.add a b ⦃ c => FqRepr c (JamCrypto.Fq.add x y) ⦄ := by
  unfold fq.add; step with add_spec fq_ok ha hb as ⟨c, hc⟩
  rw [Spec.Bls12381.add_eq _ _ ha.2 hb.2]; exact hc

@[step] theorem fq_sub_spec {a b : fq.Fq} {x y : Nat} (ha : FqRepr a x) (hb : FqRepr b y) :
    fq.sub a b ⦃ c => FqRepr c (JamCrypto.Fq.sub x y) ⦄ := by
  unfold fq.sub; step with sub_spec fq_ok ha hb as ⟨c, hc⟩
  rw [Spec.Bls12381.sub_eq _ _ ha.2 hb.2, Spec.CryptoField.subMod_eq, Nat.mod_eq_of_lt hb.2]; exact hc

@[step] theorem fq_neg_spec {a : fq.Fq} {x : Nat} (ha : FqRepr a x) :
    fq.neg a ⦃ c => FqRepr c (JamCrypto.Fq.neg x) ⦄ := by
  unfold fq.neg; step with neg_spec fq_ok ha as ⟨c, hc⟩
  rw [Spec.Bls12381.neg_eq _ ha.2, Spec.CryptoField.subMod_eq, Nat.mod_eq_of_lt ha.2]; exact hc

@[step] theorem fq_mul_spec {a b : fq.Fq} {x y : Nat} (ha : FqRepr a x) (hb : FqRepr b y) :
    fq.mul a b ⦃ c => FqRepr c (JamCrypto.Fq.mul x y) ⦄ := by
  unfold fq.mul; step with mul_spec fq_ok ha hb as ⟨c, hc⟩
  rw [Spec.Bls12381.mul_eq]; exact hc

@[step] theorem fq_sq_spec {a : fq.Fq} {x : Nat} (ha : FqRepr a x) :
    fq.sq a ⦃ c => FqRepr c (JamCrypto.Fq.sq x) ⦄ := by
  unfold fq.sq; step with sq_spec fq_ok ha as ⟨c, hc⟩
  rw [Spec.Bls12381.sq_eq]; exact hc

@[step] theorem fq_eq_spec {a b : fq.Fq} {x y : Nat} (ha : FqRepr a x) (hb : FqRepr b y) :
    fq.eq a b ⦃ r => r = decide (x = y) ⦄ := by
  unfold fq.eq; exact eq_spec fq_ok ha hb

@[step] theorem fq_is_zero_spec {a : fq.Fq} {x : Nat} (ha : FqRepr a x) :
    fq.is_zero a ⦃ r => r = decide (x = 0) ⦄ := by
  unfold fq.is_zero; exact is_zero_spec fq_ok ha

/-- **Inversion as jam-lean defines it**: the extended Euclidean algorithm `Field.invMod`. -/
@[step] theorem fq_inv_euclid_spec {a : fq.Fq} {x : Nat} (ha : FqRepr a x) :
    fq.inv_euclid a ⦃ c => FqRepr c (JamCrypto.Fq.inv x) ⦄ := by
  unfold fq.inv_euclid
  step with inv_euclid_spec fq_ok P_gt_one (by scalar_tac) ha as ⟨c, hc⟩
  rw [Spec.Bls12381.inv_eq]; exact hc

/-- The element of the plain integer $v < P$ (limbs). -/
@[step] theorem fq_from_int_spec (a : Std.Array U64 6#usize) (ha : limbsVal a.val < JamCrypto.Fq.P) :
    fq.from_int a ⦃ c => FqRepr c (limbsVal a.val) ⦄ := by
  unfold fq.from_int; step with from_int_spec fq_ok a ha as ⟨c, hc⟩; exact hc

@[step] theorem fq_to_int_spec {a : fq.Fq} {x : Nat} (ha : FqRepr a x) :
    fq.to_int a ⦃ c => limbsVal c.val = x ⦄ := by
  unfold fq.to_int; exact to_int_spec fq_ok ha P_gt_one

theorem fq_zero_repr : FqRepr fq.ZERO 0 := by
  unfold fq.ZERO; exact repr_zero (by have := P_gt_one; omega)

theorem fq_one_repr : FqRepr fq.ONE 1 := by
  have := repr_one fq_ok P_gt_one
  unfold FqRepr; unfold fq.ONE; unfold fq.FQ at this; exact this

@[step] theorem fq_zero_spec : fq.zero ⦃ c => FqRepr c 0 ⦄ := by
  unfold fq.zero; simp only [WP.spec_ok]; exact fq_zero_repr

@[step] theorem fq_one_spec : fq.one ⦃ c => FqRepr c 1 ⦄ := by
  unfold fq.one; simp only [WP.spec_ok]; exact fq_one_repr

/-- The element of the small integer `v` ($v < 2^{64} < P$). -/
@[step] theorem fq_from_u64_spec (v : U64) : fq.from_u64 v ⦃ c => FqRepr c v.val ⦄ := by
  unfold fq.from_u64
  step as ⟨a, ha⟩
  have hv : limbsVal a.val = v.val := by
    rw [ha, Std.Array.set_val_eq, Std.Array.repeat_val]
    simp [List.replicate_succ, limbsVal]
  step with fq_from_int_spec a (by rw [hv, Spec.Bls12381.P_eq]; scalar_tac) as ⟨c, hc⟩
  rw [hv] at hc; exact hc

/-- 𝔽_r of BLS12-381 is Bandersnatch's base field: the same modulus. -/
theorem fr_R_eq : JamCrypto.Fr.R = JamCrypto.Bandersnatch.q := by
  rw [Spec.Bls12381.R_eq, Spec.Bandersnatch.q_eq]

/-- **𝔽_r inversion as jam-lean's BLS12-381 `Fr.inv` defines it** (`Field.invMod`). -/
@[step] theorem fr_inv_euclid_spec {a : fr.Fr} {x : Nat} (ha : FrRepr a x) :
    fr.inv_euclid a ⦃ c => FrRepr c (JamCrypto.Fr.inv x) ⦄ := by
  unfold fr.inv_euclid
  step with inv_euclid_spec fr_ok q_gt_one (by scalar_tac) ha as ⟨c, hc⟩
  rw [Spec.Bls12381.fr_inv_eq, fr_R_eq]; exact hc

/-- The 𝔽_r modulus limbs: $r$ = jam-lean's BLS12-381 `Fr.R`. -/
theorem fr_modulus_spec : fr.modulus ⦃ a => limbsVal a.val = JamCrypto.Fr.R ⦄ := by
  unfold fr.modulus
  simp only [WP.spec_ok]
  rw [fr_R_eq]; exact fr_ok.hp

end Refines.JamCryptoField
