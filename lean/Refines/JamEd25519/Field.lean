import Generated.JamEd25519.Funs
import Refines.JamCryptoField
import Spec.Ed25519

/-! # 𝔽_p, $p = 2^{255} - 19$ (`crates/jam-ed25519/src/field.rs`)

One more instance of jam-crypto-field's generic Montgomery layer: `ModOk field.FE p` is checked by
computation, and every operation then follows from the layer's generic theorems
(`Refines.JamCryptoField.{add,sub,neg,mul,sq,pow,from_int,to_int}_spec`).

`FeRepr a x`: the Rust element `a` represents $x \in [0, p)$, $p$ = jam-lean's
`JamCrypto.Ed25519.p` (Montgomery form, `Refines.JamCryptoField.Repr`). -/

open Aeneas Aeneas.Std Result

namespace Refines.JamEd25519

open jam_ed25519 Bridge Refines.JamCryptoField
open JamCrypto.Ed25519 (p)

/-- The Rust 𝔽_p element `a` represents $x$: $\text{limbsVal}(a) = x \cdot 2^{256} \bmod p$, $x < p$. -/
def FeRepr (a : field.Fe) (x : Nat) : Prop := Repr p a.l x

theorem fe_ok : ModOk field.FE p := by
  rw [Spec.Ed25519.p_eq]
  unfold field.FE
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [limbsVal, Std.Array.make]

theorem p_gt_one : 1 < p := by rw [Spec.Ed25519.p_eq]; norm_num

theorem p_pos : 0 < p := by have := p_gt_one; omega

@[step] theorem fe_add_spec {a b : field.Fe} {x y : Nat} (ha : FeRepr a x) (hb : FeRepr b y) :
    field.add a b ⦃ c => FeRepr c ((x + y) % p) ⦄ := by
  unfold field.add; step with add_spec fe_ok ha hb as ⟨c, hc⟩; exact hc

@[step] theorem fe_sub_spec {a b : field.Fe} {x y : Nat} (ha : FeRepr a x) (hb : FeRepr b y) :
    field.sub a b ⦃ c => FeRepr c (JamCrypto.Modular.subMod x y p) ⦄ := by
  unfold field.sub; step with sub_spec fe_ok ha hb as ⟨c, hc⟩
  rw [Spec.CryptoField.subMod_eq, Nat.mod_eq_of_lt hb.2]; exact hc

@[step] theorem fe_neg_spec {a : field.Fe} {x : Nat} (ha : FeRepr a x) :
    field.neg a ⦃ c => FeRepr c (JamCrypto.Modular.subMod 0 x p) ⦄ := by
  unfold field.neg; step with neg_spec fe_ok ha as ⟨c, hc⟩
  rw [Spec.CryptoField.subMod_eq, Nat.mod_eq_of_lt ha.2]; exact hc

@[step] theorem fe_mul_spec {a b : field.Fe} {x y : Nat} (ha : FeRepr a x) (hb : FeRepr b y) :
    field.mul a b ⦃ c => FeRepr c (x * y % p) ⦄ := by
  unfold field.mul; step with mul_spec fe_ok ha hb as ⟨c, hc⟩; exact hc

@[step] theorem fe_sq_spec {a : field.Fe} {x : Nat} (ha : FeRepr a x) :
    field.sq a ⦃ c => FeRepr c (x * x % p) ⦄ := by
  unfold field.sq; step with sq_spec fe_ok ha as ⟨c, hc⟩; exact hc

@[step] theorem fe_eq_spec {a b : field.Fe} {x y : Nat} (ha : FeRepr a x) (hb : FeRepr b y) :
    field.eq a b ⦃ r => r = decide (x = y) ⦄ := by
  unfold field.eq; exact eq_spec fe_ok ha hb

@[step] theorem fe_is_zero_spec {a : field.Fe} {x : Nat} (ha : FeRepr a x) :
    field.is_zero a ⦃ r => r = decide (x = 0) ⦄ := by
  unfold field.is_zero; exact is_zero_spec fe_ok ha

@[step] theorem fe_pow_spec {a : field.Fe} {x : Nat} (ha : FeRepr a x) (e : Std.Array U64 4#usize) :
    field.pow a e ⦃ c => FeRepr c (JamCrypto.Modular.powMod x (limbsVal e.val) p) ⦄ := by
  unfold field.pow
  step with pow_spec fe_ok p_gt_one ha e as ⟨c, hc⟩
  rw [Spec.CryptoField.powMod_eq]; exact hc

@[step] theorem fe_inv_spec {a : field.Fe} {x : Nat} (ha : FeRepr a x) :
    field.inv a ⦃ c => FeRepr c (JamCrypto.Modular.invMod x p) ⦄ := by
  unfold field.inv
  step with fe_pow_spec ha field.P_MINUS_2 as ⟨c, hc⟩
  have hp2 : limbsVal field.P_MINUS_2.val = p - 2 := by
    rw [Spec.Ed25519.p_eq]; unfold field.P_MINUS_2; simp [limbsVal, Std.Array.make]
  rw [hp2] at hc; exact hc

/-- The element of the plain integer $v < p$ (limbs). -/
@[step] theorem fe_from_int_spec (a : Std.Array U64 4#usize) (ha : limbsVal a.val < p) :
    field.from_int a ⦃ c => FeRepr c (limbsVal a.val) ⦄ := by
  unfold field.from_int; step with from_int_spec fe_ok a ha as ⟨c, hc⟩; exact hc

@[step] theorem fe_to_int_spec {a : field.Fe} {x : Nat} (ha : FeRepr a x) :
    field.to_int a ⦃ c => limbsVal c.val = x ⦄ := by
  unfold field.to_int; exact to_int_spec fe_ok ha p_gt_one

theorem fe_zero_repr : FeRepr field.ZERO 0 := by
  unfold field.ZERO; exact repr_zero p_pos

theorem fe_one_repr : FeRepr field.ONE 1 := by
  have := repr_one fe_ok p_gt_one
  unfold FeRepr; unfold field.ONE; unfold field.FE at this; exact this

theorem fe_const (a : field.Fe) (x : Nat) (hx : x < p)
    (h : limbsVal a.l.val = x * 2 ^ 256 % p) : FeRepr a x := ⟨by simpa using h, hx⟩

/-- A literal 𝔽_p constant: checked by computation. -/
macro "fe_const" : tactic => `(tactic| (apply fe_const <;>
  simp [Spec.Ed25519.p_eq, Spec.Ed25519.curve_d, Spec.Ed25519.sqrtM1_eq, Spec.Ed25519.curve_a,
    limbsVal, Std.Array.make]))

theorem sqrtM1_repr : FeRepr field.SQRT_M1 JamCrypto.Ed25519.sqrtM1 := by
  unfold field.SQRT_M1; fe_const

/-- The parity of the value. -/
@[step] theorem fe_is_odd_spec {a : field.Fe} {x : Nat} (ha : FeRepr a x) :
    field.is_odd a ⦃ b => b = decide (x % 2 = 1) ⦄ := by
  unfold field.is_odd
  step with fe_to_int_spec ha as ⟨c, hc⟩
  step as ⟨w, hw⟩
  step as ⟨i1, hi1⟩
  have h0 := limbsVal_drop c.val 0 (by simp)
  simp only [List.drop_zero, Nat.zero_add] at h0
  rw [← hw] at h0
  have : i1.val = x % 2 := by rw [hi1, ← hc, h0]; omega
  simp only [decide_eq_decide]
  constructor
  · intro h; rw [h] at this; simp at this; omega
  · intro h; apply UScalar.eq_of_val_eq; simp; omega

end Refines.JamEd25519
