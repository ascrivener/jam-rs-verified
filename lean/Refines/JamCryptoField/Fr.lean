import Refines.JamCryptoField.Fields
import Refines.JamCryptoField.Bytes
import Spec.Bandersnatch

/-! # 𝔽_r (`crates/jam-crypto-field/src/fr.rs`): every operation, with no hypotheses

`FrRepr a x`: the Rust element `a` represents $x \in [0, q)$, $q$ = jam-lean's
`JamCrypto.Bandersnatch.q` (Montgomery form, `Repr`). Each theorem states the jam-lean operation
the Rust computes on represented values. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamCryptoField

open jam_crypto_field Bridge

/-- The Rust 𝔽_r element `a` represents $x$: $\text{limbsVal}(a) = x \cdot 2^{256} \bmod q$, $x < q$. -/
def FrRepr (a : fr.Fr) (x : Nat) : Prop := Repr JamCrypto.Bandersnatch.q a.l x

theorem qR_eq : qR = JamCrypto.Bandersnatch.q := by rw [Spec.Bandersnatch.q_eq]; rfl

theorem fr_ok : ModOk fr.FR JamCrypto.Bandersnatch.q := qR_eq ▸ fr_modOk

theorem q_gt_one : 1 < JamCrypto.Bandersnatch.q := by rw [Spec.Bandersnatch.q_eq]; norm_num

@[step] theorem fr_add_spec {a b : fr.Fr} {x y : Nat} (ha : FrRepr a x) (hb : FrRepr b y) :
    fr.add a b ⦃ c => FrRepr c ((x + y) % JamCrypto.Bandersnatch.q) ⦄ := by
  unfold fr.add; step with add_spec fr_ok ha hb as ⟨c, hc⟩; exact hc

@[step] theorem fr_sub_spec {a b : fr.Fr} {x y : Nat} (ha : FrRepr a x) (hb : FrRepr b y) :
    fr.sub a b ⦃ c => FrRepr c (JamCrypto.Modular.subMod x y JamCrypto.Bandersnatch.q) ⦄ := by
  unfold fr.sub; step with sub_spec fr_ok ha hb as ⟨c, hc⟩
  rw [Spec.CryptoField.subMod_eq, Nat.mod_eq_of_lt hb.2]; exact hc

@[step] theorem fr_neg_spec {a : fr.Fr} {x : Nat} (ha : FrRepr a x) :
    fr.neg a ⦃ c => FrRepr c (JamCrypto.Modular.subMod 0 x JamCrypto.Bandersnatch.q) ⦄ := by
  unfold fr.neg; step with neg_spec fr_ok ha as ⟨c, hc⟩
  rw [Spec.CryptoField.subMod_eq, Nat.mod_eq_of_lt ha.2]; exact hc

@[step] theorem fr_mul_spec {a b : fr.Fr} {x y : Nat} (ha : FrRepr a x) (hb : FrRepr b y) :
    fr.mul a b ⦃ c => FrRepr c (x * y % JamCrypto.Bandersnatch.q) ⦄ := by
  unfold fr.mul; step with mul_spec fr_ok ha hb as ⟨c, hc⟩; exact hc

@[step] theorem fr_sq_spec {a : fr.Fr} {x : Nat} (ha : FrRepr a x) :
    fr.sq a ⦃ c => FrRepr c (x * x % JamCrypto.Bandersnatch.q) ⦄ := by
  unfold fr.sq; step with sq_spec fr_ok ha as ⟨c, hc⟩; exact hc

@[step] theorem fr_eq_spec {a b : fr.Fr} {x y : Nat} (ha : FrRepr a x) (hb : FrRepr b y) :
    fr.eq a b ⦃ r => r = decide (x = y) ⦄ := by
  unfold fr.eq; exact eq_spec fr_ok ha hb

@[step] theorem fr_is_zero_spec {a : fr.Fr} {x : Nat} (ha : FrRepr a x) :
    fr.is_zero a ⦃ r => r = decide (x = 0) ⦄ := by
  unfold fr.is_zero; exact is_zero_spec fr_ok ha

@[step] theorem fr_inv_spec {a : fr.Fr} {x : Nat} (ha : FrRepr a x) :
    fr.inv a ⦃ c => FrRepr c (JamCrypto.Modular.invMod x JamCrypto.Bandersnatch.q) ⦄ := by
  unfold fr.inv fr.pow
  step with pow_spec fr_ok q_gt_one ha fr.P_MINUS_2 as ⟨c, hc⟩
  have hp2 : limbsVal fr.P_MINUS_2.val = JamCrypto.Bandersnatch.q - 2 := by
    rw [Spec.Bandersnatch.q_eq]; unfold fr.P_MINUS_2; simp [limbsVal, Std.Array.make]
  rw [Spec.CryptoField.invMod_eq, ← hp2]; exact hc

/-- The element of the plain integer $v < q$ (limbs). -/
@[step] theorem fr_from_int_spec (a : Std.Array U64 4#usize) (ha : limbsVal a.val < JamCrypto.Bandersnatch.q) :
    fr.from_int a ⦃ c => FrRepr c (limbsVal a.val) ⦄ := by
  unfold fr.from_int; step with from_int_spec fr_ok a ha as ⟨c, hc⟩; exact hc

@[step] theorem fr_to_int_spec {a : fr.Fr} {x : Nat} (ha : FrRepr a x) :
    fr.to_int a ⦃ c => limbsVal c.val = x ⦄ := by
  unfold fr.to_int; exact to_int_spec fr_ok ha q_gt_one

theorem fr_zero_repr : FrRepr fr.ZERO 0 := by
  unfold fr.ZERO; exact repr_zero (by have := q_gt_one; omega)

theorem fr_one_repr : FrRepr fr.ONE 1 := by
  have := repr_one fr_ok q_gt_one
  unfold FrRepr; unfold fr.ONE; unfold fr.FR at this; exact this

@[step] theorem fr_zero_spec : fr.zero ⦃ c => FrRepr c 0 ⦄ := by
  unfold fr.zero; simp only [WP.spec_ok]; exact fr_zero_repr

@[step] theorem fr_one_spec : fr.one ⦃ c => FrRepr c 1 ⦄ := by
  unfold fr.one; simp only [WP.spec_ok]; exact fr_one_repr

@[step] theorem is_canonical_spec {N : Usize} {m : mont.Modulus N} {p : Nat} (h : ModOk m p)
    (a : Std.Array U64 N) : mont.is_canonical m a ⦃ b => b = decide (limbsVal a.val < p) ⦄ := by
  unfold mont.is_canonical; step as ⟨b, hb⟩; rw [hb, h.hp]

/-- Decoding 32 octets at `off`: `some` of the element of their little-endian value if it is
    below $q$, else `none`. -/
@[step] theorem fr_from_le_checked_spec (bs : Slice U8) (off : Usize) (hb : off.val + 32 ≤ bs.length) :
    fr.from_le_checked bs off ⦃ o =>
      let v := leU8 ((bs.val.drop off.val).take 32)
      if v < JamCrypto.Bandersnatch.q then ∃ c, o = some c ∧ FrRepr c v else o = none ⦄ := by
  unfold fr.from_le_checked
  step with limbs_from_le_spec 4#usize bs off (by simpa using hb) as ⟨a, ha⟩
  step with is_canonical_spec fr_ok a as ⟨b, hb'⟩
  rw [ha] at hb'
  by_cases hlt : leU8 ((bs.val.drop off.val).take 32) < JamCrypto.Bandersnatch.q
  · simp only [hb', hlt, decide_true, ↓reduceIte]
    step with fr_from_int_spec a (by rw [ha]; exact hlt) as ⟨c, hc⟩
    exact ⟨c, rfl, by rw [← ha]; exact hc⟩
  · simp [hb', hlt]

/-- Encoding: the 32 little-endian octets of the value. -/
@[step] theorem fr_to_le_spec {a : fr.Fr} {x : Nat} (ha : FrRepr a x) :
    fr.to_le a ⦃ o => leU8 o.val = x ⦄ := by
  unfold fr.to_le
  step with fr_to_int_spec ha as ⟨c, hc⟩
  step*
  have hs : s.val.length = 32 := by rw [s_post]; simp
  have hs1 : s1.val = seg := by rw [s1_post2]; simp [List.drop_of_length_le, hs]
  rw [to_slice_mut_back_post, Std.Array.from_slice_val _ _ (by rw [hs1, s1_post]; rfl), hs1,
    s1_post1, hc]

theorem fr_ts_facts :
    fr.TS.s.val = 32 ∧
    limbsVal fr.TS.t.val = 12208678567578594777604504606729831043093128246378069236549469339647 ∧
    limbsVal fr.TS.t1h.val = (12208678567578594777604504606729831043093128246378069236549469339647 + 1) / 2 ∧
    limbsVal fr.TS.half.val = (JamCrypto.Bandersnatch.q - 1) / 2 ∧
    Repr JamCrypto.Bandersnatch.q fr.TS.z 7 := by
  rw [Spec.Bandersnatch.q_eq]
  unfold fr.TS
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [limbsVal, Std.Array.make]

@[step] theorem fr_is_square_spec {a : fr.Fr} {x : Nat} (ha : FrRepr a x) :
    fr.is_square a ⦃ b => b = JamCrypto.Modular.isSquare x JamCrypto.Bandersnatch.q ⦄ := by
  unfold fr.is_square
  exact is_square_spec fr_ok q_gt_one ha _ fr_ts_facts.2.2.2.1

/-- A Rust optional 𝔽_r element and a jam-lean optional value agree. -/
def OptFr (o : Option fr.Fr) (v : Option Nat) : Prop :=
  match o, v with
  | none, none => True
  | some a, some y => FrRepr a y
  | _, _ => False

/-- **Square root** in 𝔽_r: jam-lean's `Bandersnatch.sqrt`. -/
@[step] theorem fr_sqrt_spec {a : fr.Fr} {x : Nat} (ha : FrRepr a x) :
    fr.sqrt a ⦃ o => OptFr o (JamCrypto.Bandersnatch.sqrt x) ⦄ := by
  unfold fr.sqrt
  obtain ⟨hs, ht, ht1, hh, hz⟩ := fr_ts_facts
  step with sqrt_ts_spec fr_ok q_gt_one fr.TS _ 7 (by rw [hs]; norm_num) ht ht1 hh hz ha as ⟨o, ho⟩
  rw [Spec.Bandersnatch.sqrt_eq, ← hs]
  generalize JamCrypto.Modular.sqrtTS _ _ _ _ x = v at ho
  cases o <;> cases v <;> simp_all [OptRepr, OptFr, FrRepr]

/-- The sign of Bandersnatch's point encoding: $x > (q - 1)/2$. -/
@[step] theorem fr_gt_half_spec {a : fr.Fr} {x : Nat} (ha : FrRepr a x) :
    fr.gt_half a ⦃ b => b = decide (x > (JamCrypto.Bandersnatch.q - 1) / 2) ⦄ := by
  unfold fr.gt_half
  step with fr_to_int_spec ha as ⟨c, hc⟩
  step as ⟨b, hb⟩
  have : limbsVal fr.HALF.val = (JamCrypto.Bandersnatch.q - 1) / 2 := by
    rw [Spec.Bandersnatch.q_eq]; unfold fr.HALF; simp [limbsVal, Std.Array.make]
  rw [hb, this, hc]

/-- The parity of the value. -/
@[step] theorem fr_is_odd_spec {a : fr.Fr} {x : Nat} (ha : FrRepr a x) :
    fr.is_odd a ⦃ b => b = decide (x % 2 = 1) ⦄ := by
  unfold fr.is_odd
  step with fr_to_int_spec ha as ⟨c, hc⟩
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

/-- The element of the small integer `v` ($v < 2^{64} < q$). -/
@[step] theorem fr_from_u64_spec (v : U64) : fr.from_u64 v ⦃ c => FrRepr c v.val ⦄ := by
  unfold fr.from_u64
  step as ⟨a, ha⟩
  have hv : limbsVal a.val = v.val := by
    rw [ha, Std.Array.set_val_eq, Std.Array.repeat_val]
    simp [List.replicate_succ, limbsVal]
  step with fr_from_int_spec a (by rw [hv, Spec.Bandersnatch.q_eq]; scalar_tac) as ⟨c, hc⟩
  rw [hv] at hc; exact hc

end Refines.JamCryptoField
