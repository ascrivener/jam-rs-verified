import Refines.JamCryptoField.Fq
import Generated.JamBls12381.Funs

/-! # $\mathbb{F}_{q^2}$ (`crates/jam-bls12381/src/fq2.rs`) against jam-lean's `Pairing.Fq2`

`Fq2Repr X x`: each coordinate of the Rust element represents (`FqRepr`) jam-lean's. A
componentwise, logic-free relation, like `PtRepr`. Every operation, with no hypotheses. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamBls12381

open jam_bls12381 Refines.JamCryptoField Spec.Bls12381

/-- The Rust $\mathbb{F}_{q^2}$ element represents jam-lean's, coordinate by coordinate. -/
def Fq2Repr (X : fq2.Fq2) (x : JamCrypto.Pairing.Fq2) : Prop := FqRepr X.a x.a ∧ FqRepr X.b x.b

theorem decide_eq_beq (x y : Nat) : decide (x = y) = (x == y) := by
  by_cases h : x = y <;> simp [h]

@[step] theorem fq2_zero_spec : fq2.zero ⦃ c => Fq2Repr c JamCrypto.Pairing.Fq2.zero ⦄ := by
  unfold fq2.zero
  step with fq_zero_spec as ⟨a, ha⟩
  rw [fq2_zero_eq]; exact ⟨ha, ha⟩

@[step] theorem fq2_one_spec : fq2.one ⦃ c => Fq2Repr c JamCrypto.Pairing.Fq2.one ⦄ := by
  unfold fq2.one
  step with fq_one_spec as ⟨a, ha⟩
  step with fq_zero_spec as ⟨b, hb⟩
  rw [fq2_one_eq]; exact ⟨ha, hb⟩

@[step] theorem fq2_add_spec {X Y : fq2.Fq2} {x y : JamCrypto.Pairing.Fq2} (hx : Fq2Repr X x)
    (hy : Fq2Repr Y y) : fq2.add X Y ⦃ c => Fq2Repr c (x.add y) ⦄ := by
  unfold fq2.add
  step with fq_add_spec hx.1 hy.1 as ⟨a, ha⟩
  step with fq_add_spec hx.2 hy.2 as ⟨b, hb⟩
  rw [fq2_add_eq]; exact ⟨ha, hb⟩

@[step] theorem fq2_sub_spec {X Y : fq2.Fq2} {x y : JamCrypto.Pairing.Fq2} (hx : Fq2Repr X x)
    (hy : Fq2Repr Y y) : fq2.sub X Y ⦃ c => Fq2Repr c (x.sub y) ⦄ := by
  unfold fq2.sub
  step with fq_sub_spec hx.1 hy.1 as ⟨a, ha⟩
  step with fq_sub_spec hx.2 hy.2 as ⟨b, hb⟩
  rw [fq2_sub_eq]; exact ⟨ha, hb⟩

@[step] theorem fq2_neg_spec {X : fq2.Fq2} {x : JamCrypto.Pairing.Fq2} (hx : Fq2Repr X x) :
    fq2.neg X ⦃ c => Fq2Repr c x.neg ⦄ := by
  unfold fq2.neg
  step with fq_neg_spec hx.1 as ⟨a, ha⟩
  step with fq_neg_spec hx.2 as ⟨b, hb⟩
  rw [fq2_neg_eq]; exact ⟨ha, hb⟩

@[step] theorem fq2_mul_spec {X Y : fq2.Fq2} {x y : JamCrypto.Pairing.Fq2} (hx : Fq2Repr X x)
    (hy : Fq2Repr Y y) : fq2.mul X Y ⦃ c => Fq2Repr c (x.mul y) ⦄ := by
  unfold fq2.mul
  step with fq_mul_spec hx.1 hy.1 as ⟨t0, ht0⟩
  step with fq_mul_spec hx.2 hy.2 as ⟨t1, ht1⟩
  step with fq_add_spec hx.1 hx.2 as ⟨u, hu⟩
  step with fq_add_spec hy.1 hy.2 as ⟨v, hv⟩
  step with fq_mul_spec hu hv as ⟨s, hs⟩
  step with fq_sub_spec ht0 ht1 as ⟨a, ha⟩
  step with fq_sub_spec hs ht0 as ⟨w, hw⟩
  step with fq_sub_spec hw ht1 as ⟨b, hb⟩
  rw [fq2_mul_eq]; exact ⟨ha, hb⟩

@[step] theorem fq2_sq_spec {X : fq2.Fq2} {x : JamCrypto.Pairing.Fq2} (hx : Fq2Repr X x) :
    fq2.sq X ⦃ c => Fq2Repr c x.sq ⦄ := by
  unfold fq2.sq
  step with fq_add_spec hx.1 hx.2 as ⟨u, hu⟩
  step with fq_sub_spec hx.1 hx.2 as ⟨v, hv⟩
  step with fq_mul_spec hu hv as ⟨a, ha⟩
  step with fq_add_spec hx.1 hx.1 as ⟨w, hw⟩
  step with fq_mul_spec hw hx.2 as ⟨b, hb⟩
  rw [fq2_sq_eq]; exact ⟨ha, hb⟩

@[step] theorem fq2_scale_spec {X : fq2.Fq2} {x : JamCrypto.Pairing.Fq2} {K : jam_crypto_field.fq.Fq}
    {k : Nat} (hx : Fq2Repr X x) (hk : FqRepr K k) : fq2.scale X K ⦃ c => Fq2Repr c (x.scale k) ⦄ := by
  unfold fq2.scale
  step with fq_mul_spec hx.1 hk as ⟨a, ha⟩
  step with fq_mul_spec hx.2 hk as ⟨b, hb⟩
  rw [fq2_scale_eq]; exact ⟨ha, hb⟩

@[step] theorem fq2_mul_xi_spec {X : fq2.Fq2} {x : JamCrypto.Pairing.Fq2} (hx : Fq2Repr X x) :
    fq2.mul_xi X ⦃ c => Fq2Repr c x.mulXi ⦄ := by
  unfold fq2.mul_xi
  step with fq_sub_spec hx.1 hx.2 as ⟨a, ha⟩
  step with fq_add_spec hx.1 hx.2 as ⟨b, hb⟩
  rw [fq2_mulXi_eq]; exact ⟨ha, hb⟩

@[step] theorem fq2_inv_spec {X : fq2.Fq2} {x : JamCrypto.Pairing.Fq2} (hx : Fq2Repr X x) :
    fq2.inv X ⦃ c => Fq2Repr c x.inv ⦄ := by
  unfold fq2.inv
  step with fq_sq_spec hx.1 as ⟨s0, hs0⟩
  step with fq_sq_spec hx.2 as ⟨s1, hs1⟩
  step with fq_add_spec hs0 hs1 as ⟨n, hn⟩
  step with fq_inv_euclid_spec hn as ⟨d, hd⟩
  step with fq_mul_spec hx.1 hd as ⟨a, ha⟩
  step with fq_mul_spec hx.2 hd as ⟨m, hm⟩
  step with fq_neg_spec hm as ⟨b, hb⟩
  rw [fq2_inv_eq]; exact ⟨ha, hb⟩

@[step] theorem fq2_is_zero_spec {X : fq2.Fq2} {x : JamCrypto.Pairing.Fq2} (hx : Fq2Repr X x) :
    fq2.is_zero X ⦃ r => r = x.isZero ⦄ := by
  unfold fq2.is_zero
  rw [fq2_isZero_eq]
  step with fq_is_zero_spec hx.1 as ⟨r0, hr0⟩
  subst hr0
  rw [decide_eq_beq]
  cases x.a == 0
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, WP.spec_ok]
  · simp only [↓reduceIte, Bool.true_and]
    step with fq_is_zero_spec hx.2 as ⟨r1, hr1⟩
    rw [hr1, decide_eq_beq]

@[step] theorem fq2_conj_spec {X : fq2.Fq2} {x : JamCrypto.Pairing.Fq2} (hx : Fq2Repr X x) :
    fq2.conj X ⦃ c => Fq2Repr c x.conj ⦄ := by
  unfold fq2.conj
  step with fq_neg_spec hx.2 as ⟨b, hb⟩
  rw [fq2_conj_eq]; exact ⟨hx.1, hb⟩

@[step] theorem fq2_eq_spec {X Y : fq2.Fq2} {x y : JamCrypto.Pairing.Fq2} (hx : Fq2Repr X x)
    (hy : Fq2Repr Y y) : fq2.eq X Y ⦃ r => r = (x == y) ⦄ := by
  unfold fq2.eq
  rw [fq2_beq_eq]
  step with fq_eq_spec hx.1 hy.1 as ⟨r0, hr0⟩
  subst hr0
  rw [decide_eq_beq]
  cases x.a == y.a
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, WP.spec_ok]
  · simp only [↓reduceIte, Bool.true_and]
    step with fq_eq_spec hx.2 hy.2 as ⟨r1, hr1⟩
    rw [hr1, decide_eq_beq]

end Refines.JamBls12381
