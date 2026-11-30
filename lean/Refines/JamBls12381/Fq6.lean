import Refines.JamBls12381.Fq2

/-! # $\mathbb{F}_{q^6}$ (`crates/jam-bls12381/src/fq6.rs`) against jam-lean's `Pairing.Fq6`

`Fq6Repr`: the three $\mathbb{F}_{q^2}$ coordinates, componentwise. Every operation, with no
hypotheses. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamBls12381

open jam_bls12381 Refines.JamCryptoField Spec.Bls12381

/-- The Rust $\mathbb{F}_{q^6}$ element represents jam-lean's, coordinate by coordinate. -/
def Fq6Repr (X : fq6.Fq6) (x : JamCrypto.Pairing.Fq6) : Prop :=
  Fq2Repr X.c0 x.c0 ∧ Fq2Repr X.c1 x.c1 ∧ Fq2Repr X.c2 x.c2

@[step] theorem fq6_zero_spec : fq6.zero ⦃ c => Fq6Repr c JamCrypto.Pairing.Fq6.zero ⦄ := by
  unfold fq6.zero
  step with fq2_zero_spec as ⟨a, ha⟩
  rw [fq6_zero_eq]; exact ⟨ha, ha, ha⟩

@[step] theorem fq6_one_spec : fq6.one ⦃ c => Fq6Repr c JamCrypto.Pairing.Fq6.one ⦄ := by
  unfold fq6.one
  step with fq2_one_spec as ⟨a, ha⟩
  step with fq2_zero_spec as ⟨b, hb⟩
  rw [fq6_one_eq]; exact ⟨ha, hb, hb⟩

@[step] theorem fq6_add_spec {X Y : fq6.Fq6} {x y : JamCrypto.Pairing.Fq6} (hx : Fq6Repr X x)
    (hy : Fq6Repr Y y) : fq6.add X Y ⦃ c => Fq6Repr c (x.add y) ⦄ := by
  unfold fq6.add
  step with fq2_add_spec hx.1 hy.1 as ⟨a, ha⟩
  step with fq2_add_spec hx.2.1 hy.2.1 as ⟨b, hb⟩
  step with fq2_add_spec hx.2.2 hy.2.2 as ⟨c, hc⟩
  rw [fq6_add_eq]; exact ⟨ha, hb, hc⟩

@[step] theorem fq6_sub_spec {X Y : fq6.Fq6} {x y : JamCrypto.Pairing.Fq6} (hx : Fq6Repr X x)
    (hy : Fq6Repr Y y) : fq6.sub X Y ⦃ c => Fq6Repr c (x.sub y) ⦄ := by
  unfold fq6.sub
  step with fq2_sub_spec hx.1 hy.1 as ⟨a, ha⟩
  step with fq2_sub_spec hx.2.1 hy.2.1 as ⟨b, hb⟩
  step with fq2_sub_spec hx.2.2 hy.2.2 as ⟨c, hc⟩
  rw [fq6_sub_eq]; exact ⟨ha, hb, hc⟩

@[step] theorem fq6_neg_spec {X : fq6.Fq6} {x : JamCrypto.Pairing.Fq6} (hx : Fq6Repr X x) :
    fq6.neg X ⦃ c => Fq6Repr c x.neg ⦄ := by
  unfold fq6.neg
  step with fq2_neg_spec hx.1 as ⟨a, ha⟩
  step with fq2_neg_spec hx.2.1 as ⟨b, hb⟩
  step with fq2_neg_spec hx.2.2 as ⟨c, hc⟩
  rw [fq6_neg_eq]; exact ⟨ha, hb, hc⟩

@[step] theorem fq6_mul_spec {X Y : fq6.Fq6} {x y : JamCrypto.Pairing.Fq6} (hx : Fq6Repr X x)
    (hy : Fq6Repr Y y) : fq6.mul X Y ⦃ c => Fq6Repr c (x.mul y) ⦄ := by
  obtain ⟨h0, h1, h2⟩ := hx
  obtain ⟨g0, g1, g2⟩ := hy
  unfold fq6.mul
  step with fq2_mul_spec h0 g0 as ⟨t0, ht0⟩
  step with fq2_mul_spec h1 g1 as ⟨t1, ht1⟩
  step with fq2_mul_spec h2 g2 as ⟨t2, ht2⟩
  step with fq2_add_spec h1 h2 as ⟨u12, hu12⟩
  step with fq2_add_spec g1 g2 as ⟨v12, hv12⟩
  step with fq2_mul_spec hu12 hv12 as ⟨m12, hm12⟩
  step with fq2_add_spec ht1 ht2 as ⟨s12, hs12⟩
  step with fq2_sub_spec hm12 hs12 as ⟨d12, hd12⟩
  step with fq2_mul_xi_spec hd12 as ⟨e12, he12⟩
  step with fq2_add_spec ht0 he12 as ⟨c0, hc0⟩
  step with fq2_add_spec h0 h1 as ⟨u01, hu01⟩
  step with fq2_add_spec g0 g1 as ⟨v01, hv01⟩
  step with fq2_mul_spec hu01 hv01 as ⟨m01, hm01⟩
  step with fq2_add_spec ht0 ht1 as ⟨s01, hs01⟩
  step with fq2_sub_spec hm01 hs01 as ⟨d01, hd01⟩
  step with fq2_mul_xi_spec ht2 as ⟨e2, he2⟩
  step with fq2_add_spec hd01 he2 as ⟨c1, hc1⟩
  step with fq2_add_spec h0 h2 as ⟨u02, hu02⟩
  step with fq2_add_spec g0 g2 as ⟨v02, hv02⟩
  step with fq2_mul_spec hu02 hv02 as ⟨m02, hm02⟩
  step with fq2_add_spec ht0 ht2 as ⟨s02, hs02⟩
  step with fq2_sub_spec hm02 hs02 as ⟨d02, hd02⟩
  step with fq2_add_spec hd02 ht1 as ⟨c2, hc2⟩
  rw [fq6_mul_eq]; exact ⟨hc0, hc1, hc2⟩

@[step] theorem fq6_mul_v_spec {X : fq6.Fq6} {x : JamCrypto.Pairing.Fq6} (hx : Fq6Repr X x) :
    fq6.mul_v X ⦃ c => Fq6Repr c x.mulV ⦄ := by
  unfold fq6.mul_v
  step with fq2_mul_xi_spec hx.2.2 as ⟨a, ha⟩
  rw [fq6_mulV_eq]; exact ⟨ha, hx.1, hx.2.1⟩

@[step] theorem fq6_scale_spec {X : fq6.Fq6} {x : JamCrypto.Pairing.Fq6} {K : jam_crypto_field.fq.Fq}
    {k : Nat} (hx : Fq6Repr X x) (hk : FqRepr K k) : fq6.scale X K ⦃ c => Fq6Repr c (x.scale k) ⦄ := by
  unfold fq6.scale
  step with fq2_scale_spec hx.1 hk as ⟨a, ha⟩
  step with fq2_scale_spec hx.2.1 hk as ⟨b, hb⟩
  step with fq2_scale_spec hx.2.2 hk as ⟨c, hc⟩
  rw [fq6_scale_eq]; exact ⟨ha, hb, hc⟩

@[step] theorem fq6_inv_spec {X : fq6.Fq6} {x : JamCrypto.Pairing.Fq6} (hx : Fq6Repr X x) :
    fq6.inv X ⦃ c => Fq6Repr c x.inv ⦄ := by
  obtain ⟨h0, h1, h2⟩ := hx
  unfold fq6.inv
  step with fq2_sq_spec h0 as ⟨a0, ha0⟩
  step with fq2_mul_spec h1 h2 as ⟨a1, ha1⟩
  step with fq2_mul_xi_spec ha1 as ⟨a2, ha2⟩
  step with fq2_sub_spec ha0 ha2 as ⟨t0, ht0⟩
  step with fq2_sq_spec h2 as ⟨b0, hb0⟩
  step with fq2_mul_xi_spec hb0 as ⟨b1, hb1⟩
  step with fq2_mul_spec h0 h1 as ⟨b2, hb2⟩
  step with fq2_sub_spec hb1 hb2 as ⟨t1, ht1⟩
  step with fq2_sq_spec h1 as ⟨c0, hc0⟩
  step with fq2_mul_spec h0 h2 as ⟨c1, hc1⟩
  step with fq2_sub_spec hc0 hc1 as ⟨t2, ht2⟩
  step with fq2_mul_spec h0 ht0 as ⟨d0, hd0⟩
  step with fq2_mul_spec h2 ht1 as ⟨d1, hd1⟩
  step with fq2_mul_spec h1 ht2 as ⟨d2, hd2⟩
  step with fq2_add_spec hd1 hd2 as ⟨d3, hd3⟩
  step with fq2_mul_xi_spec hd3 as ⟨d4, hd4⟩
  step with fq2_add_spec hd0 hd4 as ⟨d, hd⟩
  step with fq2_inv_spec hd as ⟨di, hdi⟩
  step with fq2_mul_spec ht0 hdi as ⟨r0, hr0⟩
  step with fq2_mul_spec ht1 hdi as ⟨r1, hr1⟩
  step with fq2_mul_spec ht2 hdi as ⟨r2, hr2⟩
  rw [fq6_inv_eq]; exact ⟨hr0, hr1, hr2⟩

@[step] theorem fq6_eq_spec {X Y : fq6.Fq6} {x y : JamCrypto.Pairing.Fq6} (hx : Fq6Repr X x)
    (hy : Fq6Repr Y y) : fq6.eq X Y ⦃ r => r = (x == y) ⦄ := by
  unfold fq6.eq
  rw [fq6_beq_eq]
  step with fq2_eq_spec hx.1 hy.1 as ⟨r0, hr0⟩
  subst hr0
  cases x.c0 == y.c0
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, WP.spec_ok]
  · simp only [↓reduceIte, Bool.true_and]
    step with fq2_eq_spec hx.2.1 hy.2.1 as ⟨r1, hr1⟩
    subst hr1
    cases x.c1 == y.c1
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, WP.spec_ok]
    · simp only [↓reduceIte, Bool.true_and]
      exact fq2_eq_spec hx.2.2 hy.2.2

end Refines.JamBls12381
