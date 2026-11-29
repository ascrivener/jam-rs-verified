import Refines.JamBandersnatch.Transcript

/-! # Hash to curve (`crates/jam-bandersnatch/src/h2c.rs`) -/

open Aeneas Aeneas.Std Result

namespace Refines.JamBandersnatch

open jam_bandersnatch Refines.JamCryptoField Bridge
open JamCrypto (Point)
open JamCrypto.Bandersnatch (q r curve montB montAoverB oneOverB2)

theorem MONT_B_repr : FrRepr h2c.MONT_B montB := by
  unfold h2c.MONT_B; apply frRepr_const <;>
    simp [Spec.Bandersnatch.q_eq, Spec.Bandersnatch.montB_eq, limbsVal, Std.Array.make]

theorem MONT_A_OVER_B_repr : FrRepr h2c.MONT_A_OVER_B montAoverB := by
  unfold h2c.MONT_A_OVER_B; apply frRepr_const <;>
    simp [Spec.Bandersnatch.q_eq, Spec.Bandersnatch.montAoverB_eq, limbsVal, Std.Array.make]

theorem ONE_OVER_B2_repr : FrRepr h2c.ONE_OVER_B2 oneOverB2 := by
  unfold h2c.ONE_OVER_B2; apply frRepr_const <;>
    simp [Spec.Bandersnatch.q_eq, Spec.Bandersnatch.oneOverB2_eq, limbsVal, Std.Array.make]

theorem ELL2_Z_repr : FrRepr h2c.ELL2_Z 5 := by
  unfold h2c.ELL2_Z; apply frRepr_const <;> simp [Spec.Bandersnatch.q_eq, limbsVal, Std.Array.make]

open Spec.Bandersnatch (ell2Den ell2X1 ell2G ell2Odd ell2X ell2Y ell2Pt ell2With)

/-- $g(x) = x^3 + j x^2 + x / B^2$ (`Spec.Bandersnatch.ell2G`). -/
@[step] theorem ell2_g_spec {a : jam_crypto_field.fr.Fr} {x : Nat} (ha : FrRepr a x) :
    h2c.ell2_g a ⦃ c => FrRepr c (ell2G x) ⦄ := by
  unfold h2c.ell2_g ell2G
  step with fr_sq_spec ha as ⟨x2, hx2⟩
  step with fr_mul_spec hx2 ha as ⟨f, hf⟩
  step with fr_mul_spec MONT_A_OVER_B_repr hx2 as ⟨f1, hf1⟩
  step with fr_add_spec hf hf1 as ⟨f2, hf2⟩
  step with fr_mul_spec ha ONE_OVER_B2_repr as ⟨f3, hf3⟩
  step with fr_add_spec hf2 hf3 as ⟨c, hc⟩
  convert hc using 1
  apply mod_eq_of_zmod
  push_cast [ZMod.natCast_mod]
  ring

theorem ret_ok {α : Type} {P : α → Prop} {x : α} (h : P x) : (ok x : Result α) ⦃ y => P y ⦄ := by
  simpa [WP.spec_ok] using h

/-- The tail of Elligator 2 (from $y_0$ to the point) computes `ell2Pt`. -/
theorem ell2_tail (inv : Nat → Nat)
    (hinv : ∀ a v, FrRepr a v → jam_crypto_field.fr.inv a ⦃ c => FrRepr c (inv v) ⦄)
    (x y f : jam_crypto_field.fr.Fr) (XV YV : Nat) (hx : FrRepr x XV) (hy : FrRepr y YV)
    (hf : FrRepr f 1) :
    (do
      let s ← jam_crypto_field.fr.mul x h2c.MONT_B
      let t ← jam_crypto_field.fr.mul y h2c.MONT_B
      let tv1 ← jam_crypto_field.fr.add s f
      let tv2 ← jam_crypto_field.fr.mul tv1 t
      let b2 ← jam_crypto_field.fr.is_zero tv2
      if b2 then do
        let f7 ← jam_crypto_field.fr.zero
        let p ← edwards.of_affine f7 f
        ok (some p)
      else do
        let inv ← jam_crypto_field.fr.inv tv2
        let f7 ← jam_crypto_field.fr.mul inv tv1
        let ex ← jam_crypto_field.fr.mul f7 s
        let f8 ← jam_crypto_field.fr.mul inv t
        let f9 ← jam_crypto_field.fr.sub s f
        let ey ← jam_crypto_field.fr.mul f8 f9
        let p ← edwards.of_affine ex ey
        ok (some p)) ⦃ o => OptPt o (ell2Pt inv (XV * montB % q) (YV * montB % q)) ⦄ := by
  unfold ell2Pt
  step with fr_mul_spec hx MONT_B_repr as ⟨s, hs⟩
  step with fr_mul_spec hy MONT_B_repr as ⟨t, ht⟩
  step with fr_add_spec hs hf as ⟨tv1, htv1⟩
  step with fr_mul_spec htv1 ht as ⟨tv2, htv2⟩
  step with fr_is_zero_spec htv2 as ⟨b2, hb2⟩
  generalize hS : XV * montB % q = SV at hs
  generalize hT : YV * montB % q = TV at ht
  rw [← hS, ← hT] at *
  subst hb2
  by_cases hz : (XV * montB % q + 1) % q * (YV * montB % q) % q = 0
  · simp only [hz, decide_true, ↓reduceIte, beq_self_eq_true]
    step with fr_zero_spec as ⟨z0, hz0⟩
    step with of_affine_spec hz0 hf as ⟨P, hP⟩
    exact hP
  · have hz' : ((XV * montB % q + 1) % q * (YV * montB % q) % q == 0) = false := by simpa using hz
    simp only [hz, decide_false, ↓reduceIte, Bool.false_eq_true, hz']
    step with hinv _ _ htv2 as ⟨iv, hiv⟩
    step with fr_mul_spec hiv htv1 as ⟨f7, hf7⟩
    step with fr_mul_spec hf7 hs as ⟨ex, hex⟩
    step with fr_mul_spec hiv ht as ⟨f8, hf8⟩
    step with fr_sub_spec hs hf as ⟨f9, hf9⟩
    step with fr_mul_spec hf8 hf9 as ⟨ey, hey⟩
    step with of_affine_spec hex hey as ⟨P, hP⟩
    exact hP

theorem ell2With_none (sq : Nat → Option Nat) (isSq : Nat → Bool) (inv : Nat → Nat) (u : Nat)
    (h : sq (ell2G (ell2X isSq inv u)) = none) : ell2With sq isSq inv u = none := by
  unfold ell2With; rw [h, Option.bind_none]

theorem ell2With_some (sq : Nat → Option Nat) (isSq : Nat → Bool) (inv : Nat → Nat) (u y0 : Nat)
    (h : sq (ell2G (ell2X isSq inv u)) = some y0) : ell2With sq isSq inv u =
      ell2Pt inv (ell2X isSq inv u * montB % q) (ell2Y (ell2Odd isSq inv u) y0 * montB % q) := by
  unfold ell2With; rw [h, Option.bind_some]

theorem optPt_none : OptPt none none := trivial

/-- The Rust Elligator 2 computes `ell2With` for any functions the field operations compute. -/
theorem elligator2_generic (sq : Nat → Option Nat) (isSq : Nat → Bool) (inv : Nat → Nat)
    (hsq : ∀ a v, FrRepr a v → jam_crypto_field.fr.sqrt a ⦃ o => OptFr o (sq v) ⦄)
    (hisSq : ∀ a v, FrRepr a v → jam_crypto_field.fr.is_square a ⦃ b => b = isSq v ⦄)
    (hinv : ∀ a v, FrRepr a v → jam_crypto_field.fr.inv a ⦃ c => FrRepr c (inv v) ⦄)
    {a : jam_crypto_field.fr.Fr} {u : Nat} (ha : FrRepr a u) :
    h2c.elligator2 a ⦃ o => OptPt o (ell2With sq isSq inv u) ⦄ := by
  unfold h2c.elligator2
  step with fr_one_spec as ⟨f, hf⟩
  step with fr_sq_spec ha as ⟨f1, hf1⟩
  step with fr_mul_spec ELL2_Z_repr hf1 as ⟨f2, hf2⟩
  step with fr_add_spec hf hf2 as ⟨den1, hden1⟩
  have hden1' : FrRepr den1 (ell2Den u) := by
    unfold ell2Den; convert hden1 using 1; rw [Nat.add_mod_mod]
  step with fr_is_zero_spec hden1' as ⟨b, hb⟩
  have hden : (if b = true then ok f else ok den1) ⦃ den =>
      FrRepr den (if (ell2Den u == 0) = true then 1 else ell2Den u) ⦄ := by
    by_cases hD : ell2Den u = 0
    · simp only [hb, hD, decide_true, ↓reduceIte, beq_self_eq_true]; exact ret_ok hf
    · have : (ell2Den u == 0) = false := by simpa using hD
      simp only [hb, hD, decide_false, ↓reduceIte, Bool.false_eq_true, this]; exact ret_ok hden1'
  step with hden as ⟨den, hden_r⟩
  step with hinv _ _ hden_r as ⟨f3, hf3⟩
  step with fr_mul_spec MONT_A_OVER_B_repr hf3 as ⟨f4, hf4⟩
  step with fr_neg_spec hf4 as ⟨x1, hx1⟩
  have hx1' : FrRepr x1 (ell2X1 inv u) := hx1
  step with ell2_g_spec hx1' as ⟨gx1, hgx1⟩
  step with fr_neg_spec hx1' as ⟨f5, hf5⟩
  step with fr_sub_spec hf5 MONT_A_OVER_B_repr as ⟨x2, hx2⟩
  step with hisSq _ _ hgx1 as ⟨odd, hodd⟩
  have hodd' : odd = ell2Odd isSq inv u := hodd
  have hx : (if odd = true then ok x1 else ok x2) ⦃ x => FrRepr x (ell2X isSq inv u) ⦄ := by
    unfold ell2X
    rw [← hodd']
    by_cases ho : odd = true
    · simp only [ho, ↓reduceIte]; exact ret_ok hx1'
    · simp only [ho, ↓reduceIte, Bool.false_eq_true]; exact ret_ok hx2
  step with hx as ⟨x, hx_r⟩
  step with ell2_g_spec hx_r as ⟨f6, hf6⟩
  step with hsq _ _ hf6 as ⟨o, ho⟩
  cases hsv : sq (ell2G (ell2X isSq inv u)) with
  | none =>
    rw [ell2With_none sq isSq inv u hsv]
    rw [hsv] at ho
    cases o with
    | none => exact ret_ok optPt_none
    | some _ => exact absurd ho id
  | some y0v =>
    rw [ell2With_some sq isSq inv u y0v hsv]
    rw [hsv] at ho
    cases o with
    | none => exact absurd ho id
    | some y0 =>
      step with fr_is_odd_spec ho as ⟨b1, hb1⟩
      have hy : (if (b1 != odd) = true then jam_crypto_field.fr.neg y0 else ok y0) ⦃ y =>
          FrRepr y (ell2Y (ell2Odd isSq inv u) y0v) ⦄ := by
        unfold ell2Y
        rw [← hodd']
        have e : (b1 != odd) = ((y0v % 2 == 1) != odd) := by rw [hb1]; congr 1
        rw [e]
        by_cases hc : ((y0v % 2 == 1) != odd) = true
        · simp only [hc, ↓reduceIte]; exact fr_neg_spec ho
        · simp only [hc, ↓reduceIte, Bool.false_eq_true]; exact ret_ok ho
      step with hy as ⟨y, hy_r⟩
      exact ell2_tail inv hinv x y f _ _ hx_r hy_r hf

/-- **Elligator 2**: jam-lean's `Bandersnatch.elligator2`. -/
@[step] theorem elligator2_spec {a : jam_crypto_field.fr.Fr} {u : Nat} (ha : FrRepr a u) :
    h2c.elligator2 a ⦃ o => OptPt o (JamCrypto.Bandersnatch.elligator2 u) ⦄ := by
  rw [Spec.Bandersnatch.elligator2_eq]
  exact elligator2_generic _ _ _ (fun _ _ h => fr_sqrt_spec h) (fun _ _ h => fr_is_square_spec h)
    (fun _ _ h => fr_inv_spec h) ha

end Refines.JamBandersnatch
