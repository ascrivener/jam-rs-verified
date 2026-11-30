import Generated.JamBandersnatch.Funs
import Refines.JamCryptoField
import Spec.Bandersnatch

/-! # The Bandersnatch curve (`crates/jam-bandersnatch/src/edwards.rs`)

`PtRepr P p`: the Rust point `P` (four 𝔽_r elements) represents jam-lean's point `p`
(`JamCrypto.Point`, four naturals), coordinate by coordinate (`FrRepr`). Each operation computes
jam-lean's `Curve` operation on `Bandersnatch.curve`, exceptional cases included. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamBandersnatch

open jam_bandersnatch Refines.JamCryptoField Bridge
open JamCrypto (Point)
open JamCrypto.Bandersnatch (q curve)

/-- The Rust point `P` represents jam-lean's point `p`. -/
def PtRepr (P : edwards.Point) (p : Point) : Prop :=
  FrRepr P.x p.X ∧ FrRepr P.y p.Y ∧ FrRepr P.z p.Z ∧ FrRepr P.t p.T

theorem frRepr_const (a : jam_crypto_field.fr.Fr) (x : Nat) (hx : x < q)
    (h : limbsVal a.l.val = x * 2 ^ 256 % q) : FrRepr a x := ⟨by simpa using h, hx⟩

/-- A literal 𝔽_r constant: checked by computation. -/
macro "fr_const" : tactic => `(tactic| (apply frRepr_const <;>
  simp [Spec.Bandersnatch.q_eq, Spec.Bandersnatch.curve_d, Spec.Bandersnatch.curve_a, limbsVal,
    Std.Array.make]))

theorem D_repr : FrRepr edwards.D curve.d := by unfold edwards.D; fr_const

theorem A_repr : FrRepr edwards.A curve.a := by unfold edwards.A; fr_const

theorem INVALID_repr : PtRepr edwards.INVALID ⟨0, 0, 0, 0⟩ := by
  unfold edwards.INVALID; refine ⟨?_, ?_, ?_, ?_⟩ <;> fr_const

theorem ZERO_repr : PtRepr edwards.ZERO ⟨0, 1, 1, 0⟩ := by
  unfold edwards.ZERO; refine ⟨?_, ?_, ?_, ?_⟩ <;> fr_const

theorem q_pos : 0 < q := by have := q_gt_one; omega

/-- **Addition** (`add-2008-hwcd`, with its exceptional case): jam-lean's `curve.add`. -/
@[step] theorem add_spec {P Q : edwards.Point} {p p' : Point} (hP : PtRepr P p) (hQ : PtRepr Q p') :
    edwards.add P Q ⦃ R => PtRepr R (curve.add p p') ⦄ := by
  obtain ⟨hx1, hy1, hz1, ht1⟩ := hP
  obtain ⟨hx2, hy2, hz2, ht2⟩ := hQ
  unfold edwards.add
  step with fr_mul_spec hx1 hx2 as ⟨a, ha⟩
  step with fr_mul_spec hy1 hy2 as ⟨b, hb⟩
  step with fr_mul_spec ht1 ht2 as ⟨f, hf⟩
  step with fr_mul_spec D_repr hf as ⟨c, hc⟩
  step with fr_mul_spec hz1 hz2 as ⟨d, hd⟩
  step with fr_add_spec hx1 hy1 as ⟨f1, hf1⟩
  step with fr_add_spec hx2 hy2 as ⟨f2, hf2⟩
  step with fr_mul_spec hf1 hf2 as ⟨f3, hf3⟩
  step with fr_add_spec ha hb as ⟨f4, hf4⟩
  step with fr_sub_spec hf3 hf4 as ⟨e, he⟩
  step with fr_sub_spec hd hc as ⟨f5, hf5⟩
  step with fr_add_spec hd hc as ⟨g, hg⟩
  step with fr_mul_spec A_repr ha as ⟨f6, hf6⟩
  step with fr_sub_spec hb hf6 as ⟨h, hh⟩
  step with fr_mul_spec hf5 hg as ⟨z3, hz3⟩
  step with fr_is_zero_spec hz3 as ⟨b1, hb1⟩
  have hmul : (p.X + p.Y) % q * ((p'.X + p'.Y) % q) % q = (p.X + p.Y) * (p'.X + p'.Y) % q := by
    rw [← Nat.mul_mod]
  rw [hmul] at he
  rw [Spec.Bandersnatch.add_eq]
  simp only at *
  generalize hZ : JamCrypto.Modular.subMod (p.Z * p'.Z % q) (curve.d * (p.T * p'.T % q) % q) q *
      ((p.Z * p'.Z % q + curve.d * (p.T * p'.T % q) % q) % q) % q = Z3 at hz3 hb1
  by_cases hz : Z3 = 0
  · simp only [hb1, hz, decide_true, ↓reduceIte, WP.spec_ok, beq_self_eq_true]
    exact INVALID_repr
  · simp only [hb1, hz, decide_false, ↓reduceIte, Bool.false_eq_true]
    step with fr_mul_spec he hf5 as ⟨f7, hf7⟩
    step with fr_mul_spec hg hh as ⟨f8, hf8⟩
    step with fr_mul_spec he hh as ⟨f9, hf9⟩
    have hz' : (Z3 == 0) = false := by simpa using hz
    simp only [hz', Bool.false_eq_true, ↓reduceIte]
    exact ⟨hf7, hf8, hz3, hf9⟩

@[step] theorem neg_spec {P : edwards.Point} {p : Point} (hP : PtRepr P p) :
    edwards.neg P ⦃ R => PtRepr R (curve.neg p) ⦄ := by
  obtain ⟨hx, hy, hz, ht⟩ := hP
  unfold edwards.neg
  step with fr_neg_spec hx as ⟨f, hf⟩
  step with fr_neg_spec ht as ⟨f1, hf1⟩
  rw [Spec.Bandersnatch.neg_eq]
  exact ⟨hf, hy, hz, hf1⟩

@[step] theorem sub_spec {P Q : edwards.Point} {p p' : Point} (hP : PtRepr P p) (hQ : PtRepr Q p') :
    edwards.sub P Q ⦃ R => PtRepr R (curve.sub p p') ⦄ := by
  unfold edwards.sub
  step with neg_spec hQ as ⟨N, hN⟩
  step with add_spec hP hN as ⟨R, hR⟩
  rw [Spec.Bandersnatch.sub_eq]; exact hR

theorem PtRepr.mod {P : edwards.Point} {p : Point} (hP : PtRepr P p) (c : Point → Nat)
    (hc : c = Point.Z ∨ c = Point.X ∨ c = Point.Y ∨ c = Point.T) : c p % q = c p := by
  obtain ⟨hx, hy, hz, ht⟩ := hP
  rcases hc with rfl | rfl | rfl | rfl
  · exact Nat.mod_eq_of_lt hz.2
  · exact Nat.mod_eq_of_lt hx.2
  · exact Nat.mod_eq_of_lt hy.2
  · exact Nat.mod_eq_of_lt ht.2

@[step] theorem valid_spec {P : edwards.Point} {p : Point} (hP : PtRepr P p) :
    edwards.valid P ⦃ b => b = curve.valid p ⦄ := by
  unfold edwards.valid
  step with fr_is_zero_spec hP.2.2.1 as ⟨b, hb⟩
  rw [Spec.Bandersnatch.valid_eq, Nat.mod_eq_of_lt hP.2.2.1.2, hb]
  by_cases h : p.Z = 0 <;> simp [h]

@[step] theorem eq_spec {P Q : edwards.Point} {p p' : Point} (hP : PtRepr P p) (hQ : PtRepr Q p') :
    edwards.eq P Q ⦃ b => b = curve.eq p p' ⦄ := by
  obtain ⟨hx1, hy1, hz1, ht1⟩ := hP
  obtain ⟨hx2, hy2, hz2, ht2⟩ := hQ
  unfold edwards.eq
  rw [Spec.Bandersnatch.eq_eq]
  step with valid_spec ⟨hx1, hy1, hz1, ht1⟩ as ⟨b, hb⟩
  by_cases hv1 : curve.valid p = true
  · simp only [hb, hv1, ↓reduceIte, Bool.true_and]
    step with valid_spec ⟨hx2, hy2, hz2, ht2⟩ as ⟨b1, hb1⟩
    by_cases hv2 : curve.valid p' = true
    · simp only [hb1, hv2, ↓reduceIte, Bool.true_and]
      step with fr_mul_spec hx1 hz2 as ⟨f, hf⟩
      step with fr_mul_spec hx2 hz1 as ⟨f1, hf1⟩
      step with fr_eq_spec hf hf1 as ⟨b2, hb2⟩
      by_cases he : p.X * p'.Z % q = p'.X * p.Z % q
      · simp only [hb2, he, decide_true, ↓reduceIte, beq_self_eq_true, Bool.true_and]
        step with fr_mul_spec hy1 hz2 as ⟨f2, hf2⟩
        step with fr_mul_spec hy2 hz1 as ⟨f3, hf3⟩
        step with fr_eq_spec hf2 hf3 as ⟨b3, hb3⟩
        rw [hb3]
        by_cases h3 : p.Y * p'.Z % q = p'.Y * p.Z % q <;> simp [h3]
      · simp [hb2, he]
    · simp [hb1, hv2]
  · simp [hb, hv1]

@[step] theorem is_zero_spec {P : edwards.Point} {p : Point} (hP : PtRepr P p) :
    edwards.is_zero P ⦃ b => b = curve.isZero p ⦄ := by
  unfold edwards.is_zero
  rw [Spec.Bandersnatch.isZero_eq, Spec.Bandersnatch.zero_eq]
  exact eq_spec hP ZERO_repr

@[step] theorem to_affine_spec {P : edwards.Point} {p : Point} (hP : PtRepr P p) :
    edwards.to_affine P ⦃ r => FrRepr r.1 (curve.toAffine p).1 ∧ FrRepr r.2 (curve.toAffine p).2 ⦄ := by
  unfold edwards.to_affine
  step with fr_inv_spec hP.2.2.1 as ⟨zi, hzi⟩
  step with fr_mul_spec hP.1 hzi as ⟨f, hf⟩
  step with fr_mul_spec hP.2.1 hzi as ⟨f1, hf1⟩
  rw [Spec.Bandersnatch.toAffine_eq]
  exact ⟨hf, hf1⟩

@[step] theorem of_affine_spec {a b : jam_crypto_field.fr.Fr} {x y : Nat} (ha : FrRepr a x) (hb : FrRepr b y) :
    edwards.of_affine a b ⦃ R => PtRepr R (curve.ofAffine x y) ⦄ := by
  unfold edwards.of_affine
  step with fr_one_spec as ⟨f, hf⟩
  step with fr_mul_spec ha hb as ⟨f1, hf1⟩
  rw [Spec.Bandersnatch.ofAffine_eq, Nat.mod_eq_of_lt ha.2, Nat.mod_eq_of_lt hb.2]
  exact ⟨ha, hb, hf, hf1⟩

/-! ## Scalar multiplication -/

open Spec.Bandersnatch (smulBits smulStep)

theorem limb_testBit (l : List U64) (a b : Nat) (ha : a < l.length) (hb : b < 64) :
    (limbsVal l).testBit (64 * a + b) = (l[a].val).testBit b := by
  induction l generalizing a with
  | nil => simp at ha
  | cons x l ih =>
    rw [limbsVal_cons, Nat.add_comm, Nat.testBit_two_pow_mul_add _ (show x.val < 2 ^ 64 by scalar_tac)]
    cases a with
    | zero => simp [hb]
    | succ a =>
      simp only [show ¬ 64 * (a + 1) + b < 64 by omega, ↓reduceIte, List.getElem_cons_succ]
      rw [show 64 * (a + 1) + b - 64 = 64 * a + b by omega]
      exact ih a (by simp at ha; omega)

theorem smulBits_congr (k k' : Nat) (P : Point) (l l' : List Nat) (R : Point) (f : Nat → Nat)
    (hl : l' = l.map f) (hk : ∀ b ∈ l, k'.testBit (f b) = k.testBit b) :
    smulBits k' P l' R = smulBits k P l R := by
  subst hl
  induction l generalizing R with
  | nil => rfl
  | cons b l ih =>
    simp only [smulBits, List.map_cons, List.foldl_cons] at ih ⊢
    rw [show smulStep k' P R (f b) = smulStep k P R b by simp [smulStep, hk b (by simp)]]
    exact ih _ (fun b' hb' => hk b' (by simp [hb']))

theorem smul_inner_spec (P acc : edwards.Point) (pP pa : Point) (w : U64) (j : I32)
    (hP : PtRepr P pP) (ha : PtRepr acc pa) (hj0 : 0 ≤ j.val) (hj : j.val ≤ 64) :
    edwards.smul_loop0_loop0 P acc w j ⦃ R =>
      PtRepr R (smulBits w.val pP (List.range (64 - j.val.toNat)).reverse pa) ⦄ := by
  unfold edwards.smul_loop0_loop0
  split
  · have hj' : j.val < 64 := by scalar_tac
    step with add_spec ha ha as ⟨acc1, hacc1⟩
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    have hbit : (i2 = 1#u64) = (w.val.testBit (63 - j.val.toNat) = true) := by
      apply propext
      rw [Nat.testBit_eq_decide_div_mod_eq]
      simp only [decide_eq_true_eq]
      have hshift : i1.val = w.val / 2 ^ (63 - j.val.toNat) := by
        rw [hi1, Nat.shiftRight_eq_div_pow]; congr 2; scalar_tac
      constructor
      · intro h; have := congrArg UScalar.val h; rw [hi2, hshift] at this; simpa using this
      · intro h; apply UScalar.eq_of_val_eq; rw [hi2, hshift]; simpa using h
    by_cases hb : w.val.testBit (63 - j.val.toNat) = true
    · simp only [hbit, hb, ↓reduceIte]
      step with add_spec hacc1 hP as ⟨acc2, hacc2⟩
      step as ⟨j1, hj1⟩
      step with smul_inner_spec P acc2 pP _ w j1 hP hacc2 (by scalar_tac) (by scalar_tac) as ⟨R, hR⟩
      have hj1' : j1.val.toNat = j.val.toNat + 1 := by scalar_tac
      rw [hj1'] at hR
      obtain ⟨n, hn1, hn2, hn3⟩ : ∃ n, 64 - j.val.toNat = n + 1 ∧ 64 - (j.val.toNat + 1) = n ∧
          63 - j.val.toNat = n := ⟨63 - j.val.toNat, by omega, by omega, rfl⟩
      rw [hn2] at hR
      rw [hn1, List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append]
      rw [hn3] at hb
      simp only [smulBits, List.foldl_cons, smulStep, hb, ↓reduceIte]
      exact hR
    · have hb' : w.val.testBit (63 - j.val.toNat) = false := by simpa using hb
      simp only [hbit, hb', ↓reduceIte, Bool.false_eq_true]
      step as ⟨j1, hj1⟩
      step with smul_inner_spec P acc1 pP _ w j1 hP hacc1 (by scalar_tac) (by scalar_tac) as ⟨R, hR⟩
      have hj1' : j1.val.toNat = j.val.toNat + 1 := by scalar_tac
      rw [hj1'] at hR
      obtain ⟨n, hn1, hn2, hn3⟩ : ∃ n, 64 - j.val.toNat = n + 1 ∧ 64 - (j.val.toNat + 1) = n ∧
          63 - j.val.toNat = n := ⟨63 - j.val.toNat, by omega, by omega, rfl⟩
      rw [hn2] at hR
      rw [hn1, List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append]
      rw [hn3] at hb'
      simp only [smulBits, List.foldl_cons, smulStep, hb', Bool.false_eq_true, ↓reduceIte]
      exact hR
  · have : 64 - j.val.toNat = 0 := by scalar_tac
    simp only [WP.spec_ok, this, List.range_zero, List.reverse_nil]
    exact ha
termination_by 64 - j.val.toNat
decreasing_by all_goals (simp at *; omega)

theorem smul_outer_spec (k : Std.Array U64 4#usize) (P acc : edwards.Point) (pP pa : Point) (i : Usize)
    (hP : PtRepr P pP) (ha : PtRepr acc pa) (hi : i.val ≤ 4) :
    edwards.smul_loop0 k P acc i ⦃ R =>
      PtRepr R (smulBits (limbsVal k.val) pP (List.range (64 * (4 - i.val))).reverse pa) ⦄ := by
  unfold edwards.smul_loop0
  split
  · have hi4 : i.val < 4 := by scalar_tac
    step as ⟨i1, hi1⟩
    step as ⟨w, hw⟩
    step with smul_inner_spec P acc pP pa w 0#i32 hP ha (by simp) (by simp) as ⟨acc1, hacc1⟩
    step as ⟨i2, hi2⟩
    step with smul_outer_spec k P acc1 pP _ i2 hP hacc1 (by scalar_tac) as ⟨R, hR⟩
    have e : 64 * (4 - i.val) = 64 * (4 - i2.val) + 64 := by scalar_tac
    rw [e, List.range_add, List.reverse_append, smulBits, List.foldl_append, ← smulBits, ← smulBits]
    convert hR using 2
    apply smulBits_congr _ _ _ _ _ _ (fun x => 64 * (4 - i2.val) + x) (by rw [List.map_reverse])
    intro b hb
    simp only [List.mem_reverse, List.mem_range] at hb
    rw [show 4 - i2.val = i1.val by scalar_tac, hw]
    exact limb_testBit k.val i1.val b (by simp; scalar_tac) hb
  · have : 4 - i.val = 0 := by scalar_tac
    simp only [WP.spec_ok, this, Nat.mul_zero, List.range_zero, List.reverse_nil]
    exact ha
termination_by 4 - i.val
decreasing_by scalar_decr_tac

/-- **Scalar multiplication**: jam-lean's `curve.smul k P` for the integer $k$ = `limbsVal k`
    (any $k < 2^{256}$; the Rust runs over all 256 bits, jam-lean from the top set bit). -/
@[step] theorem smul_spec (k : Std.Array U64 4#usize) {P : edwards.Point} {p : Point} (hP : PtRepr P p) :
    edwards.smul k P ⦃ R => PtRepr R (curve.smul (limbsVal k.val) p) ⦄ := by
  unfold edwards.smul
  step with smul_outer_spec k P edwards.ZERO p ⟨0, 1, 1, 0⟩ 0#usize hP ZERO_repr (by simp) as ⟨R, hR⟩
  have hk : limbsVal k.val < 2 ^ 256 := by
    have := limbsVal_lt k.val; simpa using this
  rw [← Spec.Bandersnatch.smul_pad _ _ 256 hk, Spec.Bandersnatch.zero_eq]
  simpa using hR

end Refines.JamBandersnatch
