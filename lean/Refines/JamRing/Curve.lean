import Refines.JamRing.Field
import Bridge.Sha512

/-! # The ring curve (`crates/jam-ring/src/curve.rs`) against jam-lean's `Ring.Curve`

`CAff`, `CExt`: each coordinate represents (`FrRepr`) jam-lean's; componentwise, logic-free. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamRing

open jam_ring jam_crypto_field Refines.JamCryptoField Spec.Ring Bridge
open JamCrypto.Ring.Curve (Aff Ext)

def CAff (P : curve.Aff) (p : Aff) : Prop := FrRepr P.x p.x ∧ FrRepr P.y p.y
def CExt (P : curve.Ext) (p : Ext) : Prop := FrRepr P.x p.x ∧ FrRepr P.y p.y ∧ FrRepr P.t p.t ∧ FrRepr P.z p.z

theorem a_spec : curve.a ⦃ c => FrRepr c JamCrypto.Ring.Curve.A ⦄ := by
  unfold curve.a
  have h : limbsVal curve.A_INT.val = JamCrypto.Ring.Curve.A := by
    rw [Curve.A_eq, R_val]; unfold curve.A_INT; simp [limbsVal, Std.Array.make]
  step with fr_from_int_spec curve.A_INT (by rw [h, Curve.A_eq, ← Rq]; rw [R_val]; norm_num) as ⟨c, hc⟩
  rw [← h]; exact hc

theorem d_spec : curve.d ⦃ c => FrRepr c JamCrypto.Ring.Curve.D ⦄ := by
  unfold curve.d
  have h : limbsVal curve.D_INT.val = JamCrypto.Ring.Curve.D := by
    rw [Curve.D_eq]; unfold curve.D_INT; simp [limbsVal, Std.Array.make]
  step with fr_from_int_spec curve.D_INT (by rw [h, Curve.D_eq, ← Rq]; rw [R_val]; norm_num) as ⟨c, hc⟩
  rw [← h]; exact hc

theorem ext_zero_spec : curve.ext_zero ⦃ c => CExt c Ext.zero ⦄ := by
  unfold curve.ext_zero
  step with fr_zero_spec as ⟨z, hz⟩
  step with fr_one_spec as ⟨o, ho⟩
  rw [Curve.zero_eq]; exact ⟨hz, ho, hz, ho⟩

theorem to_ext_spec {P : curve.Aff} {p : Aff} (h : CAff P p) : curve.to_ext P ⦃ c => CExt c p.toExt ⦄ := by
  unfold curve.to_ext
  step with rmul h.1 h.2 as ⟨t, ht⟩
  step with fr_one_spec as ⟨o, ho⟩
  rw [Curve.toExt_eq]; exact ⟨h.1, h.2, ht, ho⟩

theorem on_curve_spec {P : curve.Aff} {p : Aff} (h : CAff P p) :
    curve.on_curve P ⦃ r => r = JamCrypto.Ring.Curve.onCurve p ⦄ := by
  unfold curve.on_curve
  step with rsq h.1 as ⟨x2, hx2⟩
  step with rsq h.2 as ⟨y2, hy2⟩
  step with a_spec as ⟨a, ha⟩
  step with rmul ha hx2 as ⟨f1, hf1⟩
  step with radd hf1 hy2 as ⟨lhs, hl⟩
  step with fr_one_spec as ⟨o, ho⟩
  step with d_spec as ⟨d, hd⟩
  step with rmul hx2 hy2 as ⟨f4, hf4⟩
  step with rmul hd hf4 as ⟨f5, hf5⟩
  step with radd ho hf5 as ⟨rhs, hr⟩
  step with fr_eq_spec hl hr as ⟨b, hb⟩
  rw [hb, Curve.onCurve_eq]; by_cases h : (JamCrypto.Fr.add (JamCrypto.Fr.mul JamCrypto.Ring.Curve.A (JamCrypto.Fr.sq p.x)) (JamCrypto.Fr.sq p.y)) = JamCrypto.Fr.add 1 (JamCrypto.Fr.mul JamCrypto.Ring.Curve.D (JamCrypto.Fr.mul (JamCrypto.Fr.sq p.x) (JamCrypto.Fr.sq p.y))) <;> simp [h]

theorem add_e_spec {P Q : curve.Ext} {p q : Ext} (hp : CExt P p) (hq : CExt Q q) :
    curve.add_e P Q ⦃ c => CExt c (JamCrypto.Ring.Curve.addE p q) ⦄ := by
  obtain ⟨px, py, pt, pz⟩ := hp
  obtain ⟨qx, qy, qt, qz⟩ := hq
  unfold curve.add_e
  step with rmul px qx as ⟨a1, ha1⟩
  step with rmul py qy as ⟨b, hb⟩
  step with d_spec as ⟨d, hd⟩
  step with rmul pt qt as ⟨f1, hf1⟩
  step with rmul hd hf1 as ⟨c, hc⟩
  step with rmul pz qz as ⟨dd, hdd⟩
  step with radd px py as ⟨f2, hf2⟩
  step with radd qx qy as ⟨f3, hf3⟩
  step with rmul hf2 hf3 as ⟨f4, hf4⟩
  step with rsub hf4 ha1 as ⟨f5, hf5⟩
  step with rsub hf5 hb as ⟨e, he⟩
  step with rsub hdd hc as ⟨f6, hf6⟩
  step with radd hdd hc as ⟨g, hg⟩
  step with a_spec as ⟨a, ha⟩
  step with rmul ha ha1 as ⟨f8, hf8⟩
  step with rsub hb hf8 as ⟨h, hh⟩
  step with rmul he hf6 as ⟨f9, hf9⟩
  step with rmul hg hh as ⟨f10, hf10⟩
  step with rmul he hh as ⟨f11, hf11⟩
  step with rmul hf6 hg as ⟨f12, hf12⟩
  rw [Curve.addE_eq]; exact ⟨hf9, hf10, hf11, hf12⟩

theorem dbl_e_spec {P : curve.Ext} {p : Ext} (hp : CExt P p) :
    curve.dbl_e P ⦃ c => CExt c (JamCrypto.Ring.Curve.dblE p) ⦄ := by
  obtain ⟨px, py, pt, pz⟩ := hp
  unfold curve.dbl_e
  step with rsq px as ⟨a1, ha1⟩
  step with rsq py as ⟨b, hb⟩
  step with rsq pz as ⟨f, hf⟩
  step with radd hf hf as ⟨c, hc⟩
  step with a_spec as ⟨a, ha⟩
  step with rmul ha ha1 as ⟨dd, hdd⟩
  step with radd px py as ⟨f2, hf2⟩
  step with rsq hf2 as ⟨f3, hf3⟩
  step with rsub hf3 ha1 as ⟨f4, hf4⟩
  step with rsub hf4 hb as ⟨e, he⟩
  step with radd hdd hb as ⟨g, hg⟩
  step with rsub hg hc as ⟨f5, hf5⟩
  step with rsub hdd hb as ⟨h, hh⟩
  step with rmul he hf5 as ⟨f6, hf6⟩
  step with rmul hg hh as ⟨f7, hf7⟩
  step with rmul he hh as ⟨f8, hf8⟩
  step with rmul hf5 hg as ⟨f9, hf9⟩
  rw [Curve.dblE_eq]; exact ⟨hf6, hf7, hf8, hf9⟩

theorem is_zero_e_spec {P : curve.Ext} {p : Ext} (hp : CExt P p) :
    curve.is_zero_e P ⦃ r => r = p.isZero ⦄ := by
  obtain ⟨px, py, pt, pz⟩ := hp
  unfold curve.is_zero_e
  rw [Curve.isZero_eq]
  step with fr_is_zero_spec px as ⟨b, hb⟩
  by_cases h0 : p.x = 0
  · simp only [hb, h0, decide_true, ↓reduceIte, beq_self_eq_true, Bool.true_and]
    step with fr_eq_spec py pz as ⟨b1, hb1⟩
    by_cases h1 : p.y = p.z
    · simp only [hb1, h1, decide_true, ↓reduceIte, beq_self_eq_true, Bool.true_and]
      step with fr_is_zero_spec pz as ⟨b2, hb2⟩
      rw [hb2]; by_cases h2 : p.z = 0 <;> simp [h2]
    · simp [hb1, h1]
  · simp [hb, h0]

theorem to_aff_spec {P : curve.Ext} {p : Ext} (hp : CExt P p) :
    curve.to_aff P ⦃ c => CAff c p.toAff ⦄ := by
  obtain ⟨px, py, pt, pz⟩ := hp
  unfold curve.to_aff
  step with rinv pz as ⟨zi, hzi⟩
  step with rmul px hzi as ⟨f, hf⟩
  step with rmul py hzi as ⟨f1, hf1⟩
  rw [Curve.toAff_eq]; exact ⟨hf, hf1⟩

/-! ## Vectors of points -/

/-- A Rust vector represents a jam-lean array entry by entry under `R`. -/
def VRel {α β : Type} [Inhabited β] (R : α → β → Prop) (l : List α) (v : Array β) : Prop :=
  l.length = v.size ∧ ∀ i (h : i < l.length), R l[i] v[i]!

theorem vrel_nil {α β : Type} [Inhabited β] (R : α → β → Prop) : VRel R [] #[] := ⟨rfl, fun i h => absurd h (by simp)⟩

theorem vrel_push {α β : Type} [Inhabited β] {R : α → β → Prop} {l : List α} {v : Array β} (h : VRel R l v)
    {a : α} {x : β} (ha : R a x) : VRel R (l ++ [a]) (v.push x) := by
  refine ⟨by simp [h.1], fun i hi => ?_⟩
  simp only [List.length_append, List.length_singleton] at hi
  by_cases hil : i < l.length
  · rw [List.getElem_append_left hil]
    have hv : (v.push x)[i]! = v[i]! := by
      have : i < v.size := by rw [← h.1]; exact hil
      simp [getElem!_def, Array.getElem?_push, this, Nat.ne_of_lt this]
    rw [hv]; exact h.2 i hil
  · have : i = l.length := by omega
    subst this
    rw [List.getElem_append_right (by omega)]
    simp only [Nat.sub_self, List.getElem_cons_zero]
    have hv : (v.push x)[l.length]! = x := by simp [h.1]
    rw [hv]; exact ha

/-- A prefix: the first `l.length` entries of `v` are represented. -/
def VPre {α β : Type} [Inhabited β] (R : α → β → Prop) (l : List α) (v : Array β) : Prop :=
  l.length ≤ v.size ∧ ∀ i (h : i < l.length), R l[i] v[i]!

theorem vpre_push {α β : Type} [Inhabited β] {R : α → β → Prop} {l : List α} {v : Array β} (h : VPre R l v)
    (hl : l.length < v.size) {a : α} (ha : R a v[l.length]!) : VPre R (l ++ [a]) v := by
  refine ⟨by simp; omega, fun i hi => ?_⟩
  simp only [List.length_append, List.length_singleton] at hi
  by_cases hil : i < l.length
  · rw [List.getElem_append_left hil]; exact h.2 i hil
  · have : i = l.length := by omega
    subst this
    rw [List.getElem_append_right (by omega)]
    simpa using ha

theorem vpre_full {α β : Type} [Inhabited β] {R : α → β → Prop} {l : List α} {v : Array β} (h : VPre R l v)
    (hl : l.length = v.size) : VRel R l v := ⟨hl, h.2⟩

theorem map_get! {β γ : Type} [Inhabited β] [Inhabited γ] (f : β → γ) (P : Array β) (i : Nat) (h : i < P.size) :
    (P.map f)[i]! = f P[i]! := by
  rw [getElem!_pos (P.map f) i (by simpa using h), getElem!_pos P i h, Array.getElem_map]

theorem batchInv_size (X : Array Nat) : (JamCrypto.Fr.batchInv X).size = X.size := by
  rw [batchInv_eq]; simp only []; rw [bStep2_size]; simp

theorem norm_loop0_spec (ps : Slice curve.Ext) (P : Array Ext) (hP : VRel CExt ps.val P) (n : Usize)
    (hn : n.val = ps.length) (zs : alloc.vec.Vec fr.Fr) (i : Usize) (hi : i.val ≤ n.val)
    (hzs : VPre FrRepr zs.val (P.map (·.z))) (hzl : zs.val.length = i.val) :
    curve.normalize_loop0 ps n zs i ⦃ r => FrVec r.val (P.map (·.z)) ⦄ := by
  unfold curve.normalize_loop0
  split
  · have hil : i.val < ps.length := by scalar_tac
    step as ⟨e, he⟩
    have hzl' : zs.length < Usize.max := by simp only [alloc.vec.Vec.length]; scalar_tac
    step with alloc.vec.Vec.push_spec zs e.z hzl' as ⟨zs1, hzs1⟩
    step as ⟨i1, hi1⟩
    apply norm_loop0_spec ps P hP n hn zs1 i1 (by scalar_tac)
    · rw [hzs1]
      have hiP : i.val < P.size := by rw [← hP.1]; exact hil
      refine vpre_push hzs (by rw [hzl, Array.size_map]; exact hiP) ?_
      have := (hP.2 i.val hil).2.2.2
      rw [he, hzl, map_get! _ P i.val hiP]; exact this
    · rw [hzs1]; simp [hzl, hi1]
  · simp only [WP.spec_ok]
    have : i.val = ps.length := by scalar_tac
    exact vpre_full hzs (by rw [hzl, this, Array.size_map, ← hP.1])
termination_by n.val - i.val
decreasing_by scalar_decr_tac

theorem zipmap_get (P : Array Ext) (I : Array Nat) (hI : I.size = P.size) (j : Nat) (hj : j < P.size) :
    ((P.zip I).map fun (p, zi) => (⟨JamCrypto.Fr.mul p.x zi, JamCrypto.Fr.mul p.y zi⟩ : Aff))[j]! =
      ⟨JamCrypto.Fr.mul P[j]!.x I[j]!, JamCrypto.Fr.mul P[j]!.y I[j]!⟩ := by
  rw [getElem!_pos _ j (by simp [hI]; exact hj), Array.getElem_map, Array.getElem_zip,
    getElem!_pos P j hj, getElem!_pos I j (by rw [hI]; exact hj)]

theorem norm_loop1_spec (ps : Slice curve.Ext) (P : Array Ext) (hP : VRel CExt ps.val P) (n : Usize)
    (hn : n.val = ps.length) (inv : alloc.vec.Vec fr.Fr) (I : Array Nat) (hI : FrVec inv.val I)
    (hIs : I.size = P.size) (out : alloc.vec.Vec curve.Aff) (j : Usize) (hj : j.val ≤ n.val)
    (hout : VPre CAff out.val ((P.zip I).map fun (p, zi) => (⟨JamCrypto.Fr.mul p.x zi, JamCrypto.Fr.mul p.y zi⟩ : Aff)))
    (hol : out.val.length = j.val) :
    curve.normalize_loop1 ps n inv out j ⦃ r =>
      VRel CAff r.val ((P.zip I).map fun (p, zi) => (⟨JamCrypto.Fr.mul p.x zi, JamCrypto.Fr.mul p.y zi⟩ : Aff)) ⦄ := by
  unfold curve.normalize_loop1
  have hPs : P.size = ps.length := hP.1.symm
  split
  · have hjl : j.val < ps.length := by scalar_tac
    step as ⟨e, he⟩
    have hil : j.val < inv.val.length := by rw [hI.1, hIs, hPs]; exact hjl
    step as ⟨f, hf⟩
    have hfi : FrRepr f I[j.val]! := by rw [hf]; exact frVec_get hI j.val hil
    have hpe := hP.2 j.val hjl
    rw [← he] at hpe
    step with rmul hpe.1 hfi as ⟨f1, hf1⟩
    step with rmul hpe.2.1 hfi as ⟨f2, hf2⟩
    have hol' : out.length < Usize.max := by simp only [alloc.vec.Vec.length]; scalar_tac
    step with alloc.vec.Vec.push_spec out _ hol' as ⟨out1, hout1⟩
    step as ⟨j1, hj1⟩
    apply norm_loop1_spec ps P hP n hn inv I hI hIs out1 j1 (by scalar_tac)
    · rw [hout1]
      refine vpre_push hout (by rw [hol]; simp [hIs, hPs]; exact hjl) ?_
      rw [hol, zipmap_get P I hIs j.val (by rw [hPs]; exact hjl)]
      exact ⟨hf1, hf2⟩
    · rw [hout1]; simp [hol, hj1]
  · simp only [WP.spec_ok]
    have : j.val = ps.length := by scalar_tac
    exact vpre_full hout (by rw [hol, this]; simp [hIs, hPs])
termination_by n.val - j.val
decreasing_by scalar_decr_tac

theorem deref_val {T : Type} (v : alloc.vec.Vec T) : (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref]

/-- Affine conversion with one inversion: jam-lean's `Curve.normalize`. -/
theorem normalize_spec (ps : Slice curve.Ext) (P : Array Ext) (hP : VRel CExt ps.val P) :
    curve.normalize ps ⦃ r => VRel CAff r.val (JamCrypto.Ring.Curve.normalize P) ⦄ := by
  unfold curve.normalize
  rw [Curve.normalize_eq]
  step with norm_loop0_spec ps P hP (Slice.len ps) (by simp) (alloc.vec.Vec.new fr.Fr) 0#usize (by simp)
    ⟨by simp, fun i h => absurd h (by simp)⟩ (by simp) as ⟨zs, hzs⟩
  step with batch_inv_spec (alloc.vec.Vec.deref zs) (P.map (fun p : Ext => p.z)) (by rw [deref_val]; exact hzs) as ⟨inv, hinv⟩
  have hIs : (JamCrypto.Fr.batchInv (P.map (·.z))).size = P.size := by rw [batchInv_size]; simp
  exact norm_loop1_spec ps P hP (Slice.len ps) (by simp) inv _ hinv hIs (alloc.vec.Vec.new curve.Aff) 0#usize
    (by simp) ⟨by simp, fun i h => absurd h (by simp)⟩ (by simp)

/-! ## Windowed scalar multiplication -/

theorem nibble_list (l : List U64) (q r : Nat) (hq : q < l.length) (hr : r < 16) :
    limbsVal l / 2 ^ (64 * q + 4 * r) % 16 = l[q].val / 2 ^ (4 * r) % 16 := by
  induction l generalizing q with
  | nil => simp at hq
  | cons x l ih =>
    have hx : x.val < 2 ^ 64 := by scalar_tac
    cases q with
    | zero =>
      simp only [limbsVal, Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero]
      have h64 : (2 : Nat) ^ 64 = 2 ^ (4 * r) * (16 * 2 ^ (60 - 4 * r)) := by
        rw [show (16 : Nat) = 2 ^ 4 by norm_num, ← pow_add, ← pow_add]; congr 1; omega
      rw [h64, Nat.mul_assoc, Nat.add_mul_div_left _ _ (by positivity), Nat.mul_assoc, Nat.add_mul_mod_self_left]
    | succ q =>
      simp only [limbsVal, List.getElem_cons_succ]
      simp only [List.length_cons] at hq
      rw [show 64 * (q + 1) + 4 * r = 64 + (64 * q + 4 * r) by ring, pow_add, ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hx, Nat.zero_add]
      exact ih q (by omega)

theorem digit_val (k : Std.Array U64 4#usize) (j : Nat) (hj : j < 64) :
    limbsVal k.val >>> (4 * j) % 16 = (k.val[j / 16]!).val >>> (4 * (j % 16)) % 16 := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  have hl : k.val.length = 4 := by simp
  rw [getElem!_pos k.val (j / 16) (by rw [hl]; omega)]
  rw [← nibble_list k.val (j / 16) (j % 16) (by rw [hl]; omega) (Nat.mod_lt _ (by norm_num)),
    show 64 * (j / 16) + 4 * (j % 16) = 4 * j by omega]

theorem digit_spec (k : Std.Array U64 4#usize) (j : Usize) (hj : j.val < 64) :
    curve.digit k j ⦃ r => r.val = limbsVal k.val >>> (4 * j.val) % 16 ⦄ := by
  unfold curve.digit
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  step as ⟨r, hr⟩
  have hk : (k.val[i.val]'(by simp; scalar_tac)) = k.val[j.val / 16]! := by
    rw [getElem!_pos k.val (j.val / 16) (by simp; omega)]; simp only [hi]
  rw [hr, hi4, digit_val k j.val hj, hi1, hi3, hi2, hk]

theorem tblStep_size (p : Ext) (n : Nat) (t : Array Ext) : ((Curve.tblStep p)^[n] t).size = t.size + n := by
  induction n generalizing t with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply, ih]; simp [Curve.tblStep]; omega

theorem tbl_loop_spec (P : curve.Ext) (p : Ext) (hp : CExt P p) (tbl : alloc.vec.Vec curve.Ext) (i : I32)
    (n : Nat) (hn : i.val = n) (hn14 : n ≤ 14)
    (ht : VRel CExt tbl.val ((Curve.tblStep p)^[n] #[Ext.zero, p])) :
    curve.smul_w_loop0 P tbl i ⦃ r => VRel CExt r.val ((Curve.tblStep p)^[14] #[Ext.zero, p]) ⦄ := by
  unfold curve.smul_w_loop0
  have hsz : tbl.val.length = 2 + n := by rw [ht.1, tblStep_size]; simp
  split
  · have hn' : n < 14 := by scalar_tac
    step as ⟨i2, hi2⟩
    step as ⟨last, hlast⟩
    have hl := ht.2 i2.val (by scalar_tac)
    rw [← hlast] at hl
    step with add_e_spec hl hp as ⟨e, he⟩
    have htl : tbl.length < Usize.max := by simp only [alloc.vec.Vec.length]; scalar_tac
    step with alloc.vec.Vec.push_spec tbl e htl as ⟨tbl1, htbl1⟩
    step as ⟨i3, hi3⟩
    apply tbl_loop_spec P p hp tbl1 i3 (n + 1) (by scalar_tac) (by omega)
    rw [htbl1, Function.iterate_succ_apply']
    have hback : ((Curve.tblStep p)^[n] #[Ext.zero, p]).back! = ((Curve.tblStep p)^[n] #[Ext.zero, p])[i2.val]! := by
      rw [Array.back!, tblStep_size]; simp only [List.size_toArray, List.length_cons, List.length_nil]
      congr 1; scalar_tac
    generalize (Curve.tblStep p)^[n] #[Ext.zero, p] = X at ht hback he hl ⊢
    unfold Curve.tblStep
    rw [hback]
    exact vrel_push ht he
  · simp only [WP.spec_ok]
    have : n = 14 := by scalar_tac
    rw [← this]; exact ht
termination_by 14 - n
decreasing_by scalar_decr_tac

theorem win_loop_spec (k : Std.Array U64 4#usize) (tbl : alloc.vec.Vec curve.Ext) (TBL : Array Ext)
    (ht : VRel CExt tbl.val TBL) (hts : TBL.size = 16) (nd : Usize) (hnd : nd.val ≤ 64)
    (acc : curve.Ext) (j : Usize) (hj : j.val ≤ nd.val)
    (hacc : CExt acc ((List.range' 0 j.val).foldl (Curve.wStep TBL (limbsVal k.val) nd.val) Ext.zero)) :
    curve.smul_w_loop1 k tbl nd acc j ⦃ r =>
      CExt r ((List.range' 0 nd.val).foldl (Curve.wStep TBL (limbsVal k.val) nd.val) Ext.zero) ⦄ := by
  unfold curve.smul_w_loop1
  split
  · have hjn : j.val < nd.val := by scalar_tac
    have hr : List.range' 0 (j.val + 1) = List.range' 0 j.val ++ [j.val] := by
      rw [List.range'_1_concat]; simp
    have hst : (List.range' 0 (j.val + 1)).foldl (Curve.wStep TBL (limbsVal k.val) nd.val) Ext.zero =
        Curve.wStep TBL (limbsVal k.val) nd.val
          ((List.range' 0 j.val).foldl (Curve.wStep TBL (limbsVal k.val) nd.val) Ext.zero) j.val := by
      rw [hr, List.foldl_append]; rfl
    generalize (List.range' 0 j.val).foldl (Curve.wStep TBL (limbsVal k.val) nd.val) Ext.zero = A at hacc hst
    step with dbl_e_spec hacc as ⟨e, he⟩
    step with dbl_e_spec he as ⟨e1, he1⟩
    step with dbl_e_spec he1 as ⟨e2, he2⟩
    step with dbl_e_spec he2 as ⟨acc1, hacc1⟩
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step with digit_spec k i1 (by scalar_tac) as ⟨dg, hdg⟩
    have hidx : i1.val = nd.val - 1 - j.val := by rw [hi1, hi]
    rw [hidx] at hdg
    have hd16 : dg.val < 16 := by rw [hdg]; exact Nat.mod_lt _ (by norm_num)
    by_cases h0 : dg.val = 0
    · have : (dg != 0#u64) = false := by
        simp only [bne_eq_false_iff_eq]; exact UScalar.eq_of_val_eq h0
      simp only [this, Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
      step as ⟨j1, hj1⟩
      apply win_loop_spec k tbl TBL ht hts nd hnd acc1 j1 (by scalar_tac)
      rw [hj1, hst]
      unfold Curve.wStep; simp only []; rw [← hdg, h0]; simpa using hacc1
    · have : (dg != 0#u64) = true := by
        simp only [bne_iff_ne, ne_eq]; intro h; exact h0 (by rw [h]; rfl)
      simp only [this, ↓reduceIte]
      step as ⟨i2, hi2⟩
      have hi2v : i2.val = dg.val := by
        rw [hi2, UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt
        have : (2 : Nat) ^ 4 ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) (by
          rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h])
        omega
      have hil : i2.val < tbl.val.length := by rw [ht.1, hts, hi2v]; exact hd16
      step as ⟨e3, he3⟩
      have hte := ht.2 i2.val hil
      rw [← he3, hi2v] at hte
      step with add_e_spec hacc1 hte as ⟨acc2, hacc2⟩
      step as ⟨j1, hj1⟩
      apply win_loop_spec k tbl TBL ht hts nd hnd acc2 j1 (by scalar_tac)
      rw [hj1, hst]
      unfold Curve.wStep; simp only []; rw [← hdg]
      have h0' : (dg.val != 0) = true := by simp [h0]
      simp only [h0', ↓reduceIte]; exact hacc2
  · simp only [WP.spec_ok]
    have : j.val = nd.val := by scalar_tac
    rw [this] at hacc; exact hacc
termination_by nd.val - j.val
decreasing_by all_goals scalar_decr_tac

/-- Windowed scalar multiplication: jam-lean's `Curve.smulW` by the integer `limbsVal k`. -/
theorem smul_w_spec {P : curve.Ext} {p : Ext} (hp : CExt P p) (k : Std.Array U64 4#usize) :
    curve.smul_w P k ⦃ r => CExt r (JamCrypto.Ring.Curve.smulW p (limbsVal k.val)) ⦄ := by
  unfold curve.smul_w
  rw [Curve.smulW_eq]
  step with ext_zero_spec as ⟨e, he⟩
  step with alloc.vec.Vec.push_spec (alloc.vec.Vec.new curve.Ext) e (by simp; scalar_tac) as ⟨tbl, htbl⟩
  step with alloc.vec.Vec.push_spec tbl P (by simp [htbl]; scalar_tac) as ⟨tbl1, htbl1⟩
  have h0 : VRel CExt tbl1.val ((Curve.tblStep p)^[0] #[Ext.zero, p]) := by
    rw [htbl1, htbl]
    have := vrel_push (vrel_push (vrel_nil CExt) he) hp
    simpa using this
  step with tbl_loop_spec P p hp tbl1 0#i32 0 (by simp) (by norm_num) h0 as ⟨tbl2, htbl2⟩
  step with log2_n_spec k (by simp; scalar_tac) as ⟨l, hl⟩
  have hk : limbsVal k.val < 2 ^ 256 := by have := limbsVal_lt k.val; simpa using this
  have hlog : l.val ≤ 255 := by
    rw [hl]
    rcases Nat.eq_zero_or_pos (limbsVal k.val) with h | h
    · rw [h]; simp
    · have := (Nat.log2_lt (by omega)).mpr hk; omega
  step as ⟨i1, hi1⟩
  step as ⟨nd, hnd⟩
  have hts : ((Curve.tblStep p)^[14] #[Ext.zero, p]).size = 16 := by rw [tblStep_size]; simp
  have hndv : nd.val = (Nat.log2 (limbsVal k.val) + 4) / 4 := by rw [hnd, hi1, hl]
  have := win_loop_spec k tbl2 _ htbl2 hts nd (by omega) e 0#usize (by simp) (by simpa using he)
  rw [hndv] at this
  exact this

theorem N_val : limbsVal curve.N_INT.val = JamCrypto.Ring.Curve.N := by
  rw [Curve.N_eq]; unfold curve.N_INT; simp [limbsVal, Std.Array.make]

/-- The subgroup check: jam-lean's `Curve.inSubgroup`. -/
theorem in_subgroup_spec {P : curve.Aff} {p : Aff} (hp : CAff P p) :
    curve.in_subgroup P ⦃ r => r = JamCrypto.Ring.Curve.inSubgroup p ⦄ := by
  unfold curve.in_subgroup
  rw [Curve.inSubgroup_eq]
  step with to_ext_spec hp as ⟨e, he⟩
  step with smul_w_spec he curve.N_INT as ⟨e1, he1⟩
  rw [N_val] at he1
  exact is_zero_e_spec he1

/-! ## Key decoding -/

theorem beU8_reverse (l : List U8) : beU8 l.reverse = leU8 l := by
  induction l with
  | nil => rfl
  | cons b l ih => rw [List.reverse_cons, beU8_append, ih]; simp [beU8, leU8]; ring

theorem ofLE_abytes (bs : Std.Array U8 32#usize) : JamCrypto.Field.ofLE (abytes bs) = leU8 bs.val := by
  rw [ofLE_eq, abytes, ← List.map_reverse, Spec.Bls12381.ofBE_eq, List.foldl_map]
  rw [← beU8_reverse, beU8]
  apply List.foldl_ext
  intro acc b _
  rw [UInt8.toNat_ofNat_of_lt' (show b.val < 256 by scalar_tac)]; ring

theorem limbs4 (v : Std.Array U64 4#usize) : ∃ a b c d : U64, v.val = [a, b, c, d] := by
  have hl : v.val.length = 4 := by simp
  match h : v.val, hl with
  | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩

theorem limbs4_val (a b c d : U64) :
    limbsVal [a, b, c, d] = a.val + 2 ^ 64 * b.val + 2 ^ 128 * c.val + 2 ^ 192 * d.val := by
  simp [limbsVal]; ring

theorem low192 (a b c : U64) : a.val + 2 ^ 64 * b.val + 2 ^ 128 * c.val < 2 ^ 192 := by
  have : a.val < 2 ^ 64 := by scalar_tac
  have : b.val < 2 ^ 64 := by scalar_tac
  have : c.val < 2 ^ 64 := by scalar_tac
  nlinarith

theorem top_bit (a b c d : U64) : limbsVal [a, b, c, d] / 2 ^ 255 = d.val / 2 ^ 63 := by
  rw [limbs4_val, show (2 : Nat) ^ 255 = 2 ^ 192 * 2 ^ 63 by norm_num, ← Nat.div_div_eq_div_mul]
  have := low192 a b c
  rw [show a.val + 2 ^ 64 * b.val + 2 ^ 128 * c.val + 2 ^ 192 * d.val =
    (a.val + 2 ^ 64 * b.val + 2 ^ 128 * c.val) + 2 ^ 192 * d.val by ring,
    Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt this, Nat.zero_add]

theorem low_bits (a b c d : U64) (d' : U64) (hd : d'.val = d.val % 2 ^ 63) :
    limbsVal [a, b, c, d'] = limbsVal [a, b, c, d] % 2 ^ 255 := by
  rw [limbs4_val, limbs4_val, hd]
  have := low192 a b c
  have h : (2 : Nat) ^ 255 = 2 ^ 192 * 2 ^ 63 := by norm_num
  rw [h]
  have hd : d.val % 2 ^ 63 < 2 ^ 63 := Nat.mod_lt _ (by positivity)
  conv_rhs => rw [← Nat.mod_add_div d.val (2 ^ 63)]
  rw [show a.val + 2 ^ 64 * b.val + 2 ^ 128 * c.val + 2 ^ 192 * (d.val % 2 ^ 63 + 2 ^ 63 * (d.val / 2 ^ 63)) =
      (a.val + 2 ^ 64 * b.val + 2 ^ 128 * c.val + 2 ^ 192 * (d.val % 2 ^ 63)) + (2 ^ 192 * 2 ^ 63) * (d.val / 2 ^ 63) by ring,
    Nat.add_mul_mod_self_left]
  symm
  apply Nat.mod_eq_of_lt
  nlinarith

/-- A Rust optional ring-curve point and a jam-lean one agree. -/
def OptCAff (o : Option curve.Aff) (v : Option Aff) : Prop :=
  match o, v with
  | none, none => True
  | some A, some a => CAff A a
  | _, _ => False

theorem spec_some {A : curve.Aff} {a : Aff} (h : CAff A a) :
    (ok (some A) : Result (Option curve.Aff)) ⦃ o => OptCAff o (some a) ⦄ := by
  simp only [WP.spec_ok, OptCAff]; exact h

/-- Key decoding without the subgroup check: jam-lean's `Curve.decodeUnchecked`. -/
theorem decode_unchecked_spec (bs : Std.Array U8 32#usize) :
    curve.decode_unchecked bs ⦃ o => OptCAff o (JamCrypto.Ring.Curve.decodeUnchecked (abytes bs)) ⦄ := by
  unfold curve.decode_unchecked
  rw [Curve.decodeUnchecked_eq, ofLE_abytes]
  have hlen : ((abytes bs).length != 32) = false := by simp [abytes]
  simp only [hlen, Bool.false_eq_true, ↓reduceIte]
  step as ⟨sl, hsl⟩
  step with limbs_from_le_spec 4#usize sl 0#usize (by simp [hsl]) as ⟨v, hv⟩
  have hV : limbsVal v.val = leU8 bs.val := by
    rw [hv, hsl, Array.val_to_slice]; simp [List.take_of_length_le]
  obtain ⟨a, b, c, d, hvl⟩ := limbs4 v
  step as ⟨i, hi⟩
  have hid : i = d := by rw [hi]; simp [hvl]
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  step as ⟨v1, hv1⟩
  have hi2v : i2.val = 2 ^ 63 := by rw [hi2]; simp [U64.size, U64.numBits]
  have hv1l : v1.val = [a, b, c, i3] := by rw [hv1, Std.Array.set_val_eq, hvl]; rfl
  have hY : limbsVal v1.val = leU8 bs.val % 2 ^ 255 := by
    rw [hv1l, low_bits a b c d i3 (by rw [hi3, hi2v, hid]), ← hvl, hV]
  have hneg : (i1 = 1#u64) ↔ leU8 bs.val ≥ 2 ^ 255 := by
    have h1 : i1.val = d.val / 2 ^ 63 := by rw [hi1, hid, Nat.shiftRight_eq_div_pow]
    have hd : d.val < 2 ^ 64 := by scalar_tac
    have ht := top_bit a b c d
    rw [← hvl, hV] at ht
    constructor
    · intro h; have : i1.val = 1 := by rw [h]; rfl
      have : leU8 bs.val / 2 ^ 255 = 1 := by rw [ht, ← h1, this]
      omega
    · intro h; apply UScalar.eq_of_val_eq
      have : leU8 bs.val / 2 ^ 255 ≥ 1 := (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
      have : d.val / 2 ^ 63 ≤ 1 := by omega
      show i1.val = 1; omega
  clear hi hv hvl hv1 hv1l hi1 hi3
  generalize leU8 bs.val = V at hY hneg
  step with fr_modulus_spec as ⟨md, hmd⟩
  step as ⟨b0, hb0⟩
  rw [hY, hmd] at hb0
  by_cases hc : V % 2 ^ 255 < JamCrypto.Fr.R
  · have : b0 = true := by rw [hb0]; exact decide_eq_true hc
    simp only [this, ↓reduceIte, show ¬ (V % 2 ^ 255 ≥ JamCrypto.Fr.R) by omega]
    step with fr_from_int_spec v1 (by rw [hY, ← Rq]; exact hc) as ⟨y, hy⟩
    rw [hY] at hy
    step with rsq hy as ⟨y2, hy2⟩
    step with a_spec as ⟨fa, hfa⟩
    step with d_spec as ⟨fd, hfd⟩
    step with rmul hfd hy2 as ⟨f2, hf2⟩
    step with rsub hfa hf2 as ⟨den, hden⟩
    step with fr_is_zero_spec hden as ⟨z, hz⟩
    by_cases h0 : JamCrypto.Fr.sub JamCrypto.Ring.Curve.A (JamCrypto.Fr.mul JamCrypto.Ring.Curve.D
        (JamCrypto.Fr.sq (V % 2 ^ 255))) = 0
    · have : z = true := by rw [hz]; exact decide_eq_true h0
      simp only [this, ↓reduceIte, h0, beq_self_eq_true, WP.spec_ok, OptCAff]
    · have : z = false := by rw [hz]; exact decide_eq_false h0
      have h0' : (JamCrypto.Fr.sub JamCrypto.Ring.Curve.A (JamCrypto.Fr.mul JamCrypto.Ring.Curve.D
        (JamCrypto.Fr.sq (V % 2 ^ 255))) == 0) = false := beq_false_of_ne h0
      simp only [this, Bool.false_eq_true, ↓reduceIte, h0']
      step with fr_one_spec as ⟨o1, ho1⟩
      step with rsub ho1 hy2 as ⟨f4, hf4⟩
      step with rinv hden as ⟨f5, hf5⟩
      step with rmul hf4 hf5 as ⟨x2, hx2⟩
      step with sqrt_spec hx2 as ⟨o, ho⟩
      generalize JamCrypto.Fr.sqrt? _ = SQ at ho ⊢
      cases o with
      | none =>
        cases SQ with
        | none => simp only [WP.spec_ok, OptCAff]
        | some _ => simp [OptFr] at ho
      | some x =>
        cases SQ with
        | none => simp [OptFr] at ho
        | some X =>
          simp only [OptFr] at ho
          simp only []
          step with rneg ho as ⟨nx, hnx⟩
          step with fr_to_int_spec hnx as ⟨a1, ha1⟩
          step with fr_to_int_spec ho as ⟨a2, ha2⟩
          step as ⟨b2, hb2⟩
          rw [ha1, ha2] at hb2
          by_cases hs : X ≤ JamCrypto.Fr.neg X
          · have : b2 = false := by rw [hb2]; simp; omega
            simp only [this, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, Std.bind_ok, hs]

            by_cases hn : i1 = 1#u64
            · have hV : V ≥ 2 ^ 255 := hneg.mp hn
              simp only [hn, ↓reduceIte, hV]; exact spec_some ⟨hnx, hy⟩
            · have hV : ¬ V ≥ 2 ^ 255 := fun h => hn (hneg.mpr h)
              simp only [hn, ↓reduceIte, hV]; exact spec_some ⟨ho, hy⟩
          · have : b2 = true := by rw [hb2]; simp; omega
            simp only [this, not_true_eq_false, ↓reduceIte, Std.bind_ok, hs]

            by_cases hn : i1 = 1#u64
            · have hV : V ≥ 2 ^ 255 := hneg.mp hn
              simp only [hn, ↓reduceIte, hV]; exact spec_some ⟨ho, hy⟩
            · have hV : ¬ V ≥ 2 ^ 255 := fun h => hn (hneg.mpr h)
              simp only [hn, ↓reduceIte, hV]; exact spec_some ⟨hnx, hy⟩
  · have : b0 = false := by rw [hb0]; exact decide_eq_false hc
    simp only [this, Bool.false_eq_true, ↓reduceIte, show V % 2 ^ 255 ≥ JamCrypto.Fr.R by omega, WP.spec_ok, OptCAff]

/-- **Key decoding** (on the curve, in the subgroup): jam-lean's `Curve.decode`. -/
theorem decode_spec (bs : Std.Array U8 32#usize) :
    curve.decode bs ⦃ o => OptCAff o (JamCrypto.Ring.Curve.decode (abytes bs)) ⦄ := by
  unfold curve.decode
  rw [Curve.decode_eq]
  step with decode_unchecked_spec bs as ⟨o, ho⟩
  generalize JamCrypto.Ring.Curve.decodeUnchecked (abytes bs) = D at ho ⊢
  cases o with
  | none =>
    cases D with
    | none => simp only [WP.spec_ok, OptCAff]
    | some _ => simp [OptCAff] at ho
  | some P =>
    cases D with
    | none => simp [OptCAff] at ho
    | some p =>
      simp only [OptCAff] at ho
      simp only []
      step with on_curve_spec ho as ⟨b, hb⟩
      by_cases h1 : JamCrypto.Ring.Curve.onCurve p = true
      · simp only [hb, h1, ↓reduceIte, Bool.true_and]
        step with in_subgroup_spec ho as ⟨b1, hb1⟩
        by_cases h2 : JamCrypto.Ring.Curve.inSubgroup p = true
        · simp only [hb1, h2, ↓reduceIte]; exact spec_some ho
        · simp only [hb1, h2, Bool.false_eq_true, ↓reduceIte, WP.spec_ok, OptCAff]
      · simp only [hb, h1, Bool.false_eq_true, ↓reduceIte, Bool.false_and, WP.spec_ok, OptCAff]

theorem const_aff (a b : Std.Array U64 4#usize) (x y : Nat) (ha : limbsVal a.val = x) (hb : limbsVal b.val = y)
    (hx : x < JamCrypto.Fr.R) (hy : y < JamCrypto.Fr.R) :
    (do let f ← fr.from_int a; let f1 ← fr.from_int b; ok ({ x := f, y := f1 } : curve.Aff)) ⦃ c => CAff c ⟨x, y⟩ ⦄ := by
  step with fr_from_int_spec a (by rw [ha, ← Rq]; exact hx) as ⟨f, hf⟩
  step with fr_from_int_spec b (by rw [hb, ← Rq]; exact hy) as ⟨f1, hf1⟩
  rw [ha] at hf; rw [hb] at hf1
  exact ⟨hf, hf1⟩

theorem blinding_base_spec : curve.blinding_base ⦃ c => CAff c JamCrypto.Ring.Curve.blindingBase081 ⦄ := by
  unfold curve.blinding_base; rw [Curve.blindingBase081_eq]
  apply const_aff <;> first | (simp [limbsVal, Std.Array.make]) | (rw [R_val]; norm_num)

theorem padding_spec : curve.padding ⦃ c => CAff c JamCrypto.Ring.Curve.padding081 ⦄ := by
  unfold curve.padding; rw [Curve.padding081_eq]
  apply const_aff <;> first | (simp [limbsVal, Std.Array.make]) | (rw [R_val]; norm_num)

theorem accumulator_base_spec : curve.accumulator_base ⦃ c => CAff c JamCrypto.Ring.Curve.accumulatorBase081 ⦄ := by
  unfold curve.accumulator_base; rw [Curve.accumulatorBase081_eq]
  apply const_aff <;> first | (simp [limbsVal, Std.Array.make]) | (rw [R_val]; norm_num)

end Refines.JamRing
