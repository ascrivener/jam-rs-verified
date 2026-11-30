import Refines.JamCryptoField
import Generated.JamRing.Funs
import Spec.Ring

/-! # $\mathbb{F}_r$ for the ring (`crates/jam-ring/src/field.rs`)

jam-lean's ring code uses `JamCrypto.Fr`'s operations (`Fr.add`, `Fr.sub`, …, modulus `Fr.R`); the
Rust uses `jam_crypto_field::fr`, whose specs (`FrRepr`, modulus $q$) are stated with jam-lean's
Bandersnatch arithmetic. `radd`, `rsub`, … restate them with `JamCrypto.Fr`'s operations
(`Fr.R = q`). Then `sqrt_spec` (jam-lean's `Fr.sqrt?`, Tonelli–Shanks step for step) and
`batch_inv_spec` (`Fr.batchInv`). -/

open Aeneas Aeneas.Std Result

namespace Refines.JamRing

open jam_ring jam_crypto_field Refines.JamCryptoField Spec.Ring Bridge

theorem Rq : JamCrypto.Fr.R = JamCrypto.Bandersnatch.q := fr_R_eq

theorem fr_lt {a : fr.Fr} {x : Nat} (ha : FrRepr a x) : x < JamCrypto.Fr.R := Rq ▸ ha.2

theorem radd {a b : fr.Fr} {x y : Nat} (ha : FrRepr a x) (hb : FrRepr b y) :
    fr.add a b ⦃ c => FrRepr c (JamCrypto.Fr.add x y) ⦄ := by
  rw [fr_add_eq x y (fr_lt ha) (fr_lt hb), Rq]; exact fr_add_spec ha hb

theorem rsub {a b : fr.Fr} {x y : Nat} (ha : FrRepr a x) (hb : FrRepr b y) :
    fr.sub a b ⦃ c => FrRepr c (JamCrypto.Fr.sub x y) ⦄ := by
  rw [fr_sub_eq x y (fr_lt ha) (fr_lt hb), Rq]; exact fr_sub_spec ha hb

theorem rneg {a : fr.Fr} {x : Nat} (ha : FrRepr a x) :
    fr.neg a ⦃ c => FrRepr c (JamCrypto.Fr.neg x) ⦄ := by
  rw [fr_neg_eq x (fr_lt ha), Rq]; exact fr_neg_spec ha

theorem rmul {a b : fr.Fr} {x y : Nat} (ha : FrRepr a x) (hb : FrRepr b y) :
    fr.mul a b ⦃ c => FrRepr c (JamCrypto.Fr.mul x y) ⦄ := by
  rw [fr_mul_eq, Rq]; exact fr_mul_spec ha hb

theorem rsq {a : fr.Fr} {x : Nat} (ha : FrRepr a x) :
    fr.sq a ⦃ c => FrRepr c (JamCrypto.Fr.sq x) ⦄ := by
  rw [fr_sq_eq, Rq]; exact fr_sq_spec ha

theorem rinv {a : fr.Fr} {x : Nat} (ha : FrRepr a x) :
    fr.inv_euclid a ⦃ c => FrRepr c (JamCrypto.Fr.inv x) ⦄ := fr_inv_euclid_spec ha

theorem rpow {a : fr.Fr} {x : Nat} (ha : FrRepr a x) (e : Std.Array U64 4#usize) :
    fr.pow a e ⦃ c => FrRepr c (JamCrypto.Fr.pow x (limbsVal e.val)) ⦄ := by
  rw [fr_pow_eq, Rq]; unfold fr.pow
  step with pow_spec fr_ok q_gt_one ha e as ⟨r, hr⟩
  exact hr

theorem rone : FrRepr fr.ONE 1 := fr_one_repr
theorem rzero : FrRepr fr.ZERO 0 := fr_zero_repr

/-! ## The square root -/

theorem ord_loop_spec (one : fr.Fr) (hone : FrRepr one 1) (m i : Usize) (tt : fr.Fr) (T : Nat)
    (k : Usize) (hk : k.val ≤ m.val) (hi : i.val ≤ k.val) (ht : FrRepr tt T) :
    field.sqrt_loop0_loop0 one m i tt k ⦃ r => r.val = (ordStep^[m.val - k.val] (i.val, T)).1 ⦄ := by
  unfold field.sqrt_loop0_loop0
  split
  · have hit : m.val - k.val = (m.val - (k.val + 1)) + 1 := by scalar_tac
    step with fr_eq_spec ht hone as ⟨b, hb⟩
    by_cases h1 : T = 1
    · have : b = true := by rw [hb]; simp [h1]
      simp only [this, ↓reduceIte, Std.bind_ok]
      step as ⟨k1, hk1⟩
      rw [hit, Function.iterate_succ_apply]
      have hs : ordStep (i.val, T) = (i.val, T) := by unfold ordStep; simp [h1]
      rw [hs]
      have := ord_loop_spec one hone m i tt T k1 (by scalar_tac) (by scalar_tac) ht
      rw [hk1] at this; exact this
    · have : b = false := by rw [hb]; simp [h1]
      simp only [this, Bool.false_eq_true, ↓reduceIte]
      step with rsq ht as ⟨tt2, htt2⟩
      step as ⟨i2, hi2⟩
      step as ⟨k1, hk1⟩
      rw [hit, Function.iterate_succ_apply]
      have hs : ordStep (i.val, T) = (i.val + 1, JamCrypto.Fr.sq T) := by unfold ordStep; simp [h1]
      rw [hs]
      have := ord_loop_spec one hone m i2 tt2 (JamCrypto.Fr.sq T) k1 (by scalar_tac) (by scalar_tac) htt2
      rw [hk1, hi2] at this; exact this
  · simp only [WP.spec_ok]
    have : m.val - k.val = 0 := by scalar_tac
    rw [this]; rfl
termination_by m.val - k.val
decreasing_by all_goals scalar_decr_tac

theorem sq_loop_spec (m i : Usize) (b : fr.Fr) (B : Nat) (j : Usize) (hi : i.val < m.val)
    (hj : j.val ≤ m.val - i.val - 1) (hb : FrRepr b B) :
    field.sqrt_loop0_loop1 m i b j ⦃ r => FrRepr r (JamCrypto.Fr.sq^[m.val - i.val - 1 - j.val] B) ⦄ := by
  unfold field.sqrt_loop0_loop1
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  split
  · have hit : m.val - i.val - 1 - j.val = (m.val - i.val - 1 - (j.val + 1)) + 1 := by scalar_tac
    step with rsq hb as ⟨b1, hb1⟩
    step as ⟨j1, hj1⟩
    rw [hit, Function.iterate_succ_apply]
    have := sq_loop_spec m i b1 (JamCrypto.Fr.sq B) j1 hi (by scalar_tac) hb1
    rw [hj1] at this; exact this
  · simp only [WP.spec_ok]
    have : m.val - i.val - 1 - j.val = 0 := by scalar_tac
    rw [this]; exact hb
termination_by m.val - i.val - 1 - j.val
decreasing_by scalar_decr_tac

theorem S_val : field.S.val = 32 := by unfold field.S; rfl

theorem outer_loop_spec (one : fr.Fr) (hone : FrRepr one 1) (x t c : fr.Fr) (m it : Usize)
    (X T M C : Nat) (hx : FrRepr x X) (ht : FrRepr t T) (hm : m.val = M)
    (hm32 : m.val ≤ 32) (hc : FrRepr c C) (hit : it.val ≤ 33) :
    field.sqrt_loop0 one x t m c it ⦃ r => FrRepr r (sqrtStep^[33 - it.val] (X, T, M, C)).1 ⦄ := by
  unfold field.sqrt_loop0
  have hS := S_val
  step as ⟨i, hi⟩
  split
  · have hk : 33 - it.val = (33 - (it.val + 1)) + 1 := by scalar_tac
    rw [hk, Function.iterate_succ_apply]
    step with fr_eq_spec ht hone as ⟨b, hb⟩
    by_cases h1 : T = 1
    · have : b = true := by rw [hb]; simp [h1]
      simp only [this, ↓reduceIte]
      step as ⟨it1, hit1⟩
      have hs : sqrtStep (X, T, M, C) = (X, T, M, C) := by unfold sqrtStep; simp [h1]
      rw [hs]
      have := outer_loop_spec one hone x t c m it1 X T M C hx ht hm hm32 hc (by scalar_tac)
      rw [hit1] at this; exact this
    · have : b = false := by rw [hb]; simp [h1]
      simp only [this, Bool.false_eq_true, ↓reduceIte]
      step with ord_loop_spec one hone m 0#usize t T 0#usize (by simp) (by simp) ht as ⟨i1, hi1⟩
      simp only [Nat.sub_zero] at hi1
      rw [hm] at hi1
      by_cases h2 : (ordStep^[M] (0, T)).1 < M
      · have hlt' : i1.val < m.val := by rw [hi1, hm]; exact h2
        have hlt : i1 < m := hlt'
        simp only [hlt, ↓reduceIte]
        step with sq_loop_spec m i1 c C 0#usize (by scalar_tac) (by simp) hc as ⟨b1, hb1⟩
        step with rsq hb1 as ⟨c1, hc1⟩
        step with rmul ht hc1 as ⟨t1, ht1⟩
        step with rmul hx hb1 as ⟨x1, hx1⟩
        step as ⟨it1, hit1⟩
        have hs : sqrtStep (X, T, M, C) =
            (JamCrypto.Fr.mul X (JamCrypto.Fr.sq^[M - (ordStep^[M] (0, T)).1 - 1] C),
             JamCrypto.Fr.mul T (JamCrypto.Fr.sq (JamCrypto.Fr.sq^[M - (ordStep^[M] (0, T)).1 - 1] C)),
             (ordStep^[M] (0, T)).1,
             JamCrypto.Fr.sq (JamCrypto.Fr.sq^[M - (ordStep^[M] (0, T)).1 - 1] C)) := by
          unfold sqrtStep; simp [h1, h2]
        rw [hs]
        simp only [Nat.sub_zero, hm, hi1] at hb1 hc1 ht1 hx1
        generalize (ordStep^[M] (0, T)).1 = I at *
        generalize JamCrypto.Fr.sq^[M - I - 1] C = B at *
        have := outer_loop_spec one hone x1 t1 c1 i1 it1
          (JamCrypto.Fr.mul X B) (JamCrypto.Fr.mul T (JamCrypto.Fr.sq B)) I (JamCrypto.Fr.sq B) hx1 ht1 hi1
          (Nat.le_of_lt (Nat.lt_of_lt_of_le hlt' hm32)) hc1 (by scalar_tac)
        rw [hit1] at this; exact this
      · have hlt : ¬ i1 < m := by
          intro h; have : i1.val < m.val := h; rw [hi1, hm] at this; exact h2 this
        simp only [hlt, ↓reduceIte]
        step as ⟨it1, hit1⟩
        have hs : sqrtStep (X, T, M, C) = (X, T, M, C) := by unfold sqrtStep; simp [h1, h2]
        rw [hs]
        have := outer_loop_spec one hone x t c m it1 X T M C hx ht hm hm32 hc (by scalar_tac)
        rw [hit1] at this; exact this
  · simp only [WP.spec_ok]
    have : 33 - it.val = 0 := by scalar_tac
    rw [this]; exact hx
termination_by 33 - it.val
decreasing_by all_goals scalar_decr_tac

theorem T_val : limbsVal field.T.val = JamCrypto.Fr.T := by
  rw [T_eq, R_val]; unfold field.T; simp [limbsVal, Std.Array.make]

theorem T_m1_half_val : limbsVal field.T_M1_HALF.val = (JamCrypto.Fr.T - 1) / 2 := by
  rw [T_eq, R_val]; unfold field.T_M1_HALF; simp [limbsVal, Std.Array.make]

theorem generator_spec : field.generator ⦃ c => FrRepr c JamCrypto.Fr.generator ⦄ := by
  unfold field.generator; rw [generator_eq]
  step with fr_from_u64_spec 7#u64 as ⟨c, hc⟩
  exact hc

theorem root_of_unity_spec : field.root_of_unity ⦃ c => FrRepr c JamCrypto.Fr.rootOfUnity ⦄ := by
  unfold field.root_of_unity
  step with generator_spec as ⟨g, hg⟩
  step with rpow hg field.T as ⟨c, hc⟩
  rw [rootOfUnity_eq, ← T_val, ← generator_eq]; exact hc

/-- **Square root** in $\mathbb{F}_r$: jam-lean's `Fr.sqrt?`, step for step. -/
theorem sqrt_spec {a : fr.Fr} {x : Nat} (ha : FrRepr a x) :
    field.sqrt a ⦃ o => OptFr o (JamCrypto.Fr.sqrt? x) ⦄ := by
  unfold field.sqrt
  rw [sqrt_eq, Nat.mod_eq_of_lt (fr_lt ha)]
  step with fr_is_zero_spec ha as ⟨z, hz⟩
  by_cases h0 : x = 0
  · have : z = true := by rw [hz]; simp [h0]
    simp only [this, ↓reduceIte, h0, beq_self_eq_true]
    step with fr_zero_spec as ⟨f, hf⟩
    exact hf
  · have : z = false := by rw [hz]; simp [h0]
    have h0' : (x == 0) = false := by simp [h0]
    simp only [this, Bool.false_eq_true, ↓reduceIte, h0']
    step with fr_one_spec as ⟨one, hone⟩
    step with rpow ha field.T_M1_HALF as ⟨w, hw⟩
    rw [T_m1_half_val] at hw
    step with rmul ha hw as ⟨x0, hx0⟩
    step with rmul hx0 hw as ⟨t0, ht0⟩
    step with root_of_unity_spec as ⟨c, hc⟩
    step with outer_loop_spec one hone x0 t0 c field.S 0#usize _ _ 32 _ hx0 ht0 S_val (by rw [S_val]) hc
      (by simp) as ⟨x1, hx1⟩
    step with rsq hx1 as ⟨f, hf⟩
    step with fr_eq_spec hf ha as ⟨b, hb⟩
    rw [S_eq]
    simp only [Nat.sub_zero] at hx1
    generalize (sqrtStep^[33] _).1 = X1 at hx1 hf hb ⊢
    by_cases he : JamCrypto.Fr.sq X1 = x
    · have : b = true := by rw [hb]; simp [he]
      simp only [this, ↓reduceIte, he, beq_self_eq_true, WP.spec_ok, OptFr]; exact hx1
    · have : b = false := by rw [hb]; simp [he]
      have he' : (JamCrypto.Fr.sq X1 == x) = false := by simp [he]
      simp only [this, Bool.false_eq_true, ↓reduceIte, he', WP.spec_ok, OptFr]

/-! ## Vectors of elements -/

/-- A Rust vector of $\mathbb{F}_r$ elements represents a jam-lean array, entry by entry. -/
def FrVec (l : List fr.Fr) (v : Array Nat) : Prop :=
  l.length = v.size ∧ ∀ i (h : i < l.length), FrRepr l[i] v[i]!

theorem frVec_nil : FrVec [] #[] := ⟨rfl, fun i h => absurd h (by simp)⟩

theorem frVec_push {l : List fr.Fr} {v : Array Nat} (h : FrVec l v) {a : fr.Fr} {x : Nat} (ha : FrRepr a x) :
    FrVec (l ++ [a]) (v.push x) := by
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

theorem frVec_set {l : List fr.Fr} {v : Array Nat} (h : FrVec l v) (i : Nat) (hi : i < l.length)
    {a : fr.Fr} {x : Nat} (ha : FrRepr a x) : FrVec (l.set i a) (v.set! i x) := by
  refine ⟨by simp [h.1], fun j hj => ?_⟩
  simp only [List.length_set] at hj
  by_cases hji : j = i
  · subst hji
    simp only [List.getElem_set_self]
    have : j < v.size := by rw [← h.1]; exact hi
    simp [Array.set!, Array.setIfInBounds, this]
    exact ha
  · rw [List.getElem_set_ne (Ne.symm hji)]
    have := h.2 j hj
    have hv : (v.set! i x)[j]! = v[j]! := by
      simp [Array.set!, Array.setIfInBounds]
      split <;> simp [Array.getElem!_eq_getD, Array.getD, Array.getElem_set, Ne.symm hji]
    rw [hv]; exact this

theorem frVec_get {l : List fr.Fr} {v : Array Nat} (h : FrVec l v) (i : Nat) (hi : i < l.length) :
    FrRepr l[i] v[i]! := h.2 i hi

/-! ## Batch inversion -/

theorem bStep1_size (l : List Nat) (s : Array Nat × Nat) : (l.foldl bStep1 s).1.size = s.1.size + l.length := by
  induction l generalizing s with
  | nil => simp
  | cons y l ih => rw [List.foldl_cons, ih]; unfold bStep1; split <;> simp <;> omega

theorem bi_loop0_spec (xs : Slice fr.Fr) (X : Array Nat) (hX : FrVec xs.val X) (n : Usize) (hn : n.val = xs.length)
    (pre : alloc.vec.Vec fr.Fr) (acc : fr.Fr) (i : Usize) (hi : i.val ≤ n.val)
    (hpre : FrVec pre.val ((X.toList.take i.val).foldl bStep1 (#[], 1)).1)
    (hacc : FrRepr acc ((X.toList.take i.val).foldl bStep1 (#[], 1)).2) :
    field.batch_inv_loop0 xs n pre acc i ⦃ r =>
      FrVec r.1.val (X.toList.foldl bStep1 (#[], 1)).1 ∧ FrRepr r.2 (X.toList.foldl bStep1 (#[], 1)).2 ⦄ := by
  unfold field.batch_inv_loop0
  have hXl : X.size = xs.length := hX.1.symm
  split
  · have hil : i.val < xs.length := by scalar_tac
    have hpl : pre.val.length < Usize.max := by
      have := hpre.1
      rw [bStep1_size] at this; simp at this; scalar_tac
    step with alloc.vec.Vec.push_spec pre acc hpl as ⟨pre1, hpre1⟩
    step as ⟨f, hf⟩
    have hxi : FrRepr f X[i.val]! := by rw [hf]; exact frVec_get hX i.val hil
    step with fr_is_zero_spec hxi as ⟨b, hb⟩
    have htake : X.toList.take (i.val + 1) = X.toList.take i.val ++ [X[i.val]!] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega)]
      simp [getElem!_def, Array.getElem?_eq_getElem (show i.val < X.size by omega)]
    have hst : (X.toList.take (i.val + 1)).foldl bStep1 (#[], 1) =
        bStep1 ((X.toList.take i.val).foldl bStep1 (#[], 1)) X[i.val]! := by
      rw [htake, List.foldl_append]; rfl
    generalize (X.toList.take i.val).foldl bStep1 (#[], 1) = S at hpre hacc hst
    have hacc1 : (if b then ok acc else fr.mul acc f) ⦃ a => FrRepr a (bStep1 S X[i.val]!).2 ⦄ := by
      unfold bStep1
      by_cases h0 : X[i.val]! = 0
      · have : b = true := by rw [hb]; simp [h0]
        simp only [this, ↓reduceIte, h0, bne_self_eq_false, Bool.false_eq_true, WP.spec_ok]; exact hacc
      · have : b = false := by rw [hb]; simp [h0]
        have h0' : (X[i.val]! != 0) = true := by simp [h0]
        simp only [this, Bool.false_eq_true, ↓reduceIte, h0']
        exact rmul hacc hxi
    step with hacc1 as ⟨acc1, hacc1'⟩
    step as ⟨i1, hi1⟩
    apply bi_loop0_spec xs X hX n hn pre1 acc1 i1 (by scalar_tac)
    · rw [hi1, hst, hpre1]
      have : (bStep1 S X[i.val]!).1 = S.1.push S.2 := by unfold bStep1; split <;> rfl
      rw [this]; exact frVec_push hpre hacc
    · rw [hi1, hst]; exact hacc1'
  · simp only [WP.spec_ok]
    have : i.val = X.toList.length := by simp; scalar_tac
    rw [this, List.take_length] at hpre hacc
    exact ⟨hpre, hacc⟩
termination_by n.val - i.val
decreasing_by scalar_decr_tac

theorem bi_loop1_spec (n : Usize) (out : alloc.vec.Vec fr.Fr) (j : Usize) (hj : j.val ≤ n.val)
    (hout : FrVec out.val (Array.replicate j.val 0)) :
    field.batch_inv_loop1 n out j ⦃ r => FrVec r.val (Array.replicate n.val 0) ⦄ := by
  unfold field.batch_inv_loop1
  split
  · step with fr_zero_spec as ⟨f, hf⟩
    have hol : out.val.length < Usize.max := by have := hout.1; simp at this; scalar_tac
    step with alloc.vec.Vec.push_spec out f hol as ⟨out1, hout1⟩
    step as ⟨j1, hj1⟩
    apply bi_loop1_spec n out1 j1 (by scalar_tac)
    rw [hout1, hj1, show Array.replicate (j.val + 1) 0 = (Array.replicate j.val 0).push 0 by
      apply Array.ext' ; simp [List.replicate_succ']]
    exact frVec_push hout hf
  · simp only [WP.spec_ok]
    have : j.val = n.val := by scalar_tac
    rw [← this]; exact hout
termination_by n.val - j.val
decreasing_by scalar_decr_tac

theorem bStep2_size (X P : Array Nat) (l : List Nat) (s : Nat × Array Nat) :
    (l.foldl (bStep2 X P) s).2.size = s.2.size := by
  induction l generalizing s with
  | nil => rfl
  | cons y l ih => rw [List.foldl_cons, ih]; unfold bStep2; split <;> simp

theorem bi_loop2_spec (xs : Slice fr.Fr) (X : Array Nat) (hX : FrVec xs.val X) (n : Usize) (hn : n.val = xs.length)
    (pre : alloc.vec.Vec fr.Fr) (P : Array Nat) (hP : FrVec pre.val P) (hPs : P.size = n.val)
    (inv0 : Nat) (inv : fr.Fr) (out : alloc.vec.Vec fr.Fr) (k : Usize) (hk : k.val ≤ n.val)
    (hinv : FrRepr inv ((List.range' 0 k.val).foldl (bStep2 X P) (inv0, Array.replicate n.val 0)).1)
    (hout : FrVec out.val ((List.range' 0 k.val).foldl (bStep2 X P) (inv0, Array.replicate n.val 0)).2) :
    field.batch_inv_loop2 xs n pre inv out k ⦃ r =>
      FrVec r.val ((List.range' 0 n.val).foldl (bStep2 X P) (inv0, Array.replicate n.val 0)).2 ⦄ := by
  unfold field.batch_inv_loop2
  have hXl : X.size = xs.length := hX.1.symm
  split
  · have hkn : k.val < n.val := by scalar_tac
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    have hil : i1.val < xs.length := by scalar_tac
    step as ⟨f, hf⟩
    have hxi : FrRepr f X[i1.val]! := by rw [hf]; exact frVec_get hX i1.val hil
    step with fr_is_zero_spec hxi as ⟨b, hb⟩
    have hr : List.range' 0 (k.val + 1) = List.range' 0 k.val ++ [k.val] := by
      rw [List.range'_1_concat]; simp
    have hst : (List.range' 0 (k.val + 1)).foldl (bStep2 X P) (inv0, Array.replicate n.val 0) =
        bStep2 X P ((List.range' 0 k.val).foldl (bStep2 X P) (inv0, Array.replicate n.val 0)) k.val := by
      rw [hr, List.foldl_append]; rfl
    have hidx : X.size - 1 - k.val = i1.val := by rw [hXl, hi1, hi, hn]
    have hol : out.val.length = n.val := by rw [hout.1, bStep2_size]; simp
    generalize (List.range' 0 k.val).foldl (bStep2 X P) (inv0, Array.replicate n.val 0) = S at hinv hout hst
    by_cases h0 : X[i1.val]! = 0
    · have : b = true := by rw [hb]; simp [h0]
      simp only [this, ↓reduceIte, Std.bind_ok]
      step as ⟨k1, hk1⟩
      have hs : bStep2 X P S k.val = (S.1, S.2) := by unfold bStep2; rw [hidx]; simp [h0]
      apply bi_loop2_spec xs X hX n hn pre P hP hPs inv0 inv out k1 (by scalar_tac)
      · rw [hk1, hst, hs]; exact hinv
      · rw [hk1, hst, hs]; exact hout
    · have : b = false := by rw [hb]; simp [h0]
      simp only [this, Bool.false_eq_true, ↓reduceIte]
      have hpl : i1.val < pre.val.length := by rw [hP.1, hPs]; scalar_tac
      step as ⟨f1, hf1⟩
      have hp1 : FrRepr f1 P[i1.val]! := by rw [hf1]; exact frVec_get hP i1.val hpl
      step with rmul hinv hp1 as ⟨f2, hf2⟩
      step as ⟨x, h1, h2⟩
      obtain ⟨x1, back⟩ := x
      simp only at h2
      step with rmul hinv hxi as ⟨inv2, hinv2⟩
      step as ⟨k1, hk1⟩
      have hs : bStep2 X P S k.val = (JamCrypto.Fr.mul S.1 X[i1.val]!, S.2.set! i1.val (JamCrypto.Fr.mul S.1 P[i1.val]!)) := by
        unfold bStep2; rw [hidx]; simp [h0]
      apply bi_loop2_spec xs X hX n hn pre P hP hPs inv0 inv2 (back f2) k1 (by scalar_tac)
      · rw [hk1, hst, hs]; exact hinv2
      · rw [hk1, hst, hs, h2]
        simp only [alloc.vec.Vec.set_val_eq]
        exact frVec_set hout i1.val (by rw [hol]; scalar_tac) hf2
  · simp only [WP.spec_ok]
    have : k.val = n.val := by scalar_tac
    rw [this] at hout; exact hout
termination_by n.val - k.val
decreasing_by all_goals scalar_decr_tac

/-- **Batch inversion**: jam-lean's `Fr.batchInv`. -/
theorem batch_inv_spec (xs : Slice fr.Fr) (X : Array Nat) (hX : FrVec xs.val X) :
    field.batch_inv xs ⦃ r => FrVec r.val (JamCrypto.Fr.batchInv X) ⦄ := by
  unfold field.batch_inv
  rw [batchInv_eq]
  step with fr_one_spec as ⟨one, hone⟩
  step with bi_loop0_spec xs X hX (Slice.len xs) (by simp) (alloc.vec.Vec.new fr.Fr) one 0#usize (by simp)
    (by simpa using frVec_nil) (by simpa using hone) as ⟨pre, acc, hr1, hr2⟩
  step with rinv hr2 as ⟨inv, hinv⟩
  step with bi_loop1_spec (Slice.len xs) (alloc.vec.Vec.new fr.Fr) 0#usize (by simp) (by simpa using frVec_nil)
    as ⟨out, hout⟩
  have hPs : (X.toList.foldl bStep1 (#[], 1)).1.size = (Slice.len xs).val := by
    rw [bStep1_size]; simp [hX.1]
  have hn : (Slice.len xs).val = X.size := by simp [hX.1]
  have := bi_loop2_spec xs X hX (Slice.len xs) (by simp) pre _ hr1 hPs
    (JamCrypto.Fr.inv (X.toList.foldl bStep1 (#[], 1)).2) inv out 0#usize (by simp) (by simpa using hinv)
    (by simpa using hout)
  rw [hn] at this
  exact this

end Refines.JamRing
