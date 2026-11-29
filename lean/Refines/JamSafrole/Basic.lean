import Generated.JamSafrole.Funs
import Bridge.JamSafrole
import Spec.Safrole

/-! # Safrole (`crates/jam-safrole`): byte-level helpers

Keys, hashes and their comparison, each read through the bridges. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamSafrole

open jam_safrole Bridge

theorem u8_ofNat_lt (x y : U8) : (UInt8.ofNat x.val < UInt8.ofNat y.val) ↔ x.val < y.val := by
  rw [UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat_of_lt' (show x.val < 256 by scalar_tac),
    UInt8.toNat_ofNat_of_lt' (show y.val < 256 by scalar_tac)]

theorem u8_ofNat_eq (x y : U8) : (UInt8.ofNat x.val = UInt8.ofNat y.val) ↔ x = y := by
  constructor
  · intro h
    have := congrArg UInt8.toNat h
    rw [UInt8.toNat_ofNat_of_lt' (show x.val < 256 by scalar_tac),
      UInt8.toNat_ofNat_of_lt' (show y.val < 256 by scalar_tac)] at this
    exact UScalar.eq_of_val_eq this
  · rintro rfl; rfl

theorem alist_val {n : Usize} (a : Std.Array U8 n) : alist a = a.val.map (fun b => UInt8.ofNat b.val) := by
  simp [alist]

theorem ablob_eq {n : Usize} (a : Std.Array U8 n) : ablob a = ⟨(alist a).toArray⟩ := by
  simp [alist, ablob]

theorem alist_length {n : Usize} (a : Std.Array U8 n) : (alist a).length = n.val := by
  simp [alist_val]

/-! ## Keys -/

theorem key_bs_loop_spec (k : Std.Array U8 336#usize) (h : Std.Array U8 32#usize) (i : Usize)
    (hi : i.val ≤ 32) (hpre : ∀ j < i.val, h.val[j]? = k.val[j]?) :
    key_bs_loop k h i ⦃ r => ∀ j < 32, r.val[j]? = k.val[j]? ⦄ := by
  unfold key_bs_loop
  split
  · rename_i hlt
    step as ⟨x, hx⟩
    step as ⟨a, ha⟩
    step as ⟨i2, hi2⟩
    apply key_bs_loop_spec k a i2 (by scalar_tac)
    intro j hj
    rw [ha, Std.Array.set_val_eq, List.getElem?_set]
    by_cases hji : i.val = j
    · subst hji; simp [hx, show i.val < 336 by scalar_tac, show i.val < 32 by scalar_tac]
    · simp only [hji, ↓reduceIte]; exact hpre j (by scalar_tac)
  · simp only [WP.spec_ok]
    intro j hj; exact hpre j (by scalar_tac)
termination_by 32 - i.val
decreasing_by scalar_decr_tac

theorem take_eq_of_getElem? {α : Type} (n : Nat) (r k : List α) (hr : r.length = n)
    (h : ∀ j < n, r[j]? = k[j]?) : r = k.take n := by
  apply List.ext_getElem?
  intro j
  by_cases hj : j < n
  · rw [h j hj, List.getElem?_take]; simp [hj]
  · rw [List.getElem?_eq_none (by omega), List.getElem?_take]; simp [hj]

@[step] theorem key_bs_spec (k : Std.Array U8 336#usize) :
    key_bs k ⦃ r => alist r = JAM.ValidatorKey.bs (alist k) ⦄ := by
  unfold key_bs
  step with key_bs_loop_spec k _ 0#usize (by simp) (by simp) as ⟨r, hr⟩
  rw [Spec.Safrole.bs_eq, alist_val, alist_val, ← List.map_take,
    take_eq_of_getElem? 32 r.val k.val (by simp) hr]

theorem key_ed_loop_spec (k : Std.Array U8 336#usize) (h : Std.Array U8 32#usize) (i : Usize)
    (hi : i.val ≤ 32) (hpre : ∀ j < i.val, h.val[j]? = (k.val.drop 32)[j]?) :
    key_ed_loop k h i ⦃ r => ∀ j < 32, r.val[j]? = (k.val.drop 32)[j]? ⦄ := by
  unfold key_ed_loop
  split
  · rename_i hlt
    step as ⟨i1, hi1⟩
    step as ⟨x, hx⟩
    step as ⟨a, ha⟩
    step as ⟨i3, hi3⟩
    apply key_ed_loop_spec k a i3 (by scalar_tac)
    intro j hj
    rw [ha, Std.Array.set_val_eq, List.getElem?_set]
    by_cases hji : i.val = j
    · subst hji
      simp [hx, hi1, show 32 + i.val < 336 by scalar_tac, show i.val < 32 by scalar_tac]
    · simp only [hji, ↓reduceIte]; exact hpre j (by scalar_tac)
  · simp only [WP.spec_ok]
    intro j hj; exact hpre j (by scalar_tac)
termination_by 32 - i.val
decreasing_by scalar_decr_tac

@[step] theorem key_ed_spec (k : Std.Array U8 336#usize) :
    key_ed k ⦃ r => alist r = JAM.ValidatorKey.ed (alist k) ⦄ := by
  unfold key_ed
  step with key_ed_loop_spec k _ 0#usize (by simp) (by simp) as ⟨r, hr⟩
  rw [Spec.Safrole.ed_eq, alist_val, alist_val, ← List.map_drop, ← List.map_take,
    take_eq_of_getElem? 32 r.val (k.val.drop 32) (by simp) hr]

theorem replicate_set_32 (z t : U8) :
    (List.replicate 336 z).set 32 t = List.replicate 32 z ++ t :: List.replicate 303 z := by
  rw [show 336 = 32 + (1 + 303) from rfl, ← List.replicate_append_replicate,
    List.set_append_right _ _ (by simp), List.length_replicate, Nat.sub_self,
    ← List.replicate_append_replicate, List.replicate_one, List.singleton_append, List.set_cons_zero]

@[step] theorem null_key_spec : null_key ⦃ r => alist r = JAM.ValidatorKey.null ⦄ := by
  unfold null_key
  step as ⟨r, hr⟩
  rw [alist_val, hr, Std.Array.set_val_eq, Spec.Safrole.null_eq]
  have : (Std.Array.repeat 336#usize (0#u8)).val = List.replicate 336 0#u8 := Std.Array.repeat_val _ _
  rw [this, show (32#usize).val = 32 from rfl, replicate_set_32, List.map_append, List.map_replicate,
    List.map_cons, List.map_replicate]
  simp only [List.append_assoc, List.cons_append]
  rfl

/-! ## Hashes -/

theorem array_eq_iff {n : Usize} (a b : Std.Array U8 n) : a = b ↔ a.val = b.val :=
  ⟨fun h => h ▸ rfl, fun h => Std.Array.ext _ _ h⟩

theorem alist_eq_iff {n : Usize} (a b : Std.Array U8 n) : alist a = alist b ↔ a = b :=
  ⟨fun h => alist_injective h, fun h => h ▸ rfl⟩

theorem hash_eq_loop_spec (a b : Std.Array U8 32#usize) (i : Usize) (hi : i.val ≤ 32)
    (hpre : ∀ j < i.val, a.val[j]? = b.val[j]?) :
    hash_eq_loop a b i ⦃ r => r = decide (a = b) ⦄ := by
  unfold hash_eq_loop
  split
  · rename_i hlt
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    split
    · rename_i hne
      simp only [WP.spec_ok]
      symm; rw [decide_eq_false_iff_not]
      rintro rfl
      exact (by simpa using hne : x ≠ y) (by rw [hx, hy])
    · rename_i heq
      have hxy : x = y := UScalar.eq_of_val_eq (by simpa using heq)
      step as ⟨i3, hi3⟩
      apply hash_eq_loop_spec a b i3 (by scalar_tac)
      intro j hj
      by_cases hji : j = i.val
      · subst hji
        rw [List.getElem?_eq_getElem (by scalar_tac), List.getElem?_eq_getElem (by scalar_tac), ← hx, ← hy, hxy]
      · exact hpre j (by scalar_tac)
  · simp only [WP.spec_ok]
    symm; rw [decide_eq_true_iff, array_eq_iff]
    apply List.ext_getElem? ; intro j
    by_cases hj : j < 32
    · exact hpre j (by scalar_tac)
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
termination_by 32 - i.val
decreasing_by scalar_decr_tac

@[step] theorem hash_eq_spec (a b : Std.Array U8 32#usize) :
    jam_safrole.hash_eq a b ⦃ r => r = (alist a == alist b) ⦄ := by
  unfold jam_safrole.hash_eq
  step with hash_eq_loop_spec a b 0#usize (by simp) (by simp) as ⟨r, hr⟩
  rw [hr]
  by_cases h : a = b
  · subst h; simp
  · have : alist a ≠ alist b := fun e => h (alist_injective e)
    simp [h, this]

theorem drop_cons_of_lt {n : Usize} (a : Std.Array U8 n) (i : Nat) (hi : i < a.val.length) :
    (alist a).drop i = UInt8.ofNat a.val[i].val :: (alist a).drop (i + 1) := by
  rw [List.drop_eq_getElem_cons (by rw [alist_length]; simpa using hi)]
  congr 1
  simp [alist_val]

theorem hash_lt_loop_spec (a b : Std.Array U8 32#usize) (i : Usize) (hi : i.val ≤ 32) :
    hash_lt_loop a b i ⦃ r => r = JAM.octetLt ((alist a).drop i.val) ((alist b).drop i.val) ⦄ := by
  unfold hash_lt_loop
  split
  · rename_i hlt
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    rw [drop_cons_of_lt a i.val (by simp; scalar_tac), drop_cons_of_lt b i.val (by simp; scalar_tac),
      Spec.Safrole.octetLt_cons_cons, ← hx, ← hy]
    split
    · rename_i hxy
      simp only [WP.spec_ok]
      have : UInt8.ofNat x.val < UInt8.ofNat y.val := (u8_ofNat_lt x y).mpr (by scalar_tac)
      simp [this]
    · rename_i hxy
      split
      · rename_i hyx
        simp only [WP.spec_ok]
        have h1 : ¬ UInt8.ofNat x.val < UInt8.ofNat y.val := fun h => hxy (by have := (u8_ofNat_lt x y).mp h; scalar_tac)
        have h2 : ¬ UInt8.ofNat x.val = UInt8.ofNat y.val := fun h => by
          have := (u8_ofNat_eq x y).mp h; subst this; scalar_tac
        simp [h1, h2]
      · rename_i hyx
        have hxy' : x = y := by apply UScalar.eq_of_val_eq; scalar_tac
        step as ⟨i3, hi3⟩
        step with hash_lt_loop_spec a b i3 (by scalar_tac) as ⟨r, hr⟩
        rw [hr, hi3, hxy']
        have h1 : ¬ UInt8.ofNat y.val < UInt8.ofNat y.val := fun h => by have := (u8_ofNat_lt y y).mp h; omega
        simp [h1]
  · simp only [WP.spec_ok]
    have : i.val = 32 := by scalar_tac
    rw [this, List.drop_eq_nil_of_le (by rw [alist_length]; simp),
      List.drop_eq_nil_of_le (by rw [alist_length]; simp)]
    rfl
termination_by 32 - i.val
decreasing_by scalar_decr_tac

@[step] theorem hash_lt_spec (a b : Std.Array U8 32#usize) :
    hash_lt a b ⦃ r => r = JAM.octetLt (alist a) (alist b) ⦄ := by
  unfold hash_lt
  step with hash_lt_loop_spec a b 0#usize (by simp) as ⟨r, hr⟩
  simpa using hr

theorem contains_hash_loop_spec (s : Slice (Std.Array U8 32#usize)) (h : Std.Array U8 32#usize)
    (i : Usize) (hi : i.val ≤ s.val.length) :
    contains_hash_loop s h i ⦃ r => r = ((s.val.drop i.val).map alist).contains (alist h) ⦄ := by
  unfold contains_hash_loop
  dsimp only
  split
  · rename_i hlt
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    rw [List.drop_eq_getElem_cons (by scalar_tac), List.map_cons, List.contains_cons, ← ha]
    split
    · rename_i hb1
      simp only [WP.spec_ok]
      rw [hb1] at hb
      have e : alist a = alist h := by simpa using hb.symm
      simp [e]
    · rename_i hb1
      step as ⟨i2, hi2⟩
      step with contains_hash_loop_spec s h i2 (by scalar_tac) as ⟨r, hr⟩
      have : (alist h == alist a) = false := by
        have hb0 : b = false := by simpa using hb1
        rw [hb0] at hb
        have e : alist a ≠ alist h := by intro e; rw [e] at hb; simp at hb
        cases hq : (alist h == alist a)
        · rfl
        · exact absurd (beq_iff_eq.mp hq).symm e
      rw [hr, hi2, this, Bool.false_or]
  · simp only [WP.spec_ok]
    rw [List.drop_eq_nil_of_le (by scalar_tac)]; rfl
termination_by s.val.length - i.val
decreasing_by scalar_decr_tac

@[step] theorem contains_hash_spec (s : Slice (Std.Array U8 32#usize)) (h : Std.Array U8 32#usize) :
    contains_hash s h ⦃ r => r = (s.val.map alist).contains (alist h) ⦄ := by
  unfold contains_hash
  step with contains_hash_loop_spec s h 0#usize (by simp) as ⟨r, hr⟩
  simpa using hr

/-! ## Key sequences -/

theorem offenders_filter_loop_spec (o : Slice (Std.Array U8 32#usize)) (k : Slice (Std.Array U8 336#usize))
    (out : alloc.vec.Vec (Std.Array U8 336#usize)) (i : Usize) (hi : i.val ≤ k.val.length)
    (hout : out.val.length = i.val) :
    offenders_filter_loop o k out i ⦃ r => r.val.map alist =
      out.val.map alist ++ JAM.offendersFilter (o.val.map alist) ((k.val.drop i.val).map alist) ⦄ := by
  unfold offenders_filter_loop
  dsimp only
  split
  · rename_i hlt
    step as ⟨a, ha⟩
    step as ⟨e, he⟩
    step as ⟨b, hb⟩
    have hd : (k.val.drop i.val).map alist = alist a :: (k.val.drop (i.val + 1)).map alist := by
      rw [List.drop_eq_getElem_cons (by scalar_tac), List.map_cons, ← ha]
    rw [hd, Spec.Safrole.offendersFilter_eq, List.map_cons, ← Spec.Safrole.offendersFilter_eq, ← he, ← hb]
    split
    · rename_i hb1
      step as ⟨n, hn⟩
      step as ⟨out1, hout1⟩
      step as ⟨i2, hi2⟩
      step with offenders_filter_loop_spec o k out1 i2 (by scalar_tac) (by simp [hout1]; scalar_tac) as ⟨r, hr⟩
      rw [hr, hout1, hi2]; simp [hn]
    · rename_i hb1
      step as ⟨out1, hout1⟩
      step as ⟨i2, hi2⟩
      step with offenders_filter_loop_spec o k out1 i2 (by scalar_tac) (by simp [hout1]; scalar_tac) as ⟨r, hr⟩
      rw [hr, hout1, hi2]; simp
  · simp only [WP.spec_ok]
    rw [List.drop_eq_nil_of_le (by scalar_tac)]; simp [Spec.Safrole.offendersFilter_eq]
termination_by k.val.length - i.val
decreasing_by all_goals scalar_decr_tac

@[step] theorem offenders_filter_spec (o : Slice (Std.Array U8 32#usize)) (k : Slice (Std.Array U8 336#usize)) :
    offenders_filter o k ⦃ r => r.val.map alist = JAM.offendersFilter (o.val.map alist) (k.val.map alist) ⦄ := by
  unfold offenders_filter
  step with offenders_filter_loop_spec o k (alloc.vec.Vec.new _) 0#usize (by simp) (by simp) as ⟨r, hr⟩
  simpa using hr

theorem bs_keys_loop_spec (k : Slice (Std.Array U8 336#usize)) (out : alloc.vec.Vec (Std.Array U8 32#usize))
    (i : Usize) (hi : i.val ≤ k.val.length) (hout : out.val.length = i.val) :
    bs_keys_loop k out i ⦃ r => r.val.map alist =
      out.val.map alist ++ ((k.val.drop i.val).map alist).map JAM.ValidatorKey.bs ∧
      r.val.length = k.val.length ⦄ := by
  unfold bs_keys_loop
  dsimp only
  split
  · rename_i hlt
    step as ⟨a, ha⟩
    step as ⟨e, he⟩
    step as ⟨out1, hout1⟩
    step as ⟨i2, hi2⟩
    step with bs_keys_loop_spec k out1 i2 (by scalar_tac) (by simp [hout1]; scalar_tac) as ⟨r, hr, hl⟩
    refine ⟨?_, hl⟩
    rw [hr, hout1, hi2, List.drop_eq_getElem_cons (i := i.val) (by scalar_tac)]
    simp [← ha, he]
  · simp only [WP.spec_ok]
    rw [List.drop_eq_nil_of_le (by scalar_tac)]; simp; scalar_tac
termination_by k.val.length - i.val
decreasing_by scalar_decr_tac

@[step] theorem bs_keys_spec (k : Slice (Std.Array U8 336#usize)) :
    bs_keys k ⦃ r => r.val.map alist = (k.val.map alist).map JAM.ValidatorKey.bs ⦄ := by
  unfold bs_keys
  step with bs_keys_loop_spec k (alloc.vec.Vec.new _) 0#usize (by simp) (by simp) as ⟨r, hr, _⟩
  simpa using hr

theorem epoch_keys_loop_spec (k : Slice (Std.Array U8 336#usize)) (out : alloc.vec.Vec jam_codec.ValidatorKeys)
    (i : Usize) (hi : i.val ≤ k.val.length) (hout : out.val.length = i.val) :
    epoch_keys_loop k out i ⦃ r => r.val.map validatorKeys =
      out.val.map validatorKeys ++ ((k.val.drop i.val).map alist).map
        (fun v => ((⟨(JAM.ValidatorKey.bs v).toArray⟩ : ByteArray), (⟨(JAM.ValidatorKey.ed v).toArray⟩ : ByteArray))) ⦄ := by
  unfold epoch_keys_loop
  dsimp only
  split
  · rename_i hlt
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨e, he⟩
    step as ⟨out1, hout1⟩
    step as ⟨i2, hi2⟩
    step with epoch_keys_loop_spec k out1 i2 (by scalar_tac) (by simp [hout1]; scalar_tac) as ⟨r, hr⟩
    rw [hr, hout1, hi2, List.drop_eq_getElem_cons (i := i.val) (by scalar_tac)]
    simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.cons_append,
      List.nil_append, ← ha, ← hb, ← he, validatorKeys, ablob_eq]
  · simp only [WP.spec_ok]
    rw [List.drop_eq_nil_of_le (by scalar_tac)]; simp
termination_by k.val.length - i.val
decreasing_by scalar_decr_tac

@[step] theorem epoch_keys_spec (k : Slice (Std.Array U8 336#usize)) :
    epoch_keys k ⦃ r => r.val.map validatorKeys = (k.val.map alist).map
        (fun v => ((⟨(JAM.ValidatorKey.bs v).toArray⟩ : ByteArray), (⟨(JAM.ValidatorKey.ed v).toArray⟩ : ByteArray))) ⦄ := by
  unfold epoch_keys
  step with epoch_keys_loop_spec k (alloc.vec.Vec.new _) 0#usize (by simp) (by simp) as ⟨r, hr⟩
  simpa using hr

end Refines.JamSafrole
