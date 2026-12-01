import Generated.JamAccumulate.Funs
import Refines.JamCodec
import Bridge.JamAccumulation
import Spec.JamAccumulate.Accumulation

/-! # The ready queue refines jam-lean's (GP v0.8.1 §12.1)

`crates/jam-accumulate/src/queue.rs` against jam-lean's `editQueue`, `pkgs`, `deps` and
`readyOrder`. Hash sets are strictly ascending vectors (`Bridge.hashSet`, the `ofList` exception of
the bridge rules, with the order invariant); set equalities are proved through membership
(`Std.ExtTreeSet.ext_contains`). -/

open Aeneas Aeneas.Std Result

namespace Refines.JamAccumulate.Queue

open jam_accumulate Bridge

/-- A hash, as Aeneas translates `[u8; 32]`. -/
abbrev H32 := Std.Array U8 32#usize

/-- Strictly ascending in jam-lean's order on octet sequences. -/
def Asc (l : List (Std.Array U8 32#usize)) : Prop :=
  (l.map hashList).Pairwise (fun a b => compare a b = .lt)

/-! ## Comparisons -/

theorem hash_lt_loop_spec (a b : Std.Array U8 32#usize) (i : Usize) (hi : i.val ≤ 32) :
    queue.hash_lt_loop a b i ⦃ r =>
      (r = true ↔ compare ((hashList a).drop i.val) ((hashList b).drop i.val) = .lt) ⦄ := by
  unfold queue.hash_lt_loop
  split
  · have hi32 : i.val < 32 := by scalar_tac
    have hdrop : ∀ h : Std.Array U8 32#usize, (hashList h).drop i.val =
        UInt8.ofNat (h.val[i.val]'(by scalar_tac)).val :: (hashList h).drop (i.val + 1) := by
      intro h
      rw [List.drop_eq_getElem_cons (by simp; omega), Refines.JamCodec.hashList_getElem]
    step*
    · have hne : i1 ≠ i2 := by simpa using ‹(i1 != i2) = true›
      have hne' : UInt8.ofNat i1.val ≠ UInt8.ofNat i2.val := by
        intro h; apply hne
        have := (Bridge.map_ofNat_inj [i1] [i2]).mp (by simpa using h)
        simpa using this
      rw [hdrop a, hdrop b, ← i1_post, ← i2_post, Spec.compare_cons_ne _ _ _ _ hne']
      have h1 : (UInt8.ofNat i1.val).toNat = i1.val := by simp
      have h2 : (UInt8.ofNat i2.val).toNat = i2.val := by simp
      rw [h1, h2]; simp [UScalar.lt_equiv]
    · have heq : i1 = i2 := by
        by_contra h; exact ‹¬(i1 != i2) = true› (by simp [bne_iff_ne, h])
      rw [‹r = true ↔ _›, hdrop a, hdrop b, ← i1_post, ← i2_post, heq, Spec.compare_cons_eq,
        i3_post]
  · have : i.val = 32 := by scalar_tac
    simp [this]
termination_by 32 - i.val
decreasing_by scalar_decr_tac

@[step]
theorem hash_lt_spec (a b : Std.Array U8 32#usize) :
    queue.hash_lt a b ⦃ r => (r = true ↔ compare (hashList a) (hashList b) = .lt) ⦄ := by
  have := hash_lt_loop_spec a b 0#usize (by simp)
  simpa using this

theorem hash_eq_loop_spec (a b : Std.Array U8 32#usize) (i : Usize) (hi : i.val ≤ 32) :
    queue.hash_eq_loop a b i ⦃ r =>
      (r = true ↔ ∀ j (hj : j < 32), i.val ≤ j → a.val[j]'(by scalar_tac) = b.val[j]'(by scalar_tac)) ⦄ := by
  unfold queue.hash_eq_loop
  split
  · step*
  · simp only [WP.spec_ok, true_iff]; intro j hj hij; scalar_tac
termination_by 32 - i.val
decreasing_by scalar_decr_tac

@[step]
theorem hash_eq_spec (a b : Std.Array U8 32#usize) : queue.hash_eq a b ⦃ r => (r = true ↔ a = b) ⦄ := by
  unfold queue.hash_eq
  apply WP.spec_mono (hash_eq_loop_spec a b 0#usize (by simp))
  intro r hr
  rw [hr]
  constructor
  · intro h
    apply Std.Array.ext
    apply List.ext_getElem (by simp)
    intro j h1 h2
    exact h j (by simpa using h1) (Nat.zero_le _)
  · rintro rfl j hj _; rfl

/-- `contains s k`: $k \in s$. -/
theorem contains_loop_spec (s : Slice H32) (k : H32) (i : Usize)
    (hi : i.val ≤ s.length) :
    queue.contains_loop s k i ⦃ r => (r = true ↔ k ∈ s.val.drop i.val) ⦄ := by
  unfold queue.contains_loop
  simp only []
  split
  · step*
    · have hlt : i.val < s.val.length := by scalar_tac
      have hm : s.val[i.val] ∈ s.val.drop i.val := by
        rw [List.drop_eq_getElem_cons hlt]; exact List.mem_cons_self
      simpa [← b_post.mp ‹_›, a_post] using hm
    · rw [‹r = true ↔ _›]
      have hlt : i.val < s.val.length := by scalar_tac
      rw [List.drop_eq_getElem_cons hlt, i2_post]
      have hne : ¬ s.val[i.val] = k := fun e => ‹¬ b = true› (b_post.mpr (a_post.trans e))
      simp only [List.mem_cons]
      constructor
      · intro hm; exact Or.inr (by simpa using hm)
      · rintro (e | hm)
        · exact absurd e.symm hne
        · simpa using hm
  · simp only [WP.spec_ok, false_iff]
    have : s.val.length ≤ i.val := by scalar_tac
    simp [List.drop_eq_nil_of_le this]
termination_by s.length - i.val
decreasing_by scalar_decr_tac

@[step]
theorem contains_spec (s : Slice H32) (k : H32) :
    queue.contains s k ⦃ r => (r = true ↔ k ∈ s.val) ⦄ := by
  unfold queue.contains
  simpa using contains_loop_spec s k 0#usize (by scalar_tac)

/-! ## Ordered insertion -/

/-- Trichotomy of jam-lean's order on octet sequences. -/
theorem compare_tri (a b : List UInt8) : compare a b = .lt ∨ a = b ∨ compare b a = .lt := by
  rcases hc : compare a b with _ | _ | _
  · exact Or.inl rfl
  · exact Or.inr (Or.inl (Std.LawfulEqCmp.eq_of_compare hc))
  · refine Or.inr (Or.inr ?_)
    rw [Std.OrientedCmp.eq_swap (cmp := compare), hc]; rfl

theorem insert_sorted_loop0_spec (s : Slice H32) (k : H32) (out : alloc.vec.Vec H32) (i : Usize)
    (hi : i.val ≤ s.length) (hout : out.val = s.val.take i.val)
    (hlt : ∀ j (hj : j < i.val), compare (hashList (s.val[j]'(by scalar_tac))) (hashList k) = .lt) :
    queue.insert_sorted_loop0 s k out i ⦃ r =>
      i.val ≤ r.2.val ∧ r.2.val ≤ s.length ∧ r.1.val = s.val.take r.2.val ∧
      (∀ j (hj : j < s.length), j < r.2.val → compare (hashList (s.val[j]'(by scalar_tac))) (hashList k) = .lt) ∧
      (∀ hj : r.2.val < s.length, compare (hashList (s.val[r.2.val]'(by scalar_tac))) (hashList k) ≠ .lt) ⦄ := by
  unfold queue.insert_sorted_loop0
  simp only []
  split
  · step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    split
    · have hol : out.val.length = i.val := by rw [hout]; simp; omega
      have hpush : out.length + 1 ≤ Usize.max := by simp only [alloc.vec.Vec.length]; scalar_tac
      step with alloc.vec.Vec.push_spec out a hpush as ⟨out1, hout1⟩
      step as ⟨i2, hi2⟩
      have hlen : i.val < s.val.length := by scalar_tac
      apply WP.spec_mono (insert_sorted_loop0_spec s k out1 i2 (by scalar_tac) ?_ ?_)
      · rintro ⟨o, j⟩ ⟨h1, h2, h3, h4, h5⟩; exact ⟨by scalar_tac, h2, h3, h4, h5⟩
      · rw [hout1, hout, hi2, List.take_succ_eq_append_getElem hlen, ha]
      · intro j hj
        by_cases hji : j < i.val
        · exact hlt j hji
        · have : j = i.val := by scalar_tac
          subst this; rw [← ha]; exact hb.mp ‹_›
    · simp only [WP.spec_ok]
      refine ⟨le_refl _, hi, hout, fun j hj hj' => hlt j hj', fun hj => ?_⟩
      rw [← ha]; exact fun h => ‹¬ b = true› (hb.mpr h)
  · simp only [WP.spec_ok]
    refine ⟨le_refl _, hi, hout, fun j hj hj' => hlt j hj', fun hj => absurd hj (by scalar_tac)⟩
termination_by s.length - i.val
decreasing_by scalar_decr_tac

theorem insert_sorted_loop1_spec (s : Slice H32) (out : alloc.vec.Vec H32) (i : Usize)
    (hi : i.val ≤ s.length) (hfit : out.length + (s.length - i.val) ≤ Usize.max) :
    queue.insert_sorted_loop1 s out i ⦃ r => r.val = out.val ++ s.val.drop i.val ⦄ := by
  unfold queue.insert_sorted_loop1
  simp only []
  split
  · step as ⟨a, ha⟩
    step with alloc.vec.Vec.push_spec out a (by scalar_tac) as ⟨out1, hout1⟩
    step as ⟨i2, hi2⟩
    apply WP.spec_mono (insert_sorted_loop1_spec s out1 i2 (by scalar_tac) (by scalar_tac))
    intro r hr
    have hlen : i.val < s.val.length := by scalar_tac
    rw [hr, hout1, hi2, List.drop_eq_getElem_cons hlen, ha]; simp
  · simp only [WP.spec_ok]
    have : s.val.length ≤ i.val := by scalar_tac
    simp [List.drop_eq_nil_of_le this]
termination_by s.length - i.val
decreasing_by scalar_decr_tac

/-- `insert_sorted s k`: the elements before the first not below `k`, then `k` unless it is that
    element, then the rest. -/
theorem insert_sorted_spec (s : Slice H32) (k : H32) (hfit : s.length + 1 ≤ Usize.max) :
    queue.insert_sorted s k ⦃ v => ∃ n ≤ s.length,
      (∀ j (hj : j < s.length), j < n → compare (hashList (s.val[j]'(by scalar_tac))) (hashList k) = .lt) ∧
      (∀ hj : n < s.length, compare (hashList (s.val[n]'(by scalar_tac))) (hashList k) ≠ .lt) ∧
      v.val = s.val.take n ++
        (if ∃ hj : n < s.length, s.val[n]'(by scalar_tac) = k then [] else [k]) ++ s.val.drop n ⦄ := by
  unfold queue.insert_sorted
  step with insert_sorted_loop0_spec s k (alloc.vec.Vec.new H32) 0#usize (by scalar_tac) (by simp)
    (fun j hj => absurd hj (by simp)) as ⟨out, i, h1, h2, h3, h4, h5⟩
  split
  · step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    split
    · step with insert_sorted_loop1_spec s out i h2 (by simp [alloc.vec.Vec.length, h3]; scalar_tac)
        as ⟨v, hv⟩
      refine ⟨i.val, h2, h4, h5, ?_⟩
      have hex : ∃ hj : i.val < s.length, s.val[i.val]'(by scalar_tac) = k :=
        ⟨by scalar_tac, by rw [← ha]; exact hb.mp ‹_›⟩
      rw [hv, h3, if_pos hex]; simp
    · step with alloc.vec.Vec.push_spec out k (by simp [alloc.vec.Vec.length, h3]; scalar_tac)
        as ⟨out1, hout1⟩
      step with insert_sorted_loop1_spec s out1 i h2 (by simp [alloc.vec.Vec.length, hout1, h3]; scalar_tac)
        as ⟨v, hv⟩
      refine ⟨i.val, h2, h4, h5, ?_⟩
      have hnex : ¬ ∃ hj : i.val < s.length, s.val[i.val]'(by scalar_tac) = k := by
        rintro ⟨_, e⟩; exact ‹¬ b = true› (hb.mpr (ha.trans e))
      rw [hv, hout1, h3, if_neg hnex]
  · step with alloc.vec.Vec.push_spec out k (by simp [alloc.vec.Vec.length, h3]; scalar_tac)
      as ⟨out1, hout1⟩
    step with insert_sorted_loop1_spec s out1 i h2 (by simp [alloc.vec.Vec.length, hout1, h3]; scalar_tac)
      as ⟨v, hv⟩
    refine ⟨i.val, h2, h4, h5, ?_⟩
    have hnex : ¬ ∃ hj : i.val < s.length, s.val[i.val]'(by scalar_tac) = k := by
      rintro ⟨hj, _⟩; exact ‹¬ _› (by scalar_tac)
    rw [hv, hout1, h3, if_neg hnex]

/-- The result of an ordered insertion into a strictly ascending list is strictly ascending, with
    exactly the old elements and `k`. -/
theorem insert_asc (l : List H32) (k : H32) (n : Nat) (hn : n ≤ l.length) (hl : Asc l)
    (hlt : ∀ j (hj : j < l.length), j < n → compare (hashList l[j]) (hashList k) = .lt)
    (hge : ∀ hj : n < l.length, compare (hashList l[n]) (hashList k) ≠ .lt) :
    Asc (l.take n ++ (if ∃ hj : n < l.length, l[n] = k then [] else [k]) ++ l.drop n) ∧
    ∀ y, y ∈ l.take n ++ (if ∃ hj : n < l.length, l[n] = k then [] else [k]) ++ l.drop n ↔
      y ∈ l ∨ y = k := by
  split
  · rename_i hex
    obtain ⟨hj, e⟩ := hex
    simp only [List.append_nil, List.take_append_drop]
    refine ⟨hl, fun y => ⟨Or.inl, ?_⟩⟩
    rintro (h | rfl)
    · exact h
    · rw [← e]; exact List.getElem_mem hj
  · rename_i hnex
    have hl' := hl
    unfold Asc at hl' ⊢
    rw [← List.take_append_drop n l, List.map_append, List.pairwise_append] at hl'
    obtain ⟨htake, hdrop, hcross⟩ := hl'
    -- k is below every element of the rest
    have hk : ∀ y ∈ l.drop n, compare (hashList k) (hashList y) = .lt := by
      intro y hy
      have hnl : n < l.length := by
        by_contra hc; simp [List.drop_eq_nil_of_le (by omega : l.length ≤ n)] at hy
      have hkn : compare (hashList k) (hashList l[n]) = .lt := by
        rcases compare_tri (hashList l[n]) (hashList k) with h | h | h
        · exact absurd h (hge hnl)
        · exact absurd ⟨hnl, hashList_injective h⟩ hnex
        · exact h
      rw [List.drop_eq_getElem_cons hnl, List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact hkn
      · rw [List.drop_eq_getElem_cons hnl, List.map_cons, List.pairwise_cons] at hdrop
        exact Spec.compare_lt_trans hkn (hdrop.1 _ (List.mem_map_of_mem hy))
    refine ⟨?_, fun y => ?_⟩
    · rw [List.append_assoc, List.singleton_append, List.map_append, List.map_cons,
        List.pairwise_append, List.pairwise_cons]
      refine ⟨htake, ⟨?_, hdrop⟩, ?_⟩
      · intro b hb
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
        exact hk y hy
      · intro a ha b hb
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
        rw [List.mem_cons] at hb
        rcases hb with rfl | hb
        · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
          simp only [List.getElem_take]
          exact hlt j (by simp at hj; omega) (by simp at hj; omega)
        · exact hcross _ (List.mem_map_of_mem hx) _ hb
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ((h | rfl) | h)
        · exact Or.inl (List.mem_of_mem_take h)
        · exact Or.inr rfl
        · exact Or.inl (List.mem_of_mem_drop h)
      · rintro (h | rfl)
        · rw [← List.take_append_drop n l, List.mem_append] at h
          rcases h with h | h
          · exact Or.inl (Or.inl h)
          · exact Or.inr h
        · exact Or.inl (Or.inr rfl)

/-! ## Sets -/

theorem spec_eq_ok {α : Type} {m : Result α} {p : α → Prop} (h : m ⦃ p ⦄) : ∃ v, m = ok v ∧ p v := by
  cases m using Result.cases with
  | ret r => exact ⟨r, rfl, (WP.spec_ok r).mp h⟩
  | vis i k => exact ((WP.spec_vis i k).mp h).elim
  | div => exact (WP.spec_div.mp h).elim

theorem extend_hashes_spec (v : alloc.vec.Vec H32) (s : Slice H32)
    (h : v.val.length + s.val.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice (core.clone.CloneArray 32#usize core.clone.CloneU8) v s ⦃ v' =>
      v'.val = v.val ++ s.val ⦄ := by
  unfold alloc.vec.Vec.extend_from_slice
  simp only [alloc.vec.Vec.length, Slice.length, h, _root_.dite_true]
  step*
  intro x _
  obtain ⟨a', ha', e⟩ := spec_eq_ok (core.array.CloneArray.clone_spec core.clone.CloneU8 x
    (fun _ _ => rfl))
  rw [ha', ← e]

/-- `set_of v` is `v`, for a strictly ascending `v`. -/
theorem set_of_spec (v : alloc.vec.Vec H32) (hv : Asc v.val) : queue.set_of v ⦃ r => r = v ⦄ := by
  unfold queue.set_of
  step with Refines.JamCodec.hashSet_from_sorted_spec v as ⟨o, ho1, ho2⟩
  cases o with
  | none => exact absurd hv (ho2 rfl)
  | some t => simp only [WP.spec_ok]; exact (ho1 t rfl).1

/-- A set's elements, in order (`as_slice`), are its vector. -/
theorem as_slice_val (a : jam_codec.HashSet) : jam_codec.HashSet.as_slice a = ok (alloc.vec.Vec.deref a) := rfl

theorem clone_set_spec (a : jam_codec.HashSet) (ha : Asc a.val) : queue.clone_set a ⦃ r => r = a ⦄ := by
  unfold queue.clone_set
  rw [as_slice_val]
  simp only [bind_ok]
  step with extend_hashes_spec (alloc.vec.Vec.new H32) (alloc.vec.Vec.deref a)
    (by simp [alloc.vec.Vec.deref]) as ⟨v, hv⟩
  have e : v = a := by
    apply alloc.vec.Vec.ext; rw [hv]; simp [alloc.vec.Vec.deref]
  subst e
  exact set_of_spec v ha

theorem set_diff_loop_spec (b : jam_codec.HashSet) (xs : Slice H32) (out : alloc.vec.Vec H32)
    (i : Usize) (hi : i.val ≤ xs.length) (hfit : out.length + (xs.length - i.val) ≤ Usize.max) :
    queue.set_diff_loop b xs out i ⦃ r =>
      r.val = out.val ++ (xs.val.drop i.val).filter (fun y => decide (y ∉ b.val)) ⦄ := by
  unfold queue.set_diff_loop
  simp only []
  split
  · rw [as_slice_val]; simp only [bind_ok]
    step as ⟨a, ha⟩
    step with contains_spec (alloc.vec.Vec.deref b) a as ⟨c, hc⟩
    have hlt : i.val < xs.val.length := by scalar_tac
    have hc' : c = true ↔ a ∈ b.val := by simpa [alloc.vec.Vec.deref] using hc
    split
    · step as ⟨i2, hi2⟩
      apply WP.spec_mono (set_diff_loop_spec b xs out i2 (by scalar_tac) (by scalar_tac))
      intro r hr
      rw [hr, hi2, List.drop_eq_getElem_cons hlt, ← ha, List.filter_cons]
      simp [hc'.mp ‹_›]
    · step with alloc.vec.Vec.push_spec out a (by scalar_tac) as ⟨out1, hout1⟩
      step as ⟨i2, hi2⟩
      apply WP.spec_mono (set_diff_loop_spec b xs out1 i2 (by scalar_tac) (by scalar_tac))
      intro r hr
      have hn : a ∉ b.val := fun h => ‹¬ c = true› (hc'.mpr h)
      rw [hr, hout1, hi2, List.drop_eq_getElem_cons hlt, ← ha, List.filter_cons]
      simp [hn]
  · simp only [WP.spec_ok]
    have : xs.val.length ≤ i.val := by scalar_tac
    simp [List.drop_eq_nil_of_le this]
termination_by xs.length - i.val
decreasing_by all_goals scalar_decr_tac

/-- $a \setminus b$: `a`'s elements not in `b`, in order. -/
theorem set_diff_spec (a b : jam_codec.HashSet) (ha : Asc a.val) :
    queue.set_diff a b ⦃ r => r.val = a.val.filter (fun y => decide (y ∉ b.val)) ∧ Asc r.val ⦄ := by
  unfold queue.set_diff
  rw [as_slice_val]; simp only [bind_ok]
  step with set_diff_loop_spec b (alloc.vec.Vec.deref a) (alloc.vec.Vec.new H32) 0#usize
    (by simp) (by simp [alloc.vec.Vec.deref]) as ⟨out, hout⟩
  have hv : out.val = a.val.filter (fun y => decide (y ∉ b.val)) := by
    simpa [alloc.vec.Vec.deref] using hout
  have hasc : Asc out.val := by
    unfold Asc at *; rw [hv]
    exact ha.sublist ((List.filter_sublist).map _)
  step with set_of_spec out hasc as ⟨r, hr⟩
  subst hr; exact ⟨hv, hasc⟩

/-- One ordered insertion into a strictly ascending vector: strictly ascending, the old elements
    and `k`, at most one longer. -/
theorem insert_step (v : alloc.vec.Vec H32) (k : H32) (hv : Asc v.val)
    (hfit : v.length + 1 ≤ Usize.max) :
    queue.insert_sorted (alloc.vec.Vec.deref v) k ⦃ w =>
      Asc w.val ∧ (∀ y, y ∈ w.val ↔ y ∈ v.val ∨ y = k) ∧ w.length ≤ v.length + 1 ⦄ := by
  apply WP.spec_mono (insert_sorted_spec (alloc.vec.Vec.deref v) k (by simpa [alloc.vec.Vec.deref] using hfit))
  rintro w ⟨n, hn, h1, h2, h3⟩
  have hd : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]
  have hdl : (alloc.vec.Vec.deref v).length = v.val.length := by simp [alloc.vec.Vec.deref, Slice.length]
  simp only [hd, hdl] at h1 h2 h3 hn
  obtain ⟨ha, hm⟩ := insert_asc v.val k n hn hv (fun j hj hjn => h1 j hj hjn) (fun hj => h2 hj)
  refine ⟨h3 ▸ ha, fun y => h3 ▸ hm y, ?_⟩
  simp only [alloc.vec.Vec.length, h3, List.length_append, List.length_take, List.length_drop]
  split <;> simp <;> omega

theorem set_insert_keys_loop_spec (d : Slice jam_codec.HashPair) (v : alloc.vec.Vec H32) (i : Usize)
    (hi : i.val ≤ d.length) (hv : Asc v.val) (hfit : v.length + (d.length - i.val) + 1 ≤ Usize.max) :
    queue.set_insert_keys_loop d v i ⦃ r => Asc r.val ∧
      ∀ y, y ∈ r.val ↔ y ∈ v.val ∨ y ∈ (d.val.drop i.val).map (·.key) ⦄ := by
  unfold queue.set_insert_keys_loop
  simp only []
  split
  · step as ⟨hp, hhp⟩
    step with insert_step v hp.key hv (by scalar_tac) as ⟨v1, ha1, hm1, hl1⟩
    step as ⟨i2, hi2⟩
    apply WP.spec_mono (set_insert_keys_loop_spec d v1 i2 (by scalar_tac) ha1 (by scalar_tac))
    rintro r ⟨har, hmr⟩
    refine ⟨har, fun y => ?_⟩
    have hlt : i.val < d.val.length := by scalar_tac
    rw [hmr, hm1, hi2, List.drop_eq_getElem_cons hlt, ← hhp]
    simp only [List.map_cons, List.mem_cons]
    tauto
  · simp only [WP.spec_ok]
    have : d.val.length ≤ i.val := by scalar_tac
    exact ⟨hv, fun y => by simp [List.drop_eq_nil_of_le this]⟩
termination_by d.length - i.val
decreasing_by scalar_decr_tac

/-- $a \cup \{k : (k, \_) \in d\}$. -/
theorem set_insert_keys_spec (a : jam_codec.HashSet) (d : Slice jam_codec.HashPair) (ha : Asc a.val)
    (hfit : a.length + d.length + 1 ≤ Usize.max) :
    queue.set_insert_keys a d ⦃ r => Asc r.val ∧
      ∀ y, y ∈ r.val ↔ y ∈ a.val ∨ y ∈ d.val.map (·.key) ⦄ := by
  unfold queue.set_insert_keys
  rw [as_slice_val]; simp only [bind_ok]
  step with extend_hashes_spec (alloc.vec.Vec.new H32) (alloc.vec.Vec.deref a)
    (by simp [alloc.vec.Vec.deref]) as ⟨v, hv⟩
  have e : v = a := by apply alloc.vec.Vec.ext; rw [hv]; simp [alloc.vec.Vec.deref]
  subst e
  step with set_insert_keys_loop_spec d v 0#usize (by simp) ha (by scalar_tac) as ⟨v1, ha1, hm1⟩
  step with set_of_spec v1 ha1 as ⟨r, hr⟩
  subst hr
  exact ⟨ha1, fun y => by simpa using hm1 y⟩

theorem pkgs_loop_spec (r : Slice jam_codec.WorkReport) (v : alloc.vec.Vec H32) (i : Usize)
    (hi : i.val ≤ r.length) (hv : Asc v.val) (hfit : v.length + (r.length - i.val) + 1 ≤ Usize.max) :
    queue.pkgs_loop r v i ⦃ w => Asc w.val ∧
      ∀ y, y ∈ w.val ↔ y ∈ v.val ∨ y ∈ (r.val.drop i.val).map (·.spec.package_hash) ⦄ := by
  unfold queue.pkgs_loop
  simp only []
  split
  · step as ⟨wr, hwr⟩
    step with insert_step v wr.spec.package_hash hv (by scalar_tac) as ⟨v1, ha1, hm1, hl1⟩
    step as ⟨i2, hi2⟩
    apply WP.spec_mono (pkgs_loop_spec r v1 i2 (by scalar_tac) ha1 (by scalar_tac))
    rintro w ⟨haw, hmw⟩
    refine ⟨haw, fun y => ?_⟩
    have hlt : i.val < r.val.length := by scalar_tac
    rw [hmw, hm1, hi2, List.drop_eq_getElem_cons hlt, ← hwr]
    simp only [List.map_cons, List.mem_cons]
    tauto
  · simp only [WP.spec_ok]
    have : r.val.length ≤ i.val := by scalar_tac
    exact ⟨hv, fun y => by simp [List.drop_eq_nil_of_le this]⟩
termination_by r.length - i.val
decreasing_by scalar_decr_tac

/-- $P(\mathbf{r})$: a strictly ascending set of exactly the reports' package hashes. -/
theorem pkgs_spec (r : Slice jam_codec.WorkReport) (hfit : r.length + 1 ≤ Usize.max) :
    queue.pkgs r ⦃ w => Asc w.val ∧ ∀ y, y ∈ w.val ↔ y ∈ r.val.map (·.spec.package_hash) ⦄ := by
  unfold queue.pkgs
  step with pkgs_loop_spec r (alloc.vec.Vec.new H32) 0#usize (by simp) (by simp [Asc])
    (by simp; scalar_tac) as ⟨v, ha, hm⟩
  step with set_of_spec v ha as ⟨w, hw⟩
  subst hw
  exact ⟨ha, fun y => by simpa using hm y⟩

/-! ## Clones: each returns its argument -/

theorem clone_bytes_spec (b : Slice U8) : queue.clone_bytes b ⦃ r => r.val = b.val ⦄ := by
  unfold queue.clone_bytes
  apply WP.spec_mono (Bridge.extend_from_slice_u8_spec (alloc.vec.Vec.new U8) b (by simp))
  intro r hr; simpa using hr

theorem clone_result_spec (r : jam_codec.WorkResult) : queue.clone_result r ⦃ r' => r' = r ⦄ := by
  unfold queue.clone_result
  rcases r with o | e
  · simp only []
    step with clone_bytes_spec (alloc.vec.Vec.deref o) as ⟨v, hv⟩
    have : v = o := by apply alloc.vec.Vec.ext; rw [hv]; simp [alloc.vec.Vec.deref]
    subst this; rfl
  · cases e <;> simp

theorem clone_digest_spec (d : jam_codec.WorkDigest) : queue.clone_digest d ⦃ d' => d' = d ⦄ := by
  unfold queue.clone_digest
  step with clone_result_spec d.result as ⟨wr, hwr⟩
  subst hwr; rfl

theorem clone_report_loop_spec (r : jam_codec.WorkReport) (digests : alloc.vec.Vec jam_codec.WorkDigest)
    (i : Usize) (hi : i.val ≤ r.digests.length) (hd : digests.val = r.digests.val.take i.val) :
    queue.clone_report_loop r digests i ⦃ t =>
      t = (r.spec, r.context, r.core, r.authorizer_hash, r.auth_gas_used, r.auth_trace,
        r.segment_root_lookup, r.digests) ⦄ := by
  unfold queue.clone_report_loop
  simp only []
  split
  · step as ⟨wd, hwd⟩
    step with clone_digest_spec wd as ⟨wd1, hwd1⟩
    have hl : digests.val.length = i.val := by rw [hd]; simp; scalar_tac
    step with alloc.vec.Vec.push_spec digests wd1 (by scalar_tac)
      as ⟨d1, hd1⟩
    step as ⟨i2, hi2⟩
    apply clone_report_loop_spec r d1 i2 (by scalar_tac)
    have hlt : i.val < r.digests.val.length := by scalar_tac
    rw [hd1, hd, hi2, List.take_succ_eq_append_getElem hlt, hwd1, hwd]
  · simp only [WP.spec_ok]
    have hle : r.digests.val.length ≤ i.val := by scalar_tac
    have : digests = r.digests := by
      apply alloc.vec.Vec.ext; rw [hd, List.take_of_length_le hle]
    rw [this]
termination_by r.digests.length - i.val
decreasing_by scalar_decr_tac

theorem dict_as_slice_val (d : jam_codec.HashDict) : jam_codec.HashDict.as_slice d = ok (alloc.vec.Vec.deref d) := rfl

theorem clone_dict_loop_spec (xs : Slice jam_codec.HashPair) (v : alloc.vec.Vec jam_codec.HashPair)
    (i : Usize) (hi : i.val ≤ xs.length) (hv : v.val = xs.val.take i.val) :
    queue.clone_dict_loop xs v i ⦃ r => r.val = xs.val ⦄ := by
  unfold queue.clone_dict_loop
  simp only []
  split
  · step as ⟨hp, hhp⟩
    have hl : v.val.length = i.val := by rw [hv]; simp; scalar_tac
    step with alloc.vec.Vec.push_spec v { hp with value := hp.value } (by scalar_tac)
      as ⟨v1, hv1⟩
    step as ⟨i2, hi2⟩
    apply clone_dict_loop_spec xs v1 i2 (by scalar_tac)
    have hlt : i.val < xs.val.length := by scalar_tac
    rw [hv1, hv, hi2, List.take_succ_eq_append_getElem hlt, hhp]
  · simp only [WP.spec_ok]
    have hle : xs.val.length ≤ i.val := by scalar_tac
    rw [hv, List.take_of_length_le hle]
termination_by xs.length - i.val
decreasing_by scalar_decr_tac

theorem clone_dict_spec (d : jam_codec.HashDict)
    (hd : (d.val.map hashPair).Pairwise (fun a b => compare a.1 b.1 = .lt)) :
    queue.clone_dict d ⦃ r => r = d ⦄ := by
  unfold queue.clone_dict
  rw [dict_as_slice_val]; simp only [bind_ok]
  step with clone_dict_loop_spec (alloc.vec.Vec.deref d) (alloc.vec.Vec.new jam_codec.HashPair) 0#usize
    (by simp) (by simp) as ⟨v, hv⟩
  have e : v = d := by apply alloc.vec.Vec.ext; rw [hv]; simp [alloc.vec.Vec.deref]
  subst e
  step with Refines.JamCodec.hashDict_from_sorted_spec v as ⟨o, ho1, ho2⟩
  cases o with
  | none => exact absurd hd (ho2 rfl)
  | some t => simp only [WP.spec_ok]; exact (ho1 t rfl).1

/-- `clone_report` returns the report itself, for a report with its order invariants. -/
theorem clone_report_spec (r : jam_codec.WorkReport) (hr : ReportSorted r) :
    queue.clone_report r ⦃ r' => r' = r ⦄ := by
  unfold queue.clone_report
  obtain ⟨t, h1, h2⟩ := spec_eq_ok
    (clone_report_loop_spec r (alloc.vec.Vec.new jam_codec.WorkDigest) 0#usize (by simp) (by simp))
  rw [h1, h2]
  simp only [bind_ok]
  step with clone_set_spec r.context.prerequisites hr.1 as ⟨hs, hhs⟩
  step with clone_bytes_spec (alloc.vec.Vec.deref r.auth_trace) as ⟨v1, hv1⟩
  step with clone_dict_spec r.segment_root_lookup hr.2 as ⟨hd1, hhd1⟩
  subst hhs hhd1
  have : v1 = r.auth_trace := by apply alloc.vec.Vec.ext; rw [hv1]; simp [alloc.vec.Vec.deref]
  subst this
  rfl

/-! ## The sets as jam-lean's `OctetSet`s -/

theorem contains_map_hashList (l : List H32) (y : List UInt8) :
    (l.map hashList).contains y = true ↔ ∃ h ∈ l, hashList h = y := by
  simp [List.contains_iff_mem]

theorem hashSet_contains (v : alloc.vec.Vec H32) (y : List UInt8) :
    (hashSet v).contains y = true ↔ ∃ h ∈ v.val, hashList h = y := by
  rw [hashSet, Std.ExtTreeSet.contains_ofList, contains_map_hashList]

/-- Two sets are equal when they contain the same octet sequences. -/
theorem octetSet_ext {s t : JAM.OctetSet} (h : ∀ y, s.contains y = true ↔ t.contains y = true) : s = t :=
  Std.ExtTreeSet.ext_contains (fun y => Bool.eq_iff_iff.mpr (h y))

/-- A hash is in the set iff it is in the vector. -/
theorem hashSet_contains_hash (v : alloc.vec.Vec H32) (h : H32) :
    (hashSet v).contains (hashList h) = true ↔ h ∈ v.val := by
  rw [hashSet_contains]
  constructor
  · rintro ⟨h', hm, e⟩; rw [← hashList_injective e]; exact hm
  · intro hm; exact ⟨h, hm, rfl⟩

/-- `set_diff`'s vector is jam-lean's difference. -/
theorem hashSet_filter_not_mem (a b : alloc.vec.Vec H32) (r : alloc.vec.Vec H32)
    (hr : r.val = a.val.filter (fun y => decide (y ∉ b.val))) :
    hashSet r = (hashSet a).diff (hashSet b) := by
  rw [Std.ExtTreeSet.diff_eq]
  apply octetSet_ext; intro y
  rw [Std.ExtTreeSet.contains_diff, hashSet_contains, Bool.and_eq_true, Bool.not_eq_true',
    hashSet_contains, hr]
  constructor
  · rintro ⟨h, hm, rfl⟩
    rw [List.mem_filter] at hm
    refine ⟨⟨h, hm.1, rfl⟩, ?_⟩
    cases hc : (hashSet b).contains (hashList h)
    · rfl
    · exact absurd ((hashSet_contains_hash b h).mp hc) (by simpa using hm.2)
  · rintro ⟨⟨h, hm, rfl⟩, hn⟩
    refine ⟨h, List.mem_filter.mpr ⟨hm, ?_⟩, rfl⟩
    simp only [decide_eq_true_eq]
    intro hb; rw [(hashSet_contains_hash b h).mpr hb] at hn; cases hn

/-- A vector with the old elements and a dictionary's keys is jam-lean's `insertMany` of the keys. -/
theorem hashSet_insert_keys (a r : alloc.vec.Vec H32) (d : alloc.vec.Vec jam_codec.HashPair)
    (hd : (d.val.map hashPair).Pairwise (fun a b => compare a.1 b.1 = .lt))
    (hr : ∀ y, y ∈ r.val ↔ y ∈ a.val ∨ y ∈ d.val.map (·.key)) :
    hashSet r = (hashSet a).insertMany (hashDict d).keys := by
  have hkeys : (hashDict d).keys = d.val.map (fun p => hashList p.key) := by
    rw [← Std.ExtTreeMap.map_fst_toList_eq_keys, hashDict, Spec.toList_ofList_of_sorted_keys _ hd]
    simp [hashPair]
  apply octetSet_ext; intro y
  rw [hkeys, Std.ExtTreeSet.contains_insertMany_list, Bool.or_eq_true, hashSet_contains,
    hashSet_contains]
  simp only [List.contains_iff_mem, List.mem_map]
  constructor
  · rintro ⟨h, hm, rfl⟩
    rcases (hr h).mp hm with ha | hk
    · exact Or.inl ⟨h, ha, rfl⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hk
      exact Or.inr ⟨p, hp, rfl⟩
  · rintro (⟨h, ha, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact ⟨h, (hr h).mpr (Or.inl ha), rfl⟩
    · exact ⟨p.key, (hr p.key).mpr (Or.inr (List.mem_map_of_mem hp)), rfl⟩

/-- A report's package as jam-lean reads it. -/
theorem pkg_workReport (w : jam_codec.WorkReport) :
    (workReport w).pkg = hashList w.spec.package_hash := rfl

/-- `pkgs`'s vector is jam-lean's `pkgs`. -/
theorem hashSet_pkgs (r : List jam_codec.WorkReport) (v : alloc.vec.Vec H32)
    (hv : ∀ y, y ∈ v.val ↔ y ∈ r.map (·.spec.package_hash)) :
    hashSet v = JAM.pkgs (r.map workReport) := by
  apply octetSet_ext; intro y
  rw [hashSet_contains, JAM.pkgs, Std.ExtTreeSet.contains_ofList, List.map_map]
  simp only [List.contains_iff_mem, List.mem_map, Function.comp_def, pkg_workReport]
  constructor
  · rintro ⟨h, hm, rfl⟩
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ((hv h).mp hm)
    exact ⟨w, hw, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w.spec.package_hash, (hv _).mpr (List.mem_map_of_mem hw), rfl⟩

/-! ## The queue functions -/

open Bridge.Acc in
theorem edit_entry_spec (e : accumulation.ReadyEntry) (he : ReadyInv e) (x : jam_codec.HashSet) :
    queue.edit_entry e x ⦃ o => match o with
      | none => (hashSet x).contains (workReport e.report).pkg = true
      | some e' => (hashSet x).contains (workReport e.report).pkg = false ∧
          readyEntryOf e' = (workReport e.report, (hashSet e.deps).diff (hashSet x)) ∧ ReadyInv e' ⦄ := by
  unfold queue.edit_entry
  rw [as_slice_val]; simp only [bind_ok]
  step with contains_spec (alloc.vec.Vec.deref x) e.report.spec.package_hash as ⟨b, hb⟩
  have hb' : b = true ↔ e.report.spec.package_hash ∈ x.val := by simpa [alloc.vec.Vec.deref] using hb
  rw [pkg_workReport]
  split
  · simp only [WP.spec_ok]; exact (hashSet_contains_hash x _).mpr (hb'.mp ‹_›)
  · step with clone_report_spec e.report he.1 as ⟨wr, hwr⟩
    step with set_diff_spec e.deps x he.2 as ⟨hs, hhs1, hhs2⟩
    subst hwr
    refine ⟨?_, ?_, he.1, hhs2⟩
    · cases hc : (hashSet x).contains (hashList e.report.spec.package_hash)
      · rfl
      · exact absurd (hb'.mpr ((hashSet_contains_hash x _).mp hc)) ‹_›
    · simp only [readyEntryOf, Prod.mk.injEq, true_and]
      exact hashSet_filter_not_mem e.deps x hs hhs1

/-- `editQueue` one entry at a time. -/
theorem editQueue_cons (w : JAM.WorkReport) (d : JAM.OctetSet) (r : List JAM.ReadyEntry) (x : JAM.OctetSet) :
    JAM.editQueue ((w, d) :: r) x =
      if x.contains w.pkg then JAM.editQueue r x else (w, d.diff x) :: JAM.editQueue r x := by
  simp only [Spec.Acc.editQueue_eq, List.filter_cons]
  split <;> simp_all

open Bridge.Acc in
theorem edit_queue_loop_spec (r : Slice accumulation.ReadyEntry) (x : jam_codec.HashSet)
    (out : alloc.vec.Vec accumulation.ReadyEntry) (i : Usize) (hi : i.val ≤ r.length)
    (hr : ∀ e ∈ r.val, ReadyInv e) (hout : out.length ≤ i.val) :
    queue.edit_queue_loop r x out i ⦃ v =>
      v.val.map readyEntryOf = out.val.map readyEntryOf ++
        JAM.editQueue ((r.val.drop i.val).map readyEntryOf) (hashSet x) ∧
      ((∀ e ∈ out.val, ReadyInv e) → ∀ e ∈ v.val, ReadyInv e) ⦄ := by
  unfold queue.edit_queue_loop
  simp only []
  split
  · step as ⟨re, hre⟩
    have hlt : i.val < r.val.length := by scalar_tac
    have hinv : ReadyInv re := hr re (by rw [hre]; exact List.getElem_mem hlt)
    step with edit_entry_spec re hinv x as ⟨o, ho⟩
    have hdrop : (r.val.drop i.val).map readyEntryOf =
        (workReport re.report, hashSet re.deps) :: (r.val.drop (i.val + 1)).map readyEntryOf := by
      rw [List.drop_eq_getElem_cons hlt, ← hre]; rfl
    cases o with
    | none =>
      simp only [bind_ok]
      step as ⟨i2, hi2⟩
      apply WP.spec_mono (edit_queue_loop_spec r x out i2 (by scalar_tac) hr (by scalar_tac))
      rintro v ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      rw [h1, hdrop, editQueue_cons, if_pos ho, hi2]
    | some e' =>
      obtain ⟨hc, he', hinv'⟩ := ho
      simp only []
      step with alloc.vec.Vec.push_spec out e' (by scalar_tac) as ⟨out1, hout1⟩
      step as ⟨i2, hi2⟩
      apply WP.spec_mono (edit_queue_loop_spec r x out1 i2 (by scalar_tac) hr (by simp [alloc.vec.Vec.length, hout1]; scalar_tac))
      rintro v ⟨h1, h2⟩
      refine ⟨?_, fun hall => h2 (fun e he => ?_)⟩
      · rw [h1, hout1, hdrop, editQueue_cons, if_neg (by simp [hc]), hi2]
        simp [he']
      · rw [hout1] at he
        rcases List.mem_append.mp he with h | h
        · exact hall e h
        · simp at h; subst h; exact hinv'
  · simp only [WP.spec_ok]
    have : r.val.length ≤ i.val := by scalar_tac
    refine ⟨?_, id⟩
    simp [List.drop_eq_nil_of_le this, Spec.Acc.editQueue_eq]
termination_by r.length - i.val
decreasing_by all_goals scalar_decr_tac

open Bridge.Acc in
/-- $E(\mathbf{r}, \mathbf{x})$: `edit_queue` is jam-lean's `editQueue`, and keeps the entries'
    invariants. -/
theorem edit_queue_spec (r : Slice accumulation.ReadyEntry) (x : jam_codec.HashSet)
    (hr : ∀ e ∈ r.val, ReadyInv e) :
    queue.edit_queue r x ⦃ v =>
      v.val.map readyEntryOf = JAM.editQueue (r.val.map readyEntryOf) (hashSet x) ∧
      ∀ e ∈ v.val, ReadyInv e ⦄ := by
  unfold queue.edit_queue
  apply WP.spec_mono (edit_queue_loop_spec r x (alloc.vec.Vec.new _) 0#usize (by simp) hr (by simp))
  rintro v ⟨h1, h2⟩
  exact ⟨by simpa using h1, h2 (by simp)⟩

open Bridge.Acc in
/-- $D(r)$: `deps` is jam-lean's `deps`, with the entry's invariant. -/
theorem deps_spec (r : jam_codec.WorkReport) (hr : ReportSorted r)
    (hfit : r.context.prerequisites.length + r.segment_root_lookup.length + 1 ≤ Usize.max) :
    queue.deps r ⦃ e => readyEntryOf e = JAM.deps (workReport r) ∧ ReadyInv e ⦄ := by
  unfold queue.deps
  step with clone_report_spec r hr as ⟨wr, hwr⟩
  subst hwr
  rw [dict_as_slice_val]; simp only [bind_ok]
  step with set_insert_keys_spec wr.context.prerequisites (alloc.vec.Vec.deref wr.segment_root_lookup) hr.1
    (by simpa [alloc.vec.Vec.deref, Slice.length] using hfit) as ⟨hs, ha, hm⟩
  refine ⟨?_, hr, ha⟩
  simp only [readyEntryOf, JAM.deps, Prod.mk.injEq, true_and]
  apply hashSet_insert_keys _ _ _ hr.2
  intro y; simpa [alloc.vec.Vec.deref] using hm y

/-- A set is empty iff its vector is. -/
theorem hashSet_isEmpty (v : alloc.vec.Vec H32) : (hashSet v).isEmpty = v.val.isEmpty := by
  cases hv : v.val with
  | nil => simp [hashSet, hv]
  | cons h t =>
    simp only [List.isEmpty_cons]
    rw [Bool.eq_false_iff]
    intro he
    have hc := (hashSet_contains_hash v h).mpr (by rw [hv]; exact List.mem_cons_self)
    rw [Std.ExtTreeSet.isEmpty_iff.mp he] at hc
    simp at hc

open Bridge.Acc in
theorem ready_entry_spec (e : accumulation.ReadyEntry) (he : ReadyInv e) :
    queue.ready_entry e ⦃ o => o = if (hashSet e.deps).isEmpty then some e.report else none ⦄ := by
  unfold queue.ready_entry
  rw [as_slice_val]; simp only [bind_ok]
  step as ⟨b, hb⟩
  rw [hashSet_isEmpty]
  split
  · step with clone_report_spec e.report he.1 as ⟨wr, hwr⟩
    subst hwr
    have : e.deps.val.isEmpty = true := by
      have := ‹b = true›; rw [hb] at this; simpa [alloc.vec.Vec.deref, Slice.length] using this
    simp [this]
  · simp only [WP.spec_ok]
    have : e.deps.val.isEmpty = false := by
      have h := ‹¬ b = true›; rw [hb] at h; simpa [alloc.vec.Vec.deref, Slice.length] using h
    simp [this]

theorem ready_cons (w : JAM.WorkReport) (d : JAM.OctetSet) (l : List JAM.ReadyEntry) :
    Spec.Acc.ready ((w, d) :: l) = if d.isEmpty then w :: Spec.Acc.ready l else Spec.Acc.ready l := by
  unfold Spec.Acc.ready
  rw [List.filterMap_cons]
  by_cases h : d.isEmpty = true <;> simp only [h, if_true, if_false, Bool.false_eq_true] <;> rfl

open Bridge.Acc in
theorem ready_loop_spec (r : Slice accumulation.ReadyEntry) (out : alloc.vec.Vec jam_codec.WorkReport)
    (i : Usize) (hi : i.val ≤ r.length) (hr : ∀ e ∈ r.val, ReadyInv e) (hout : out.length ≤ i.val) :
    queue.ready_loop r out i ⦃ v =>
      v.val.map workReport = out.val.map workReport ++ Spec.Acc.ready ((r.val.drop i.val).map readyEntryOf) ∧
      ((∀ w ∈ out.val, ReportSorted w) → ∀ w ∈ v.val, ReportSorted w) ∧ v.length ≤ out.length + (r.length - i.val) ⦄ := by
  unfold queue.ready_loop
  simp only []
  split
  · step as ⟨re, hre⟩
    have hlt : i.val < r.val.length := by scalar_tac
    have hinv : ReadyInv re := hr re (by rw [hre]; exact List.getElem_mem hlt)
    step with ready_entry_spec re hinv as ⟨o, ho⟩
    have hdrop : (r.val.drop i.val).map readyEntryOf =
        (workReport re.report, hashSet re.deps) :: (r.val.drop (i.val + 1)).map readyEntryOf := by
      rw [List.drop_eq_getElem_cons hlt, ← hre]; rfl
    subst ho
    by_cases hemp : (hashSet re.deps).isEmpty = true
    · rw [if_pos hemp]
      step with alloc.vec.Vec.push_spec out re.report (by scalar_tac) as ⟨out1, hout1⟩
      step as ⟨i2, hi2⟩
      apply WP.spec_mono (ready_loop_spec r out1 i2 (by scalar_tac) hr (by simp [alloc.vec.Vec.length, hout1]; scalar_tac))
      rintro v ⟨h1, h2, h3⟩
      refine ⟨?_, fun hall => h2 (fun w hw => ?_), by simp [alloc.vec.Vec.length, hout1] at h3 ⊢; scalar_tac⟩
      · rw [h1, hout1, hdrop, hi2, ready_cons, if_pos hemp]; simp
      · rw [hout1] at hw
        rcases List.mem_append.mp hw with h | h
        · exact hall w h
        · simp at h; subst h; exact hinv.1
    · rw [if_neg hemp]
      step as ⟨i2, hi2⟩
      apply WP.spec_mono (ready_loop_spec r out i2 (by scalar_tac) hr (by scalar_tac))
      rintro v ⟨h1, h2, h3⟩
      refine ⟨?_, h2, by scalar_tac⟩
      rw [h1, hdrop, hi2, ready_cons, if_neg hemp]
  · simp only [WP.spec_ok]
    have : r.val.length ≤ i.val := by scalar_tac
    refine ⟨?_, id, by scalar_tac⟩
    simp [List.drop_eq_nil_of_le this, Spec.Acc.ready]
termination_by r.length - i.val
decreasing_by all_goals scalar_decr_tac

open Bridge.Acc in
/-- The ready reports: jam-lean's `ready`, with the reports' invariants. -/
theorem ready_spec (r : Slice accumulation.ReadyEntry) (hr : ∀ e ∈ r.val, ReadyInv e) :
    queue.ready r ⦃ v => v.val.map workReport = Spec.Acc.ready (r.val.map readyEntryOf) ∧
      (∀ w ∈ v.val, ReportSorted w) ∧ v.length ≤ r.length ⦄ := by
  unfold queue.ready
  apply WP.spec_mono (ready_loop_spec r (alloc.vec.Vec.new _) 0#usize (by simp) hr (by simp))
  rintro v ⟨h1, h2, h3⟩
  exact ⟨by simpa using h1, h2 (by simp), by simpa using h3⟩

theorem extend_reports_loop_spec (g : Slice jam_codec.WorkReport) (out : alloc.vec.Vec jam_codec.WorkReport)
    (i : Usize) (hi : i.val ≤ g.length) (hrest : ∀ w ∈ g.val, ReportSorted w)
    (hfit : out.length + (g.length - i.val) ≤ Usize.max) :
    queue.extend_reports_loop g out i ⦃ v => v.val = out.val ++ g.val.drop i.val ⦄ := by
  unfold queue.extend_reports_loop
  simp only []
  split
  · step as ⟨wr, hwr⟩
    have hlt : i.val < g.val.length := by scalar_tac
    step with clone_report_spec wr (hrest wr (by rw [hwr]; exact List.getElem_mem hlt)) as ⟨wr1, hwr1⟩
    subst hwr1
    step with alloc.vec.Vec.push_spec out wr1 (by scalar_tac) as ⟨out1, hout1⟩
    step as ⟨i2, hi2⟩
    apply WP.spec_mono (extend_reports_loop_spec g out1 i2 (by scalar_tac) hrest
      (by simp [alloc.vec.Vec.length, hout1] at hfit ⊢; scalar_tac))
    intro v hv
    rw [hv, hout1, hi2, List.drop_eq_getElem_cons hlt, ← hwr]; simp
  · simp only [WP.spec_ok]
    have : g.val.length ≤ i.val := by scalar_tac
    simp [List.drop_eq_nil_of_le this]
termination_by g.length - i.val
decreasing_by scalar_decr_tac

open Bridge.Acc in
/-- The loop of `ready_order` (`ready_order_from`): `out` followed by jam-lean's `readyOrder` of the
    queue `q`. -/
theorem ready_order_from_loop_spec : ∀ (n : Nat) (out : alloc.vec.Vec jam_codec.WorkReport)
    (q : alloc.vec.Vec accumulation.ReadyEntry), q.length < n →
    (∀ e ∈ q.val, ReadyInv e) → (∀ w ∈ out.val, ReportSorted w) → out.length + q.length < Usize.max →
    queue.ready_order_from_loop out q ⦃ v =>
      v.val.map workReport = out.val.map workReport ++ JAM.readyOrder (q.val.map readyEntryOf) ∧
      (∀ w ∈ v.val, ReportSorted w) ∧ v.length ≤ out.length + q.length ⦄ := by
  intro n
  induction n with
  | zero => intro out q h; simp at h
  | succ n ih =>
    intro out q hn hr hout hfit
    unfold queue.ready_order_from_loop
    rw [Spec.Acc.readyOrder_eq]
    step with ready_spec (alloc.vec.Vec.deref q) (by simpa [alloc.vec.Vec.deref] using hr)
      as ⟨g, hg1, hg2, hg3⟩
    have hqd : (alloc.vec.Vec.deref q).val = q.val := by simp [alloc.vec.Vec.deref]
    have hqdl : (alloc.vec.Vec.deref q).length = q.length := by
      simp [alloc.vec.Vec.deref, Slice.length, alloc.vec.Vec.length]
    rw [hqd] at hg1
    rw [hqdl] at hg3
    step as ⟨b, hb⟩
    split
    · rename_i hbt
      have hg0 : g.val = [] := by
        have := hb ▸ hbt; simpa [alloc.vec.Vec.length] using this
      rw [← hg1, hg0]
      simp only [WP.spec_ok]
      refine ⟨by simp, hout, by scalar_tac⟩
    · rename_i hbf
      have hgne : g.val ≠ [] := by
        intro h0; apply hbf; rw [hb]; simp [alloc.vec.Vec.length, h0]
      step with pkgs_spec (alloc.vec.Vec.deref g) (by simp [alloc.vec.Vec.deref, Slice.length]; scalar_tac)
        as ⟨p, hp1, hp2⟩
      step with edit_queue_spec (alloc.vec.Vec.deref q) p (by simpa [alloc.vec.Vec.deref] using hr)
        as ⟨q2, hq1, hq2⟩
      have hP : hashSet p = JAM.pkgs (g.val.map workReport) :=
        hashSet_pkgs g.val p (fun y => by simpa [alloc.vec.Vec.deref] using hp2 y)
      have hlen := Spec.Acc.editQueue_ready_length (q.val.map readyEntryOf)
      rw [hqd] at hq1
      rw [← hg1, ← hP, ← hq1] at hlen
      simp only [List.length_map] at hlen
      step with extend_reports_loop_spec (alloc.vec.Vec.deref g) out 0#usize (by simp)
        (by simpa [alloc.vec.Vec.deref] using hg2)
        (by simp [alloc.vec.Vec.length, alloc.vec.Vec.deref, Slice.length] at hfit hlen ⊢; scalar_tac)
        as ⟨out1, hout1⟩
      simp only [alloc.vec.Vec.deref, Slice.from_val, List.drop_zero] at hout1
      step with ih out1 q2
        (by simp [alloc.vec.Vec.length] at hn ⊢; have := List.length_pos_of_ne_nil hgne; omega)
        hq2
        (by intro w hw; rw [hout1] at hw
            rcases List.mem_append.mp hw with h | h
            · exact hout w h
            · exact hg2 w h)
        (by simp [alloc.vec.Vec.length, hout1] at hfit hlen ⊢; omega) as ⟨v, hv1, hv2, hv3⟩
      have hgmap : g.val.map workReport ≠ [] := by simpa using hgne
      refine ⟨?_, hv2, ?_⟩
      · rw [hv1, hout1, List.map_append, List.append_assoc]
        congr 1
        rw [← hg1]
        cases hgm : g.val.map workReport with
        | nil => exact absurd hgm hgmap
        | cons w ws =>
          simp only []
          rw [← hgm, ← hP, ← hq1]
      · simp [alloc.vec.Vec.length, hout1] at hv3 hlen ⊢; omega

open Bridge.Acc in
/-- $Q(\mathbf{r})$: `ready_order` is jam-lean's `readyOrder`, no longer than the queue. -/
theorem ready_order_spec : ∀ (n : Nat) (r : Slice accumulation.ReadyEntry), r.length < n →
    (∀ e ∈ r.val, ReadyInv e) → r.length < Usize.max →
    queue.ready_order r ⦃ v => v.val.map workReport = JAM.readyOrder (r.val.map readyEntryOf) ∧
      (∀ w ∈ v.val, ReportSorted w) ∧ v.length ≤ r.length ⦄ := by
  intro _ r _ hr hfit
  unfold queue.ready_order
  rw [Spec.Acc.readyOrder_eq]
  step with ready_spec r hr as ⟨g, hg1, hg2, hg3⟩
  step as ⟨b, hb⟩
  split
  · rename_i hbt
    have hg0 : g.val = [] := by
      have := hb ▸ hbt; simpa [alloc.vec.Vec.length] using this
    rw [← hg1, hg0]
    simp
  · rename_i hbf
    have hgne : g.val ≠ [] := by
      intro h0; apply hbf; rw [hb]; simp [alloc.vec.Vec.length, h0]
    step with pkgs_spec (alloc.vec.Vec.deref g) (by simp [alloc.vec.Vec.deref, Slice.length]; scalar_tac)
      as ⟨p, hp1, hp2⟩
    step with edit_queue_spec r p hr as ⟨q, hq1, hq2⟩
    have hP : hashSet p = JAM.pkgs (g.val.map workReport) :=
      hashSet_pkgs g.val p (fun y => by simpa [alloc.vec.Vec.deref] using hp2 y)
    have hlen := Spec.Acc.editQueue_ready_length (r.val.map readyEntryOf)
    rw [← hg1, ← hP, ← hq1] at hlen
    simp only [List.length_map] at hlen
    unfold queue.ready_order_from
    step with ready_order_from_loop_spec (q.length + 1) g q (by omega) hq2 hg2
      (by simp [alloc.vec.Vec.length, Slice.length] at hlen hfit ⊢; omega) as ⟨v, hv1, hv2, hv3⟩
    have hgmap : g.val.map workReport ≠ [] := by simpa using hgne
    refine ⟨?_, hv2, ?_⟩
    · rw [hv1, ← hg1]
      cases hgm : g.val.map workReport with
      | nil => exact absurd hgm hgmap
      | cons w ws =>
        simp only []
        rw [← hgm, ← hP, ← hq1]
    · simp [alloc.vec.Vec.length, Slice.length] at hv3 hlen ⊢; omega

end Refines.JamAccumulate.Queue
