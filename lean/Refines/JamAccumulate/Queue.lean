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

end Refines.JamAccumulate.Queue
