import JAM.Codec

/-! # Sets of octet sequences (Std, not jam-lean)

jam-lean's sets (`OctetSet`) are `Std.ExtTreeSet`s, listed in ascending order. The Rust holds a
set as a strictly ascending sequence; built from such a sequence, the set lists exactly it. -/

namespace Spec

/-- An `OctetSet` built from a strictly ascending list lists that list. -/
theorem toList_ofList_of_sorted (l : List (List UInt8))
    (h : l.Pairwise (fun a b => compare a b = .lt)) :
    (Std.ExtTreeSet.ofList l : JAM.OctetSet).toList = l := by
  have hord := (Std.ExtTreeSet.ofList l : JAM.OctetSet).ordered_toList
  have hnd : ∀ l' : List (List UInt8), l'.Pairwise (fun a b => compare a b = .lt) → l'.Nodup := by
    intro l' hl'
    exact hl'.imp (fun {a b} hab heq => by subst heq; simp at hab)
  have hperm : (Std.ExtTreeSet.ofList l : JAM.OctetSet).toList.Perm l := by
    rw [List.perm_ext_iff_of_nodup (hnd _ hord) (hnd _ h)]
    intro k
    simp [Std.ExtTreeSet.mem_toList, Std.ExtTreeSet.mem_ofList]
  refine hperm.eq_of_pairwise (fun a b _ _ hab hba => ?_) hord h
  rw [Std.OrientedCmp.eq_swap (cmp := compare), hba] at hab
  simp at hab

/-- An `OctetDict` built from a list whose keys are strictly ascending lists exactly that list. -/
theorem toList_ofList_of_sorted_keys (l : List (List UInt8 × List UInt8))
    (h : l.Pairwise (fun a b => compare a.1 b.1 = .lt)) :
    (Std.ExtTreeMap.ofList l : JAM.OctetDict).toList = l := by
  have hord := (Std.ExtTreeMap.ofList l : JAM.OctetDict).ordered_keys_toList
  have hdist : l.Pairwise (fun a b => ¬ compare a.1 b.1 = .eq) :=
    h.imp (fun {a b} hab heq => by rw [heq] at hab; simp at hab)
  have hnd : ∀ l' : List (List UInt8 × List UInt8),
      l'.Pairwise (fun a b => compare a.1 b.1 = .lt) → l'.Nodup := by
    intro l' hl'
    exact hl'.imp (fun {a b} hab heq => by subst heq; simp at hab)
  have hperm : (Std.ExtTreeMap.ofList l : JAM.OctetDict).toList.Perm l := by
    rw [List.perm_ext_iff_of_nodup (hnd _ hord) (hnd _ h)]
    rintro ⟨k, v⟩
    rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some]
    constructor
    · intro hget
      by_cases hk : (l.map Prod.fst).contains k
      · obtain ⟨⟨k', v'⟩, hmem, hkk⟩ : ∃ p ∈ l, p.1 = k := by simpa using hk
        simp only at hkk; subst hkk
        rw [Std.ExtTreeMap.getElem?_ofList_of_mem (Std.ReflCmp.compare_self) hdist hmem] at hget
        cases hget; exact hmem
      · rw [Std.ExtTreeMap.getElem?_ofList_of_contains_eq_false (by simpa using hk)] at hget
        cases hget
    · intro hmem
      exact Std.ExtTreeMap.getElem?_ofList_of_mem (Std.ReflCmp.compare_self) hdist hmem
  refine hperm.eq_of_pairwise (fun a b _ _ hab hba => ?_) hord h
  rw [Std.OrientedCmp.eq_swap (cmp := compare), hba] at hab
  simp at hab

/-- The order of octet sequences is transitive. -/
theorem compare_lt_trans {a b c : List UInt8} (hab : compare a b = .lt) (hbc : compare b c = .lt) :
    compare a c = .lt :=
  Std.TransCmp.lt_trans hab hbc

/-- A list whose adjacent elements are strictly ascending is strictly ascending. -/
theorem pairwise_of_adjacent {β : Type} (f : β → List UInt8) :
    ∀ (l : List β), (∀ j (hj : j + 1 < l.length), compare (f l[j]) (f l[j + 1]) = .lt) →
      (l.map f).Pairwise (fun a b => compare a b = .lt)
  | [], _ => List.Pairwise.nil
  | [_], _ => by simp
  | x :: y :: rest, h => by
    have hxy : compare (f x) (f y) = .lt := h 0 (by simp)
    have ih := pairwise_of_adjacent f (y :: rest) (fun j hj => h (j + 1) (by simp at hj ⊢; omega))
    refine List.Pairwise.cons ?_ ih
    intro a ha
    simp only [List.map_cons, List.mem_cons, List.mem_map] at ha
    rcases ha with rfl | ⟨z, hz, rfl⟩
    · exact hxy
    · simp only [List.map_cons, List.pairwise_cons, List.mem_map] at ih
      exact compare_lt_trans hxy (ih.1 _ ⟨z, hz, rfl⟩)

/-- A strictly ascending list has strictly ascending adjacent elements. -/
theorem adjacent_of_pairwise {β : Type} (f : β → List UInt8) (l : List β)
    (h : (l.map f).Pairwise (fun a b => compare a b = .lt)) :
    ∀ j (hj : j + 1 < l.length), compare (f l[j]) (f l[j + 1]) = .lt := by
  intro j hj
  rw [List.pairwise_iff_getElem] at h
  have := h j (j + 1) (by simp; omega) (by simp; omega) (by omega)
  simpa using this

/-- Comparing octet sequences that agree at their first octet compares the rests. -/
theorem compare_cons_eq (x : UInt8) (xs ys : List UInt8) :
    compare (x :: xs) (x :: ys) = compare xs ys := by
  simp [List.compare_cons_cons]

/-- Comparing octet sequences that differ at their first octet: `.lt` iff that octet is smaller. -/
theorem compare_cons_ne (x y : UInt8) (xs ys : List UInt8) (h : x ≠ y) :
    compare (x :: xs) (y :: ys) = .lt ↔ x.toNat < y.toNat := by
  rw [List.compare_cons_cons]
  rcases hc : compare x y with _ | _ | _
  · simp [Ordering.then]; exact (UInt8.lt_iff_toNat_lt).mp (Std.compare_eq_lt.mp hc)
  · exact absurd (Std.LawfulEqCmp.eq_of_compare hc) h
  · simp [Ordering.then]
    have : y < x := Std.compare_eq_gt.mp hc
    exact Nat.le_of_lt ((UInt8.lt_iff_toNat_lt).mp this)

end Spec
