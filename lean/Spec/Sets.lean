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

end Spec
