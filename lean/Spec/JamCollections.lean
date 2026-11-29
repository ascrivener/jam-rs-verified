import Std.Data.ExtTreeMap
import Std.Data.ExtTreeSet

/-! # Std's ordered maps and sets, built from strictly ascending lists (Std, not jam-lean)

jam-lean's state holds dictionaries as `Std.ExtTreeMap` and sets as `Std.ExtTreeSet`, ordered by
`compare`. The Rust holds them as strictly ascending sequences. These lemmas describe the map or
set built (`ofList`) from such a sequence: it lists exactly that sequence, and its lookups,
insertions and erasures are those of the sequence. Generic in the key type `α`, for any lawful
total order. -/

namespace Spec.Collections

set_option linter.unusedSectionVars false

variable {α β : Type} [Ord α] [BEq α] [LawfulBEq α] [Std.TransCmp (compare : α → α → Ordering)]
  [Std.LawfulEqCmp (compare : α → α → Ordering)]

/-- Strictly ascending in `compare`. -/
def Asc (l : List α) : Prop := l.Pairwise (fun a b => compare a b = .lt)

theorem asc_nodup {l : List α} (h : Asc l) : l.Nodup :=
  h.imp (fun {a b} hab heq => by subst heq; simp at hab)

/-- Two strictly ascending lists with the same elements are equal. -/
theorem asc_eq_of_perm {l₁ l₂ : List α} (hp : l₁.Perm l₂) (h₁ : Asc l₁) (h₂ : Asc l₂) :
    l₁ = l₂ := by
  refine hp.eq_of_pairwise (fun a b _ _ hab hba => ?_) h₁ h₂
  rw [Std.OrientedCmp.eq_swap (cmp := compare), hba] at hab
  simp at hab

/-- A set built from a strictly ascending list lists that list. -/
theorem set_toList_ofList (l : List α) (h : Asc l) :
    (Std.ExtTreeSet.ofList l : Std.ExtTreeSet α).toList = l := by
  have hord := (Std.ExtTreeSet.ofList l : Std.ExtTreeSet α).ordered_toList
  have hperm : (Std.ExtTreeSet.ofList l : Std.ExtTreeSet α).toList.Perm l := by
    rw [List.perm_ext_iff_of_nodup (asc_nodup hord) (asc_nodup h)]
    intro k
    rw [Std.ExtTreeSet.mem_toList, Std.ExtTreeSet.mem_ofList]; simp
  exact asc_eq_of_perm hperm hord h

/-- A map built from a list whose keys are strictly ascending lists exactly that list. -/
theorem map_toList_ofList (l : List (α × β)) (h : Asc (l.map Prod.fst)) :
    (Std.ExtTreeMap.ofList l : Std.ExtTreeMap α β).toList = l := by
  have hk : l.Pairwise (fun a b => compare a.1 b.1 = .lt) := List.pairwise_map.mp h
  have hord := (Std.ExtTreeMap.ofList l : Std.ExtTreeMap α β).ordered_keys_toList
  have hdist : l.Pairwise (fun a b => ¬ compare a.1 b.1 = .eq) :=
    hk.imp (fun {a b} hab heq => by rw [heq] at hab; simp at hab)
  have hnd : ∀ l' : List (α × β), l'.Pairwise (fun a b => compare a.1 b.1 = .lt) → l'.Nodup := by
    intro l' hl'
    exact hl'.imp (fun {a b} hab heq => by subst heq; simp at hab)
  have hperm : (Std.ExtTreeMap.ofList l : Std.ExtTreeMap α β).toList.Perm l := by
    rw [List.perm_ext_iff_of_nodup (hnd _ hord) (hnd _ hk)]
    rintro ⟨k, v⟩
    rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some]
    constructor
    · intro hget
      by_cases hc : (l.map Prod.fst).contains k
      · obtain ⟨⟨k', v'⟩, hmem, hkk⟩ : ∃ p ∈ l, p.1 = k := by simpa using hc
        simp only at hkk; subst hkk
        rw [Std.ExtTreeMap.getElem?_ofList_of_mem (Std.ReflCmp.compare_self) hdist hmem] at hget
        cases hget; exact hmem
      · rw [Std.ExtTreeMap.getElem?_ofList_of_contains_eq_false (by simpa using hc)] at hget
        cases hget
    · intro hmem
      exact Std.ExtTreeMap.getElem?_ofList_of_mem (Std.ReflCmp.compare_self) hdist hmem
  refine hperm.eq_of_pairwise (fun a b _ _ hab hba => ?_) hord hk
  rw [Std.OrientedCmp.eq_swap (cmp := compare), hba] at hab
  simp at hab

theorem lt_trans {a b c : α} (hab : compare a b = .lt) (hbc : compare b c = .lt) :
    compare a c = .lt :=
  Std.TransCmp.lt_trans hab hbc

/-- A list whose adjacent elements are strictly ascending is strictly ascending. -/
theorem asc_of_adjacent {γ : Type} (f : γ → α) :
    ∀ (l : List γ), (∀ j (hj : j + 1 < l.length), compare (f l[j]) (f l[j + 1]) = .lt) →
      Asc (l.map f)
  | [], _ => List.Pairwise.nil
  | [_], _ => by simp [Asc]
  | x :: y :: rest, h => by
    have hxy : compare (f x) (f y) = .lt := h 0 (by simp)
    have ih := asc_of_adjacent f (y :: rest) (fun j hj => h (j + 1) (by simp at hj ⊢; omega))
    refine List.Pairwise.cons ?_ ih
    intro a ha
    simp only [List.map_cons, List.mem_cons, List.mem_map] at ha
    rcases ha with rfl | ⟨z, hz, rfl⟩
    · exact hxy
    · simp only [Asc, List.map_cons, List.pairwise_cons, List.mem_map] at ih
      exact lt_trans hxy (ih.1 _ ⟨z, hz, rfl⟩)

/-- A strictly ascending list has strictly ascending adjacent elements. -/
theorem adjacent_of_asc {γ : Type} (f : γ → α) (l : List γ) (h : Asc (l.map f)) :
    ∀ j (hj : j + 1 < l.length), compare (f l[j]) (f l[j + 1]) = .lt := by
  intro j hj
  unfold Asc at h
  rw [List.pairwise_iff_getElem] at h
  have := h j (j + 1) (by simp; omega) (by simp; omega) (by omega)
  simpa using this

/-- Two strictly ascending lists with the same members are equal. -/
theorem asc_eq_of_mem_iff {l₁ l₂ : List α} (h₁ : Asc l₁) (h₂ : Asc l₂)
    (h : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ :=
  asc_eq_of_perm ((List.perm_ext_iff_of_nodup (asc_nodup h₁) (asc_nodup h₂)).mpr h) h₁ h₂

/-- A list without repetitions, sorted non-strictly, is strictly ascending. -/
theorem asc_of_pairwise_le_nodup {l : List α} (h : l.Pairwise (fun a b => compare a b ≠ .gt))
    (hnd : l.Nodup) : Asc l := by
  unfold Asc
  refine (h.and hnd).imp ?_
  rintro a b ⟨h1, h2⟩
  rcases hc : compare a b
  · rfl
  · exact absurd (Std.LawfulEqCmp.eq_of_compare hc) h2
  · exact absurd hc h1

/-- `eraseDups` leaves no repetitions. -/
theorem nodup_eraseDups : ∀ (l : List α), l.eraseDups.Nodup
  | [] => by simp [List.eraseDups, List.eraseDupsBy, List.eraseDupsBy.loop]
  | a :: as => by
    rw [List.eraseDups_cons]
    have : (as.filter (fun b => !b == a)).length < as.length + 1 :=
      Nat.lt_add_one_of_le (List.length_filter_le _ as)
    refine List.nodup_cons.mpr ⟨?_, nodup_eraseDups _⟩
    simp [List.mem_eraseDups]
termination_by l => l.length

/-- In a map built from a list with strictly ascending keys, `k ↦ w` is an entry iff it is in the
    list. -/
theorem getElem?_ofList_eq_some_iff (l : List (α × β)) (h : Asc (l.map Prod.fst)) (k : α) (w : β) :
    (Std.ExtTreeMap.ofList l : Std.ExtTreeMap α β)[k]? = some w ↔ (k, w) ∈ l := by
  rw [← Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, map_toList_ofList l h]

/-- Maps built from lists with strictly ascending keys are equal iff the lists have the same
    entries. Used with a description of the new list's entries (insert, erase). -/
theorem ofList_eq_of_mem_iff (l : List (α × β)) (h : Asc (l.map Prod.fst))
    (t : Std.ExtTreeMap α β) (ht : ∀ k w, t[k]? = some w ↔ (k, w) ∈ l) :
    (Std.ExtTreeMap.ofList l : Std.ExtTreeMap α β) = t := by
  apply Std.ExtTreeMap.ext_getElem?
  intro k
  apply Option.ext
  intro w
  rw [getElem?_ofList_eq_some_iff l h, ht]

/-- The entries of `t.insert k v`: `k ↦ v`, and the entries of `t` at other keys. -/
theorem getElem?_insert_eq_some_iff (t : Std.ExtTreeMap α β) (k k' : α) (v w : β) :
    (t.insert k v)[k']? = some w ↔ (k' = k ∧ w = v) ∨ (k' ≠ k ∧ t[k']? = some w) := by
  rw [Std.ExtTreeMap.getElem?_insert]
  by_cases hk : k' = k
  · subst hk; simp [Std.ReflCmp.compare_self, eq_comm]
  · have : compare k k' ≠ .eq := fun h => hk (Std.LawfulEqCmp.eq_of_compare h).symm
    simp [this, hk]

/-- The entries of `t.erase k`: those of `t` at other keys. -/
theorem getElem?_erase_eq_some_iff (t : Std.ExtTreeMap α β) (k k' : α) (w : β) :
    (t.erase k)[k']? = some w ↔ k' ≠ k ∧ t[k']? = some w := by
  rw [Std.ExtTreeMap.getElem?_erase]
  by_cases hk : k' = k
  · subst hk; simp [Std.ReflCmp.compare_self]
  · have : compare k k' ≠ .eq := fun h => hk (Std.LawfulEqCmp.eq_of_compare h).symm
    simp [this, hk]

/-- Sets built from strictly ascending lists are equal iff the lists have the same members. -/
theorem set_ofList_eq_of_mem_iff (l : List α) (h : Asc l) (t : Std.ExtTreeSet α)
    (ht : ∀ k, k ∈ t ↔ k ∈ l) : (Std.ExtTreeSet.ofList l : Std.ExtTreeSet α) = t := by
  apply Std.ExtTreeSet.ext_mem
  intro k
  rw [ht, Std.ExtTreeSet.mem_ofList, List.contains_iff_mem]

/-- Inserting an element between a strictly ascending list's prefix (all below it) and suffix (all
    above it) keeps it strictly ascending. -/
theorem asc_insert_middle (l : List α) (i : Nat) (x : α) (h : Asc l)
    (hlt : ∀ y ∈ l.take i, compare y x = .lt) (hgt : ∀ y ∈ l.drop i, compare x y = .lt) :
    Asc (l.take i ++ x :: l.drop i) := by
  have h' := h
  unfold Asc at h' ⊢
  rw [← List.take_append_drop i l, List.pairwise_append] at h'
  obtain ⟨h1, h2, h3⟩ := h'
  rw [List.pairwise_append, List.pairwise_cons]
  refine ⟨h1, ⟨hgt, h2⟩, ?_⟩
  intro a ha b hb
  rcases List.mem_cons.mp hb with rfl | hb
  · exact hlt a ha
  · exact h3 a ha b hb

end Spec.Collections
