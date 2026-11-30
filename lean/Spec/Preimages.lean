import JAM.Preimages

/-! # Characterisation of jam-lean's preimage transition (`JAM.preimages`)

The only facts about `JAM/Preimages.lean` that `lean/Refines/JamPreimages.lean` uses:
`preimages_eq` (the checks in order, then $I$ as a fold over $\mathbf{E}_P$, which is sorted),
`preimageLt_iff`, `preimagesOrdered_pairwise` and `providable_eq`. -/

namespace Spec.Preimages

open JAM

theorem preimageLt_iff (a b : Nat × List UInt8) : preimageLt a b = true ↔ compare a b = .lt := by
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
  show _ ↔ (compare a1 b1).then (compare a2 b2) = .lt
  unfold preimageLt
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]
  rcases Nat.lt_trichotomy a1 b1 with h | h | h
  · simp [h, Nat.compare_eq_lt.mpr h]
  · subst h; simp [Std.compare_eq_lt]
  · have : ¬ a1 < b1 := by omega
    have h2 : ¬ a1 = b1 := by omega
    simp [this, h2, Nat.compare_eq_gt.mpr h]

theorem preimagesOrdered_pairwise : ∀ (l : List (Nat × List UInt8)), preimagesOrdered l = true →
    l.Pairwise (fun a b => compare a b = .lt)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    simp only [preimagesOrdered, Bool.and_eq_true] at h
    have ih := preimagesOrdered_pairwise (b :: rest) h.2
    have hab := (preimageLt_iff a b).mp h.1
    refine List.Pairwise.cons ?_ ih
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hab
    · exact Std.TransCmp.lt_trans hab (List.rel_of_pairwise_cons ih hc)

theorem toList_ofList_of_sorted (l : List (Nat × List UInt8))
    (h : l.Pairwise (fun a b => compare a b = .lt)) :
    (Std.ExtTreeSet.ofList l : Std.ExtTreeSet (Nat × List UInt8)).toList = l := by
  have hord := (Std.ExtTreeSet.ofList l : Std.ExtTreeSet (Nat × List UInt8)).ordered_toList
  have hnd : ∀ l' : List (Nat × List UInt8), l'.Pairwise (fun a b => compare a b = .lt) → l'.Nodup := by
    intro l' hl'
    exact hl'.imp (fun {a b} hab heq => by subst heq; simp at hab)
  have hperm : (Std.ExtTreeSet.ofList l : Std.ExtTreeSet (Nat × List UInt8)).toList.Perm l := by
    rw [List.perm_ext_iff_of_nodup (hnd _ hord) (hnd _ h)]
    intro k
    simp [Std.ExtTreeSet.mem_toList, Std.ExtTreeSet.mem_ofList]
  refine hperm.eq_of_pairwise (fun a b _ _ hab hba => ?_) hord h
  rw [Std.OrientedCmp.eq_swap (cmp := compare), hba] at hab
  simp at hab

/-- One step of $I$ (GP §12.2): integrate $(s, \mathbf{i})$ if its request is still `[]`. -/
def integStep (slot : Nat) (d : Accounts) (p : Nat × List UInt8) : Accounts :=
  let h := (Blake2b.hash256 ⟨p.2.toArray⟩).toList
  match d.get? p.1 with
  | some a =>
    if a.requestGet h p.2.length == some [] then
      d.insert p.1 { a.requestSet h p.2.length [slot] with preimages := a.preimages.insert h p.2 }
    else d
  | none => d

/-- The preimage transition as a chain of conditions, with $I$ as a fold over $\mathbf{E}_P$ in order. -/
theorem preimages_eq (prior postAcc : Accounts) (xs : List (Nat × List UInt8)) (slot : Nat) :
    preimages prior postAcc xs slot =
      if xs.length > 256 then .error .tooMany
      else if (xs.map (·.2.length)).sum > 33554432 then .error .tooMuchData
      else if preimagesOrdered xs = false then .error .notSortedUnique
      else if (xs.all fun p => providable prior p.1 p.2) = false then .error .unneeded
      else .ok (xs.foldl (integStep slot) postAcc) := by
  unfold preimages
  simp only [show Constants.Cmaxxtpreimageslen = 256 from rfl,
    show Constants.Cmaxxtpreimagesdatasize = 33554432 from rfl]
  by_cases h1 : xs.length > 256
  · simp [h1]
  by_cases h2 : (xs.map (·.2.length)).sum > 33554432
  · simp [h1, h2]
  cases h3 : preimagesOrdered xs
  · simp [h1, h2]
  by_cases h4 : (xs.all fun p => providable prior p.1 p.2) = true
  · simp only [h1, h2, h4, ↓reduceIte, Bool.not_true, Bool.false_eq_true, Bool.true_eq_false]
    unfold integrateProvisions
    rw [Std.ExtTreeSet.foldl_eq_foldl_toList, toList_ofList_of_sorted _ (preimagesOrdered_pairwise _ h3)]
    rfl
  · simp only [Bool.not_eq_true] at h4
    simp [h1, h2, h4]

theorem providable_eq (d : Accounts) (s : Nat) (i : List UInt8) : providable d s i =
    match d.get? s with
    | some a => a.requestGet (Blake2b.hash256 ⟨i.toArray⟩).toList i.length == some []
    | none => false := rfl

theorem preimagesOrdered_cons_cons (a b : Nat × List UInt8) (rest : List (Nat × List UInt8)) :
    preimagesOrdered (a :: b :: rest) = (preimageLt a b && preimagesOrdered (b :: rest)) := rfl

theorem preimagesOrdered_short (l : List (Nat × List UInt8)) (h : l.length ≤ 1) :
    preimagesOrdered l = true := by
  match l, h with
  | [], _ => rfl
  | [_], _ => rfl

theorem preimageLt_eq (a b : Nat × List UInt8) :
    preimageLt a b = (a.1 < b.1 || (a.1 == b.1 && decide (a.2 < b.2))) := rfl

end Spec.Preimages
