import Spec.JamAccumulate.Conservation.RunInv

/-! # Conservation: `new` keeps the run invariant

`runInv2_newStep`: `new`'s outcome (`newStep`) keeps `RunInv2`, given `IdRoom` at the call. The
committing branch inserts the new account at a free id `i'` (not added to the modified set) and
charges its threshold balance `t` to the payer `s`, which `j` may modify (or effectively
supervises), so the value bound loses `t` at `s` and gains at most `t` at `i'`. -/

namespace Spec.Acc

open JAM PVM AccHost

/-- Keys only grow under `insert`. -/
private theorem get_insert_none {d : Accounts} {k q : Nat} {a : ServiceAccount}
    (h : (d.insert k a).get? q = none) : d.get? q = none := by
  by_cases e : q = k
  · subst e; rw [get_insert_self] at h; simp at h
  · rwa [get_insert_ne _ _ _ _ e] at h

private theorem isSome_insert {d : Accounts} {k q : Nat} {a : ServiceAccount}
    (h : (d.get? q).isSome) : ((d.insert k a).get? q).isSome := by
  by_cases e : q = k
  · subst e; rw [get_insert_self]; rfl
  · rw [get_insert_ne _ _ _ _ e]; exact h

private theorem contains_insert_false {d : Accounts} {k q : Nat} {a : ServiceAccount}
    (h : d.contains q = false) (hne : q ≠ k) : (d.insert k a).contains q = false := by
  rw [contains_eq_isSome, get_insert_ne _ _ _ _ hne, ← contains_eq_isSome]; exact h

/-- The committing step of `new`, abstracted over its data. -/
theorem runInv2_newCommit {e : PartialState} {j : Nat} {b : Accounts} {X : Implications}
    (h : RunInv2 e j b X) (s i' iStar t : Nat) (a sa sa' : ServiceAccount)
    (hs : X.state.accounts.get? s = some sa) (hi' : X.state.accounts.contains i' = false)
    (hstar : X.state.accounts.contains iStar = false) (hne : iStar ≠ i')
    (hrange : SId ≤ iStar ∧ iStar < SId + NId)
    (hown : (e.accounts.get? s).isSome → j = s ∨ j = effectiveSupervisor e.accounts s)
    (hwa : weight a ≤ t) (hwsa : weight sa' + t = weight sa)
    (h1 : sa'.supervisor = sa.supervisor) (h2 : sa'.supervisorCreated = sa.supervisorCreated)
    (h3 : sa'.created = sa.created) :
    RunInv2 e j b (putAcct { X with state := { X.state with accounts := X.state.accounts.insert i' a }, nextFree := iStar }
      s sa') := by
  have hi'n : X.state.accounts.get? i' = none := by
    cases hh : X.state.accounts.get? i' with
    | none => rfl
    | some _ => rw [contains_eq_isSome, hh] at hi'; simp at hi'
  have hsi : s ≠ i' := by intro c; subst c; rw [hs] at hi'n; simp at hi'n
  have hji : j ≠ i' := by
    intro c; subst c; have := h.self; rw [hi'n] at this; simp at this
  have hs1 : (X.state.accounts.insert i' a).get? s = some sa := by rw [get_insert_ne _ _ _ _ hsi, hs]
  refine
    { id := h.id
      je := h.je
      self := ?_
      owned := ?_
      sup := ?_
      gone := ?_
      range := hrange
      fresh := ?_
      value := ?_ }
  · show (((X.state.accounts.insert i' a).insert s sa').get? j).isSome
    exact isSome_insert (isSome_insert h.self)
  · intro q hq hc
    have hc' : (X.modified.insert s).contains q = true := hc
    rw [Std.ExtTreeSet.contains_insert] at hc'
    simp only [Bool.or_eq_true, beq_iff_eq] at hc'
    rcases hc' with hc' | hc'
    · have : s = q := by simpa [Nat.compare_eq_eq] using hc'
      subst this; exact hown hq
    · exact h.owned q hq hc'
  · intro q hq hE
    have hE' : effectiveSupervisor ((X.state.accounts.insert i' a).insert s sa') q = j := hE
    rw [E_insert_same _ _ _ _ hs1 h1 h2 h3] at hE'
    by_cases hqi : q = i'
    · subst hqi; exact h.gone q hq hi'n
    · rcases E_insert_new _ _ _ _ _ hqi hji hE' with h' | h'
      · exact h.sup q hq h'
      · left; exact h'.symm
  · intro q hq hn
    have hn' : ((X.state.accounts.insert i' a).insert s sa').get? q = none := hn
    exact h.gone q hq (get_insert_none (get_insert_none hn'))
  · intro _
    show ((X.state.accounts.insert i' a).insert s sa').contains iStar = false
    have hss : iStar ≠ s := by
      intro c; subst c; rw [contains_eq_isSome, hs] at hstar; simp at hstar
    exact contains_insert_false (contains_insert_false hstar hne) hss
  · intro P hP
    have hP' : Covers e X.modified P := covers_mono (fun q hq => by
      show (X.modified.insert s).contains q = true
      rw [Std.ExtTreeSet.contains_insert]; simp [hq]) hP
    have hv := h.value P hP'
    show oldPart ((X.state.accounts.insert i' a).insert s sa') e P +
      newPart ((X.state.accounts.insert i' a).insert s sa') e + (X.xfers.map (·.amount)).sum ≤ oldPart b e P
    have u1 := value_update X.state.accounts (X.state.accounts.insert i' a) e P i'
      (fun q hq => get_insert_ne _ _ _ _ hq)
    have u2 := value_update (X.state.accounts.insert i' a) ((X.state.accounts.insert i' a).insert s sa') e P s
      (fun q hq => get_insert_ne _ _ _ _ hq)
    have c1 : cAt X.state.accounts e P i' = 0 := by
      unfold cAt wAt; rw [hi'n]; split <;> simp
    have c2 : cAt (X.state.accounts.insert i' a) e P i' ≤ t := by
      unfold cAt; rw [wAt_insert_self]; split <;> (try split) <;> omega
    have c3 : cAt (X.state.accounts.insert i' a) e P s = weight sa := by
      unfold cAt wAt; rw [hs1]
      split
      · rename_i hes
        have : P s = true := hP s (by rw [← contains_eq_isSome]; exact hes) (by
          show (X.modified.insert s).contains s = true
          rw [Std.ExtTreeSet.contains_insert]; simp)
        simp [this]
      · rfl
    have c4 : cAt ((X.state.accounts.insert i' a).insert s sa') e P s ≤ weight sa' := by
      unfold cAt; rw [wAt_insert_self]; split <;> (try split) <;> omega
    omega

/-- **`new` keeps the run invariant**, given `IdRoom` at the call. -/
theorem runInv2_newStep {e : PartialState} {j : Nat} {b : Accounts} {X : Implications}
    (h : RunInv2 e j b X) (hroom : IdRoom X.state.accounts) (slot s i mode : Nat) (bs : List UInt8) :
    RunInv2 e j b (newStep X slot s i mode bs).2 := by
  unfold newStep
  dsimp only
  generalize ({ codeHash := bs.take 32, balance := 0, supervisor := X.id, supervisorCreated := X.self.created,
                minAccGas := Num.decodeLE ((bs.drop 36).take 8), minMemoGas := Num.decodeLE ((bs.drop 44).take 8),
                created := slot, gratis := Num.decodeLE ((bs.drop 52).take 8), lastAcc := 0, parent := X.id } :
                ServiceAccount).requestSet (bs.take 32) (Num.decodeLE ((bs.drop 32).take 4)) [] = A0
  generalize A0.minBalance = t
  have hS : SId = 65536 := rfl
  have hfresh : X.state.accounts.contains X.nextFree = false := h.fresh hroom
  have hr0 := h.range
  by_cases hm : mode = 0 ∨ mode = 2 <;> by_cases hreg : X.id = X.state.registrar ∧ i < 65536
  all_goals first
    | have hmE : (mode = 0 ∨ mode = 2) = True := propext ⟨fun _ => trivial, fun _ => hm⟩
    | have hmE : (mode = 0 ∨ mode = 2) = False := propext ⟨fun x => hm x, False.elim⟩
  all_goals first
    | have hrE : (X.id = X.state.registrar ∧ i < 65536) = True := propext ⟨fun _ => trivial, fun _ => hreg⟩
    | have hrE : (X.id = X.state.registrar ∧ i < 65536) = False := propext ⟨fun x => hreg x, False.elim⟩
  all_goals simp only [hmE, hrE, ite_true, ite_false]
  all_goals
    (split; exact h; split; exact h; rename_i sa hs; split; exact h; rename_i hok; split; exact h
     rename_i hcash; split; exact h; rename_i hfull
     refine runInv2_newCommit h s _ _ t _ sa _ hs ?_ ?_ ?_ ?_ ?_ ?_ ?_ rfl rfl rfl)
  all_goals first
    | exact hfresh
    | exact h.range
    | exact (checkId_free_ne X.state.accounts hroom X.nextFree hr0 hfresh).1
    | exact (checkId_free_ne X.state.accounts hroom X.nextFree hr0 hfresh).2
    | (cases hc : X.state.accounts.contains i
       · rfl
       · exact absurd ⟨hreg.1, hreg.2, hc⟩ hfull)
    | (have := hr0.1; rw [hS] at this; omega)
    | (intro hq
       have hmay : mayModify X s = true := by revert hok; cases mayModify X s <;> simp
       exact mayModify_owned h s hmay hq)
    | (intro hq
       have hb : (X.id == effectiveSupervisor X.state.accounts s) = true := by
         revert hok; cases (X.id == effectiveSupervisor X.state.accounts s) <;> simp
       exact h.sup s hq (by rw [← h.id]; exact (beq_iff_eq.mp hb).symm))
    | (unfold weight; dsimp only; split <;> omega)
    | (unfold weight; dsimp only; omega)
    | (have hc := checkId_range X.state.accounts (X.state.accounts.size + 1)
          (65536 + (X.nextFree - 65536 + 42) % (2 ^ 32 - 65536 - 2 ^ 8)) (by
            have := hr0; simp only [hS, Constants.Cminpublicindex] at this ⊢; omega)
       simp only [hS]; simp only [Constants.Cminpublicindex] at hc; exact hc)

end Spec.Acc
