import Spec.JamAccumulate.Conservation.Value
import Spec.JamAccumulate.Conservation.IdRoom
import Spec.JamAccumulate.Accumulate
import Spec.JamAccumulate.Account
import Spec.JamAccumulate.Rest

/-! # Conservation: the per-run invariant

`RunInv2 e j b X`: the implications `X` of service `j`'s Ψ_A run, in a round with input state `e`,
started from the accounts `b` (`e`'s, with `j`'s incoming transfers credited):
* `X`'s service is `j`, an account of `e` and of `X`;
* every account of `e` in the modified set is `j` or one `j` effectively supervises in `e` (`owned`);
* every account of `e` that `j` effectively supervises in `X` is `j` or effectively supervised by `j`
  in `e` (`sup`), and every account of `e` no longer in `X` is too (`gone`: only `j`'s `eject`
  removes accounts);
* the next free id is in `[S, S + N)` and, where the dictionary has room (`IdRoom`, findings F8), is free (`fresh`);
* the value bound `value`: for every key set `P` covering the modified accounts, the selected old
  accounts plus the new accounts plus the deferred transfers are worth at most `b`'s selected accounts.

Every host call keeps it, given `IdRoom` at the call (`RunRoom`). -/

namespace Spec.Acc

open JAM PVM AccHost

/-- $\mathsf{S}$, the minimum public service id. -/
abbrev SId : Nat := Constants.Cminpublicindex
/-- $N = 2^{32} - 2^8 - \mathsf{S}$, the size of the public id range. -/
abbrev NId : Nat := 2 ^ 32 - 2 ^ 8 - Constants.Cminpublicindex

structure RunInv2 (e : PartialState) (j : Nat) (b : Accounts) (X : Implications) : Prop where
  id : X.id = j
  je : (e.accounts.get? j).isSome
  self : (X.state.accounts.get? j).isSome
  owned : ∀ s, (e.accounts.get? s).isSome → X.modified.contains s = true →
    j = s ∨ j = effectiveSupervisor e.accounts s
  sup : ∀ s, (e.accounts.get? s).isSome → effectiveSupervisor X.state.accounts s = j →
    j = s ∨ j = effectiveSupervisor e.accounts s
  gone : ∀ s, (e.accounts.get? s).isSome → X.state.accounts.get? s = none →
    j = s ∨ j = effectiveSupervisor e.accounts s
  range : SId ≤ X.nextFree ∧ X.nextFree < SId + NId
  fresh : IdRoom X.state.accounts → X.state.accounts.contains X.nextFree = false
  value : ∀ P, Covers e X.modified P →
    oldPart X.state.accounts e P + newPart X.state.accounts e + (X.xfers.map (·.amount)).sum ≤ oldPart b e P

/-! ## Effective supervisors under updates -/

theorem E_insert_same (d : Accounts) (D : Nat) (a a' : ServiceAccount) (hD : d.get? D = some a)
    (h1 : a'.supervisor = a.supervisor) (h2 : a'.supervisorCreated = a.supervisorCreated)
    (h3 : a'.created = a.created) (q : Nat) :
    effectiveSupervisor (d.insert D a') q = effectiveSupervisor d q := by
  have hg : ∀ k, ((d.insert D a').get? k).map (fun b => (b.supervisor, b.supervisorCreated, b.created)) =
      (d.get? k).map (fun b => (b.supervisor, b.supervisorCreated, b.created)) := by
    intro k
    by_cases e : k = D
    · subst e; rw [get_insert_self, hD]; simp [h1, h2, h3]
    · rw [get_insert_ne _ _ _ _ e]
  unfold effectiveSupervisor
  have hq := hg q
  cases h : d.get? q with
  | none =>
    rw [h] at hq
    cases h' : (d.insert D a').get? q with
    | none => rfl
    | some _ => rw [h'] at hq; simp at hq
  | some b =>
    rw [h] at hq
    cases h' : (d.insert D a').get? q with
    | none => rw [h'] at hq; simp at hq
    | some b' =>
      rw [h'] at hq
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hq
      obtain ⟨e1, e2, e3⟩ := hq
      dsimp only
      rw [e1, e2]
      have hs := hg b.supervisor
      cases hs1 : d.get? b.supervisor with
      | none =>
        rw [hs1] at hs
        cases hs2 : (d.insert D a').get? b.supervisor with
        | none => rfl
        | some _ => rw [hs2] at hs; simp at hs
      | some su =>
        rw [hs1] at hs
        cases hs2 : (d.insert D a').get? b.supervisor with
        | none => rw [hs2] at hs; simp at hs
        | some su' =>
          rw [hs2] at hs
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs
          dsimp only; rw [hs.2.2]

/-- Inserting a fresh key `k`: an effective supervisor `j ≠ k` of `q ≠ k` was `q`'s effective
    supervisor before, or is `q` itself. -/
theorem E_insert_new (d : Accounts) (k : Nat) (a : ServiceAccount) (q j : Nat) (hq : q ≠ k) (hj : j ≠ k)
    (h : effectiveSupervisor (d.insert k a) q = j) : effectiveSupervisor d q = j ∨ q = j := by
  unfold effectiveSupervisor at h ⊢
  rw [get_insert_ne _ _ _ _ hq] at h
  cases hb : d.get? q with
  | none => rw [hb] at h; right; exact h
  | some b =>
    rw [hb] at h
    dsimp only at h ⊢
    by_cases e : b.supervisor = k
    · rw [e, get_insert_self] at h
      dsimp only at h
      split at h
      · exact absurd h.symm hj
      · right; exact h
    · rw [get_insert_ne _ _ _ _ e] at h
      left; exact h

/-- Erasing `k`: an effective supervisor `j` of `q ≠ k` was `q`'s effective supervisor before, or is `q`. -/
theorem E_erase (d : Accounts) (k q j : Nat) (hq : q ≠ k)
    (h : effectiveSupervisor (d.erase k) q = j) : effectiveSupervisor d q = j ∨ q = j := by
  unfold effectiveSupervisor at h ⊢
  rw [get_erase_ne _ _ _ hq] at h
  cases hb : d.get? q with
  | none => rw [hb] at h; right; exact h
  | some b =>
    rw [hb] at h
    dsimp only at h ⊢
    by_cases e : b.supervisor = k
    · rw [e, get_erase_self] at h; right; exact h
    · rw [get_erase_ne _ _ _ e] at h; left; exact h

theorem E_self_of_none (d : Accounts) (q : Nat) (h : d.get? q = none) : effectiveSupervisor d q = q := by
  unfold effectiveSupervisor; rw [h]

/-! ## Generic preservation -/

theorem covers_mono {e : PartialState} {m m' : Std.ExtTreeSet Nat} {P : Nat → Bool}
    (hm : ∀ s, m.contains s = true → m'.contains s = true) (h : Covers e m' P) : Covers e m P :=
  fun s hs hc => h s hs (hm s hc)

/-- A step that keeps the id, accounts, modified set, transfers and next free id keeps the invariant. -/
theorem runInv2_same {e : PartialState} {j : Nat} {b : Accounts} {X X' : Implications}
    (h : RunInv2 e j b X) (h1 : X'.id = X.id) (h2 : X'.state.accounts = X.state.accounts)
    (h3 : X'.modified = X.modified) (h4 : X'.xfers = X.xfers) (h5 : X'.nextFree = X.nextFree) :
    RunInv2 e j b X' where
  id := h1.trans h.id
  je := h.je
  self := h2 ▸ h.self
  owned := h3 ▸ h.owned
  sup := h2 ▸ h.sup
  gone := h2 ▸ h.gone
  range := h5 ▸ h.range
  fresh := h2 ▸ h5 ▸ h.fresh
  value := h2 ▸ h3 ▸ h4 ▸ h.value

theorem contains_eq_isSome (d : Accounts) (k : Nat) : d.contains k = (d.get? k).isSome := by
  rw [Std.ExtTreeMap.get?_eq_getElem?, Std.ExtTreeMap.isSome_getElem?_eq_contains]

theorem mayModify_owned {e : PartialState} {j : Nat} {b : Accounts} {X : Implications}
    (h : RunInv2 e j b X) (D : Nat) (hm : mayModify X D = true) (hD : (e.accounts.get? D).isSome) :
    j = D ∨ j = effectiveSupervisor e.accounts D := by
  unfold mayModify at hm
  simp only [Bool.or_eq_true, beq_iff_eq] at hm
  rw [h.id] at hm
  rcases hm with hm | hm
  · left; exact hm
  · exact h.sup D hD hm.symm

/-- `putAcct` of an account `j` may modify, with the same weight, supervisor fields and creation slot. -/
theorem runInv2_putAcct {e : PartialState} {j : Nat} {b : Accounts} {X : Implications}
    (h : RunInv2 e j b X) (D : Nat) (a a' : ServiceAccount) (hD : X.state.accounts.get? D = some a)
    (hm : mayModify X D = true) (hw : weight a' = weight a) (h1 : a'.supervisor = a.supervisor)
    (h2 : a'.supervisorCreated = a.supervisorCreated) (h3 : a'.created = a.created) :
    RunInv2 e j b (putAcct X D a') where
  id := h.id
  je := h.je
  self := by
    show ((X.state.accounts.insert D a').get? j).isSome
    by_cases e' : j = D
    · subst e'; rw [get_insert_self]; rfl
    · rw [get_insert_ne _ _ _ _ e']; exact h.self
  owned := by
    intro s hs hc
    show j = s ∨ j = effectiveSupervisor e.accounts s
    have hc' : (X.modified.insert D).contains s = true := hc
    rw [Std.ExtTreeSet.contains_insert] at hc'
    simp only [Bool.or_eq_true, beq_iff_eq] at hc'
    rcases hc' with hc' | hc'
    · have : D = s := by simpa [Nat.compare_eq_eq] using hc'
      subst this; exact mayModify_owned h D hm hs
    · exact h.owned s hs hc'
  sup := by
    intro s hs hE
    show j = s ∨ j = effectiveSupervisor e.accounts s
    have : effectiveSupervisor (X.state.accounts.insert D a') s = j := hE
    rw [E_insert_same _ _ _ _ hD h1 h2 h3] at this
    exact h.sup s hs this
  gone := by
    intro s hs hn
    have hn' : (X.state.accounts.insert D a').get? s = none := hn
    by_cases e' : s = D
    · subst e'; rw [get_insert_self] at hn'; simp at hn'
    · rw [get_insert_ne _ _ _ _ e'] at hn'; exact h.gone s hs hn'
  range := h.range
  fresh := by
    intro hr
    have hsz : (X.state.accounts.insert D a').size = X.state.accounts.size := by
      rw [Std.ExtTreeMap.size_insert]
      have : X.state.accounts.contains D = true := by rw [contains_eq_isSome, hD]; rfl
      simp [this]
    have hr' : IdRoom X.state.accounts := by unfold IdRoom at hr ⊢; show _ ≤ _; rw [← hsz]; exact hr
    show (X.state.accounts.insert D a').contains X.nextFree = false
    rw [Std.ExtTreeMap.contains_insert]
    have hf := h.fresh hr'
    have hne : ¬ (compare D X.nextFree = .eq) := by
      intro c
      have := Nat.compare_eq_eq.mp c
      subst this
      rw [contains_eq_isSome, hD] at hf; simp at hf
    simp [hne, hf]
  value := by
    intro P hP
    have hP' : Covers e X.modified P := covers_mono (fun s hs => by
      show (X.modified.insert D).contains s = true
      rw [Std.ExtTreeSet.contains_insert]; simp [hs]) hP
    have := h.value P hP'
    show oldPart (X.state.accounts.insert D a') e P + newPart (X.state.accounts.insert D a') e +
      (X.xfers.map (·.amount)).sum ≤ oldPart b e P
    rw [value_insert_same _ _ _ _ _ _ hD hw]
    exact this

end Spec.Acc
