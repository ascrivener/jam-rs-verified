import Spec.JamAccumulate.Conservation.RunInv

/-! # Conservation: `eject`, `supervisor` and `transfer` keep the run invariant -/

namespace Spec.Acc

open JAM PVM AccHost

theorem contains_insert_iff (m : Std.ExtTreeSet Nat) (k s : Nat) :
    (m.insert k).contains s = true ↔ k = s ∨ m.contains s = true := by
  rw [Std.ExtTreeSet.contains_insert]
  simp only [Bool.or_eq_true, beq_iff_eq]
  constructor
  · rintro (h | h)
    · left; simpa [Nat.compare_eq_eq] using h
    · right; exact h
  · rintro (h | h)
    · left; subst h; simp
    · right; exact h

/-- A key whose `e`-membership forces `P` contributes its weight. -/
theorem cAt_of_cov (d : Accounts) (e : PartialState) (P : Nat → Bool) (k : Nat)
    (hP : (e.accounts.get? k).isSome → P k = true) : cAt d e P k = wAt d k := by
  unfold cAt
  by_cases hc : e.accounts.contains k
  · have := hP (by rw [← contains_eq_isSome]; exact hc)
    simp [hc, this]
  · simp [hc]

theorem wAt_of_get {d : Accounts} {k : Nat} {a : ServiceAccount} (h : d.get? k = some a) :
    wAt d k = weight a := by unfold wAt; rw [h]

theorem size_insert_present (d : Accounts) (k : Nat) (a : ServiceAccount) (h : (d.get? k).isSome) :
    (d.insert k a).size = d.size := by
  rw [Std.ExtTreeMap.size_insert]
  have : d.contains k = true := by rw [contains_eq_isSome]; exact h
  simp [this]

/-! ## eject -/

theorem runInv2_ejectStep {e : PartialState} {j : Nat} {b : Accounts} {X : Implications}
    (h : RunInv2 e j b X) (hroom : IdRoom X.state.accounts) (D slot : Nat) :
    RunInv2 e j b (ejectStep X D slot).2 := by
  unfold ejectStep
  cases hDa : X.state.accounts.get? D with
  | none => exact h
  | some da =>
    dsimp only
    split
    · exact h
    · rename_i hc
      have hDj : D ≠ j := fun h' => hc (Or.inl (h'.trans h.id.symm))
      have hE : effectiveSupervisor X.state.accounts D = j := by
        rw [← h.id]; exact (Classical.byContradiction fun h' => hc (Or.inr (Or.inl (fun h'' => h' h''.symm))))
      obtain ⟨sa, hsa⟩ := Option.isSome_iff_exists.mp h.self
      have hself : X.self = sa := by
        rw [self_eq, h.id, Std.ExtTreeMap.getD_eq_getD_getElem?, ← Std.ExtTreeMap.get?_eq_getElem?, hsa]; rfl
      rw [hself, h.id]
      have hd1j : (X.state.accounts.erase D).get? j = some sa := by
        rw [get_erase_ne _ _ _ (Ne.symm hDj)]; exact hsa
      have hEq := E_insert_same (X.state.accounts.erase D) j sa
        { sa with balance := sa.balance + da.balance + da.supervisorBalance } hd1j rfl rfl rfl
      refine { id := rfl, je := h.je, self := ?_, owned := ?_, sup := ?_, gone := ?_, range := h.range,
               fresh := ?_, value := ?_ }
      · show (((X.state.accounts.erase D).insert j _).get? j).isSome
        rw [get_insert_self]; rfl
      · intro s hs hm
        have hm' : ((X.modified.insert D).insert j).contains s = true := hm
        rw [contains_insert_iff, contains_insert_iff] at hm'
        rcases hm' with hm' | hm' | hm'
        · left; exact hm'
        · subst hm'; exact h.sup _ hs hE
        · exact h.owned s hs hm'
      · intro s hs hS
        have hS' : effectiveSupervisor ((X.state.accounts.erase D).insert j _) s = j := hS
        rw [hEq] at hS'
        by_cases hsD : s = D
        · subst hsD; rw [E_self_of_none _ _ (get_erase_self _ _)] at hS'; left; exact hS'.symm
        · rcases E_erase _ _ _ _ hsD hS' with h1 | h1
          · exact h.sup s hs h1
          · left; exact h1.symm
      · intro s hs hn
        have hn' : ((X.state.accounts.erase D).insert j _).get? s = none := hn
        by_cases hsD : s = D
        · subst hsD; exact h.sup _ hs hE
        · by_cases hsj : s = j
          · subst hsj; rw [get_insert_self] at hn'; simp at hn'
          · rw [get_insert_ne _ _ _ _ hsj, get_erase_ne _ _ _ hsD] at hn'
            exact h.gone s hs hn'
      · intro _
        show ((X.state.accounts.erase D).insert j _).contains X.nextFree = false
        have hf := h.fresh hroom
        have hnj : X.nextFree ≠ j := by
          intro c; rw [c, contains_eq_isSome, hsa] at hf; simp at hf
        rw [contains_eq_isSome, get_insert_ne _ _ _ _ hnj]
        by_cases hnD : X.nextFree = D
        · rw [hnD, get_erase_self]; rfl
        · rw [get_erase_ne _ _ _ hnD, ← contains_eq_isSome]; exact hf
      · intro P hP
        have hPj : P j = true := hP j h.je ((contains_insert_iff _ _ _).mpr (Or.inl rfl))
        have hPD : (e.accounts.get? D).isSome → P D = true := fun hs =>
          hP D hs ((contains_insert_iff _ _ _).mpr (Or.inr ((contains_insert_iff _ _ _).mpr (Or.inl rfl))))
        have hP' : Covers e X.modified P := covers_mono (fun s hs =>
          (contains_insert_iff _ _ _).mpr (Or.inr ((contains_insert_iff _ _ _).mpr (Or.inr hs)))) hP
        have hv := h.value P hP'
        have u1 := value_update X.state.accounts (X.state.accounts.erase D) e P D
          (fun q hq => get_erase_ne _ D q hq)
        have u2 := value_update (X.state.accounts.erase D)
          ((X.state.accounts.erase D).insert j { sa with balance := sa.balance + da.balance + da.supervisorBalance })
          e P j (fun q hq => get_insert_ne _ j q _ hq)
        rw [cAt_of_cov _ _ _ _ hPD, cAt_of_cov _ _ _ _ hPD] at u1
        rw [cAt_of_cov _ _ _ _ (fun _ => hPj), cAt_of_cov _ _ _ _ (fun _ => hPj)] at u2
        rw [wAt_of_get hDa, show wAt (X.state.accounts.erase D) D = 0 by unfold wAt; rw [get_erase_self]] at u1
        rw [wAt_of_get hd1j, wAt_insert_self] at u2
        have w5 : weight { sa with balance := sa.balance + da.balance + da.supervisorBalance } =
            weight sa + weight da := by unfold weight; dsimp only; omega
        show oldPart ((X.state.accounts.erase D).insert j _) e P +
          newPart ((X.state.accounts.erase D).insert j _) e + (X.xfers.map (·.amount)).sum ≤ oldPart b e P
        omega

/-! ## supervisor -/

/-- Replacing `D`'s account by one with the same creation slot keeps every other account's
    effective supervisor. -/
theorem E_insert_created (d : Accounts) (D : Nat) (a a' : ServiceAccount) (hD : d.get? D = some a)
    (h3 : a'.created = a.created) (q : Nat) (hq : q ≠ D) :
    effectiveSupervisor (d.insert D a') q = effectiveSupervisor d q := by
  unfold effectiveSupervisor
  rw [get_insert_ne _ _ _ _ hq]
  cases hb : d.get? q with
  | none => rfl
  | some b =>
    dsimp only
    by_cases hs : b.supervisor = D
    · rw [hs, get_insert_self, hD]; dsimp only; rw [h3]
    · rw [get_insert_ne _ _ _ _ hs]

theorem runInv2_supervisorStep {e : PartialState} {j : Nat} {b : Accounts} {X : Implications}
    (h : RunInv2 e j b X) (D U : Nat) : RunInv2 e j b (supervisorStep X D U).2 := by
  unfold supervisorStep
  cases hDa : X.state.accounts.get? D with
  | none => exact h
  | some a =>
    cases hU : X.state.accounts.get? U with
    | none => exact h
    | some ua =>
      dsimp only
      split
      · exact h
      · rename_i hc
        have hE : effectiveSupervisor X.state.accounts D = j := by
          rw [← h.id]; exact (Classical.not_not.mp hc).symm
        refine { id := h.id, je := h.je, self := ?_, owned := ?_, sup := ?_, gone := ?_, range := h.range,
                 fresh := ?_, value := ?_ }
        · show ((X.state.accounts.insert D _).get? j).isSome
          by_cases e' : j = D
          · subst e'; rw [get_insert_self]; rfl
          · rw [get_insert_ne _ _ _ _ e']; exact h.self
        · intro s hs hc
          have hc' : (X.modified.insert D).contains s = true := hc
          rw [contains_insert_iff] at hc'
          rcases hc' with hc' | hc'
          · subst hc'; exact h.sup _ hs hE
          · exact h.owned s hs hc'
        · intro s hs hS
          by_cases hsD : s = D
          · subst hsD; exact h.sup _ hs hE
          · have hS' : effectiveSupervisor (X.state.accounts.insert D _) s = j := hS
            rw [E_insert_created _ _ a { a with supervisor := U, supervisorCreated := ua.created } hDa rfl s hsD] at hS'
            exact h.sup s hs hS'
        · intro s hs hn
          have hn' : (X.state.accounts.insert D _).get? s = none := hn
          by_cases e' : s = D
          · subst e'; rw [get_insert_self] at hn'; simp at hn'
          · rw [get_insert_ne _ _ _ _ e'] at hn'; exact h.gone s hs hn'
        · intro hr
          have hsz := size_insert_present X.state.accounts D
            { a with supervisor := U, supervisorCreated := ua.created } (by rw [hDa]; rfl)
          have hr' : IdRoom X.state.accounts := by
            unfold IdRoom at hr ⊢; show _ ≤ _; rw [← hsz]; exact hr
          show (X.state.accounts.insert D _).contains X.nextFree = false
          have hf := h.fresh hr'
          have hne : X.nextFree ≠ D := by
            intro c; rw [c, contains_eq_isSome, hDa] at hf; simp at hf
          rw [contains_eq_isSome, get_insert_ne _ _ _ _ hne, ← contains_eq_isSome]; exact hf
        · intro P hP
          have hP' : Covers e X.modified P := covers_mono (fun s hs =>
            (contains_insert_iff _ _ _).mpr (Or.inr hs)) hP
          have := h.value P hP'
          show oldPart (X.state.accounts.insert D _) e P + newPart (X.state.accounts.insert D _) e +
            (X.xfers.map (·.amount)).sum ≤ oldPart b e P
          rw [value_insert_same _ _ _ _ a { a with supervisor := U, supervisorCreated := ua.created } hDa rfl]
          exact this

/-! ## transfer -/

/-- A committed transfer passed the permission checks $p_s$ and $p_d$. -/
theorem transferCode_perm {X : Implications} {src dst mode amount l o : Nat} {d' : Accounts}
    (hT : transferCode X src dst mode amount l o = .ok d') :
    transferPs X src mode = true ∧ transferPd X src dst mode o = true := by
  rw [transferCode_eq] at hT
  split at hT
  · split at hT
    · simp at hT
    · rename_i hc
      revert hc
      cases transferPs X src mode <;> cases transferPd X src dst mode o <;> simp
  · simp at hT

/-- A committed transfer keeps every effective supervisor. -/
theorem E_transferAccts (d : Accounts) (src dst mode amount o : Nat) (A : ServiceAccount)
    (hA : d.get? src = some A) (q : Nat) :
    effectiveSupervisor (transferAccts d src dst mode amount o A) q = effectiveSupervisor d q := by
  unfold transferAccts
  rw [transferCredit_eq]
  have h1 := E_insert_same d src A (debitAcct A mode amount) hA (by unfold debitAcct; split <;> rfl)
    (by unfold debitAcct; split <;> rfl) (by unfold debitAcct; split <;> rfl)
  split
  · exact h1 q
  · split
    · rename_i da hda
      rw [E_insert_same _ dst da (creditAcct da mode amount) hda (by unfold creditAcct; split <;> rfl)
        (by unfold creditAcct; split <;> rfl) (by unfold creditAcct; split <;> rfl)]
      exact h1 q
    · exact h1 q

theorem runInv2_transfer {e : PartialState} {j : Nat} {b : Accounts} {X : Implications}
    (h : RunInv2 e j b X) {src dst mode amount l o : Nat} {d' : Accounts}
    (hT : transferCode X src dst mode amount l o = .ok d') (memo : List UInt8) :
    RunInv2 e j b
      { X with
        state := { X.state with accounts := d' }
        xfers := X.xfers ++ (if o = 0 then [] else
          [{ source := src, dest := dst, destSupervisor := mode = 2 ∨ mode = 3, amount := amount,
             memo := ⟨memo.toArray⟩, gas := l }])
        modified := (if o = 0 then [src, dst] else [src]).foldl (fun s i => s.insert i) X.modified } := by
  have ⟨hPs, hPd⟩ := transferCode_perm hT
  obtain ⟨A, Dd, hA, hD, hok, rfl⟩ := transferCode_ok _ _ _ _ _ _ _ _ hT
  have hms : mayModify X src = true := by
    unfold transferPs at hPs; unfold mayModify
    split at hPs
    · exact hPs
    · rw [hPs, Bool.or_true]
  have hmd : o = 0 → mayModify X dst = true := by
    intro ho; unfold transferPd at hPd; simp only [ho, ne_eq, not_true_eq_false, decide_false,
      Bool.false_or, Bool.and_eq_true] at hPd
    exact hPd.1
  have hmod : ∀ s, ((if o = 0 then [src, dst] else [src]).foldl (fun s i => s.insert i) X.modified).contains s
      = true ↔ s = src ∨ (o = 0 ∧ s = dst) ∨ X.modified.contains s = true := by
    intro s
    by_cases ho : o = 0
    · simp only [ho, ↓reduceIte, List.foldl, contains_insert_iff]
      constructor
      · rintro (h1 | h1 | h1)
        · exact Or.inr (Or.inl ⟨trivial, h1.symm⟩)
        · exact Or.inl h1.symm
        · exact Or.inr (Or.inr h1)
      · rintro (h1 | ⟨_, h1⟩ | h1)
        · exact Or.inr (Or.inl h1.symm)
        · exact Or.inl h1.symm
        · exact Or.inr (Or.inr h1)
    · simp only [ho, ↓reduceIte, List.foldl, contains_insert_iff, false_and, false_or]
      constructor
      · rintro (h1 | h1)
        · exact Or.inl h1.symm
        · exact Or.inr h1
      · rintro (h1 | h1)
        · exact Or.inl h1.symm
        · exact Or.inr h1
  have hsum : ∀ T : DeferredTransfer, T.amount = amount →
      ((X.xfers ++ (if o = 0 then [] else [T])).map (·.amount)).sum =
      (X.xfers.map (·.amount)).sum + (if o = 0 then 0 else amount) := by
    intro T hT'
    by_cases ho : o = 0 <;> simp [ho, hT']
  have hEq := E_transferAccts X.state.accounts src dst mode amount o A hA
  have hcont := transferAccts_contains X.state.accounts src dst mode amount o A hA
  -- the accounts after the debit, and the destination's account there
  have hd1s : (X.state.accounts.insert src (debitAcct A mode amount)).get? src = some (debitAcct A mode amount) :=
    get_insert_self _ _ _
  obtain ⟨da, hda⟩ : ∃ da, (X.state.accounts.insert src (debitAcct A mode amount)).get? dst = some da := by
    by_cases hsd : dst = src
    · rw [hsd]; exact ⟨_, hd1s⟩
    · rw [get_insert_ne _ _ _ _ hsd]; exact ⟨_, hD⟩
  have hTA : transferAccts X.state.accounts src dst mode amount o A =
      if o = 0 then (X.state.accounts.insert src (debitAcct A mode amount)).insert dst (creditAcct da mode amount)
      else X.state.accounts.insert src (debitAcct A mode amount) := by
    unfold transferAccts; rw [transferCredit_eq]
    by_cases ho : o = 0
    · simp only [ho, ne_eq, not_true_eq_false, ↓reduceIte, hda]
    · simp only [ho, ne_eq, not_false_eq_true, ↓reduceIte]
  have hget : ∀ s, ((transferAccts X.state.accounts src dst mode amount o A).get? s).isSome =
      (X.state.accounts.get? s).isSome := fun s => by
    rw [← contains_eq_isSome, ← contains_eq_isSome, hcont]
  refine { id := h.id, je := h.je, self := ?_, owned := ?_, sup := ?_, gone := ?_, range := h.range,
           fresh := ?_, value := ?_ }
  · show ((transferAccts X.state.accounts src dst mode amount o A).get? j).isSome
    rw [hget]; exact h.self
  · intro s hs hm
    rcases (hmod s).mp hm with h1 | ⟨ho, h1⟩ | h1
    · subst h1; exact mayModify_owned h _ hms hs
    · subst h1; exact mayModify_owned h _ (hmd ho) hs
    · exact h.owned s hs h1
  · intro s hs hS
    have hS' : effectiveSupervisor (transferAccts X.state.accounts src dst mode amount o A) s = j := hS
    rw [hEq] at hS'
    exact h.sup s hs hS'
  · intro s hs hn
    have hn' : (transferAccts X.state.accounts src dst mode amount o A).get? s = none := hn
    have := hget s
    rw [hn'] at this
    apply h.gone s hs
    cases hq : X.state.accounts.get? s with
    | none => rfl
    | some _ => rw [hq] at this; simp at this
  · intro hr
    have hsz : (transferAccts X.state.accounts src dst mode amount o A).size = X.state.accounts.size := by
      have h1 := size_insert_present X.state.accounts src (debitAcct A mode amount) (by rw [hA]; rfl)
      rw [hTA]
      by_cases ho : o = 0
      · simp only [ho, ↓reduceIte]
        rw [size_insert_present _ _ _ (by rw [hda]; rfl), h1]
      · simp only [ho, ↓reduceIte]; exact h1
    have hr' : IdRoom X.state.accounts := by
      unfold IdRoom at hr ⊢; show _ ≤ _; rw [← hsz]; exact hr
    show (transferAccts X.state.accounts src dst mode amount o A).contains X.nextFree = false
    rw [hcont]; exact h.fresh hr'
  · intro P hP
    have hPs' : (e.accounts.get? src).isSome → P src = true := fun hs => hP src hs ((hmod src).mpr (Or.inl rfl))
    have hP' : Covers e X.modified P := covers_mono (fun s hs => (hmod s).mpr (Or.inr (Or.inr hs))) hP
    have hv := h.value P hP'
    have u1 := value_update X.state.accounts (X.state.accounts.insert src (debitAcct A mode amount)) e P src
      (fun q hq => get_insert_ne _ src q _ hq)
    rw [cAt_of_cov _ _ _ _ hPs', cAt_of_cov _ _ _ _ hPs', wAt_of_get hA, wAt_insert_self] at u1
    have wd := weight_debit A mode amount hok
    show oldPart (transferAccts X.state.accounts src dst mode amount o A) e P +
      newPart (transferAccts X.state.accounts src dst mode amount o A) e +
      ((X.xfers ++ _).map (·.amount)).sum ≤ oldPart b e P
    rw [hsum _ rfl, hTA]
    by_cases ho : o = 0
    · simp only [ho, ↓reduceIte, Nat.add_zero]
      have hPd' : (e.accounts.get? dst).isSome → P dst = true := fun hs =>
        hP dst hs ((hmod dst).mpr (Or.inr (Or.inl ⟨ho, rfl⟩)))
      have u2 := value_update (X.state.accounts.insert src (debitAcct A mode amount))
        ((X.state.accounts.insert src (debitAcct A mode amount)).insert dst (creditAcct da mode amount)) e P dst
        (fun q hq => get_insert_ne _ dst q _ hq)
      rw [cAt_of_cov _ _ _ _ hPd', cAt_of_cov _ _ _ _ hPd', wAt_of_get hda, wAt_insert_self,
        weight_credit] at u2
      omega
    · simp only [ho, ↓reduceIte]
      omega

end Spec.Acc
