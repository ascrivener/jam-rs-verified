import Spec.JamAccumulate.Conservation.RunHost
import Spec.JamAccumulate.Conservation.RunNew
import Spec.JamAccumulate.Conservation.RunEject

/-! # Conservation: every host call marks the accounts it changes as modified

`dispatch_changed_modified`: every accumulate host call marks each account it changes in $x$'s
modified set, unless the account is new (absent before the call). `new` needs its next free id to be
free at the call (`hfresh`): otherwise its fallback id `X.nextFree` may name an existing account,
which it would overwrite without marking it. `dispatch_debit_modified`: in particular, a host call
that lowers an existing account's weight marks it. -/

namespace Spec.Acc

open JAM PVM AccHost

/-- Every account `X'` changes relative to `X` is new or in `X'`'s modified set. -/
def ChMod (X X' : Implications) : Prop :=
  ∀ k, X'.state.accounts.get? k ≠ X.state.accounts.get? k →
    X.state.accounts.get? k = none ∨ X'.modified.contains k = true

theorem chMod_refl (X : Implications) : ChMod X X := fun _ hk => absurd rfl hk

theorem chMod_of_acc {X X' : Implications} (h : X'.state.accounts = X.state.accounts) : ChMod X X' :=
  fun _ hk => absurd (by rw [h]) hk

theorem chMod_putAcct (X : Implications) (D : Nat) (a : ServiceAccount) : ChMod X (putAcct X D a) := by
  intro k hk
  right
  by_cases e : k = D
  · subst e
    show (X.modified.insert k).contains k = true
    exact (contains_insert_iff _ _ _).mpr (Or.inl rfl)
  · exact absurd (get_insert_ne _ _ _ _ e) hk

/-! ## The steps -/

theorem chMod_writeStep (X : Implications) (D : Nat) (k v : List UInt8) : ChMod X (writeStep X D k v).2 := by
  unfold writeStep
  cases X.state.accounts.get? D with
  | none => exact chMod_refl X
  | some a =>
    dsimp only
    split
    · exact chMod_refl X
    · split
      · exact chMod_refl X
      · exact chMod_putAcct _ _ _

theorem chMod_solicitStep (X : Implications) (D : Nat) (hh : List UInt8) (z slot : Nat) :
    ChMod X (solicitStep X D hh z slot).2 := by
  unfold solicitStep
  cases X.state.accounts.get? D with
  | none => exact chMod_refl X
  | some a =>
    dsimp only
    split
    · exact chMod_refl X
    · split
      · exact chMod_refl X
      · split
        · exact chMod_refl X
        · exact chMod_putAcct _ _ _

theorem chMod_forgetStep (X : Implications) (D : Nat) (hh : List UInt8) (z slot period : Nat) :
    ChMod X (forgetStep X D hh z slot period).2 := by
  unfold forgetStep
  cases X.state.accounts.get? D with
  | none => exact chMod_refl X
  | some a =>
    dsimp only
    split
    · split
      · exact chMod_refl X
      · exact chMod_putAcct _ _ _
    · exact chMod_refl X

theorem chMod_upgradeStep (X : Implications) (D : Nat) (hh : List UInt8) (g m : Nat) :
    ChMod X (upgradeStep X D hh g m).2 := by
  unfold upgradeStep
  cases X.state.accounts.get? D with
  | none => exact chMod_refl X
  | some a =>
    dsimp only
    split
    · exact chMod_refl X
    · exact chMod_putAcct _ _ _

theorem chMod_supervisorStep (X : Implications) (D U : Nat) : ChMod X (supervisorStep X D U).2 := by
  unfold supervisorStep
  split
  · split
    · exact chMod_refl X
    · exact chMod_putAcct _ _ _
  · exact chMod_refl X

theorem chMod_blessStep (X : Implications) (C mw vw rw o n : Nat) (as : List Nat) (zs : List (Nat × Nat)) :
    ChMod X (blessStep X C mw vw rw o n as zs).2 := by
  unfold blessStep; dsimp only
  repeat' split
  all_goals exact chMod_refl X

theorem chMod_provideStep (X : Implications) (S : Nat) (i : List UInt8) (z : Nat) :
    ChMod X (provideStep X S i z).2 := by
  unfold provideStep
  repeat' split
  all_goals exact chMod_refl X

theorem chMod_ejectStep (X : Implications) (D slot : Nat) : ChMod X (ejectStep X D slot).2 := by
  unfold ejectStep
  cases X.state.accounts.get? D with
  | none => exact chMod_refl X
  | some da =>
    dsimp only
    split
    · exact chMod_refl X
    · intro k hk
      right
      show ((X.modified.insert D).insert X.id).contains k = true
      rw [contains_insert_iff, contains_insert_iff]
      by_cases e1 : k = X.id
      · exact Or.inl e1.symm
      · by_cases e2 : k = D
        · exact Or.inr (Or.inl e2.symm)
        · refine absurd ?_ hk
          show ((X.state.accounts.erase D).insert X.id _).get? k = _
          rw [get_insert_ne _ _ _ _ e1, get_erase_ne _ _ _ e2]

/-- `new`'s committing step: the payer `s` is put, the new account goes to an absent id `i'`. -/
theorem chMod_newCommit (X : Implications) (s i' iStar : Nat) (a sa' : ServiceAccount)
    (hi' : X.state.accounts.get? i' = none) :
    ChMod X (putAcct { X with state := { X.state with accounts := X.state.accounts.insert i' a }, nextFree := iStar }
      s sa') := by
  intro k hk
  by_cases e1 : k = s
  · subst e1; right
    show (X.modified.insert k).contains k = true
    exact (contains_insert_iff _ _ _).mpr (Or.inl rfl)
  · by_cases e2 : k = i'
    · subst e2; left; exact hi'
    · refine absurd ?_ hk
      show ((X.state.accounts.insert i' a).insert s sa').get? k = _
      rw [get_insert_ne _ _ _ _ e1, get_insert_ne _ _ _ _ e2]

theorem none_of_contains_false {d : Accounts} {k : Nat} (h : d.contains k = false) : d.get? k = none := by
  cases hh : d.get? k with
  | none => rfl
  | some _ => rw [contains_eq_isSome, hh] at h; simp at h

theorem chMod_newStep (X : Implications) (hfresh : X.state.accounts.contains X.nextFree = false)
    (slot s i mode : Nat) (bs : List UInt8) : ChMod X (newStep X slot s i mode bs).2 := by
  unfold newStep
  dsimp only
  by_cases hreg : X.id = X.state.registrar ∧ i < 65536
  · have hrE : (X.id = X.state.registrar ∧ i < 65536) = True := propext ⟨fun _ => trivial, fun _ => hreg⟩
    simp only [hrE, ite_true]
    repeat' split
    all_goals first
      | exact chMod_refl X
      | (refine chMod_newCommit X s _ _ _ _ ?_
         cases hc : X.state.accounts.contains i
         · exact none_of_contains_false hc
         · rename_i hfull _
           exact absurd ⟨hreg.1, hreg.2, hc⟩ hfull)
  · have hrE : (X.id = X.state.registrar ∧ i < 65536) = False := propext ⟨fun x => hreg x, False.elim⟩
    simp only [hrE, ite_false]
    repeat' split
    all_goals first
      | exact chMod_refl X
      | exact chMod_newCommit X s _ _ _ _ (none_of_contains_false hfresh)

/-- A committed transfer changes only the source and, for an immediate transfer, the destination. -/
theorem transferAccts_get_ne (d : Accounts) (src dst mode amount o : Nat) (A : ServiceAccount) (k : Nat)
    (hs : k ≠ src) (hd : o = 0 → k ≠ dst) : (transferAccts d src dst mode amount o A).get? k = d.get? k := by
  unfold transferAccts
  rw [transferCredit_eq]
  by_cases ho : o = 0
  · simp only [ho, ne_eq, not_true_eq_false, ↓reduceIte]
    split
    · rw [get_insert_ne _ _ _ _ (hd ho), get_insert_ne _ _ _ _ hs]
    · rw [get_insert_ne _ _ _ _ hs]
  · simp only [ho, ne_eq, not_false_eq_true, ↓reduceIte]
    rw [get_insert_ne _ _ _ _ hs]

theorem chMod_transferCommit (X : Implications) {src dst mode amount l o : Nat} {d' : Accounts}
    (hT : transferCode X src dst mode amount l o = .ok d') (t : List DeferredTransfer) :
    ChMod X
      { X with
        state := { X.state with accounts := d' }
        xfers := X.xfers ++ t
        modified := (if o = 0 then [src, dst] else [src]).foldl (fun s i => s.insert i) X.modified } := by
  obtain ⟨A, Dd, _, _, _, rfl⟩ := transferCode_ok _ _ _ _ _ _ _ _ hT
  intro k hk
  right
  show ((if o = 0 then [src, dst] else [src]).foldl (fun s i => s.insert i) X.modified).contains k = true
  by_cases e1 : k = src
  · by_cases ho : o = 0
    · simp only [ho, ↓reduceIte, List.foldl, contains_insert_iff]; exact Or.inr (Or.inl e1.symm)
    · simp only [ho, ↓reduceIte, List.foldl, contains_insert_iff]; exact Or.inl e1.symm
  · by_cases e2 : o = 0 ∧ k = dst
    · simp only [e2.1, ↓reduceIte, List.foldl, contains_insert_iff]; exact Or.inl e2.2.symm
    · exact absurd (transferAccts_get_ne _ _ _ _ _ _ _ _ e1 (fun ho hk' => e2 ⟨ho, hk'⟩)) hk

/-! ## The host calls -/

theorem chMod_write (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) : ChMod c.1 (write gas ω μ c).ctx.1 := by
  rw [write_eq]; unfold charged
  split
  · exact chMod_refl _
  · dsimp only
    split
    · exact chMod_refl _
    · exact chMod_writeStep _ _ _ _

theorem chMod_checkpoint (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) :
    ChMod c.1 (checkpoint gas ω μ c).ctx.1 := by
  rw [checkpoint_eq]; unfold charged
  split <;> exact chMod_refl _

theorem chMod_yield (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) : ChMod c.1 (yield gas ω μ c).ctx.1 := by
  rw [yield_eq]; unfold charged
  split
  · exact chMod_refl _
  · dsimp only
    split
    · exact chMod_refl _
    · exact chMod_of_acc rfl

theorem chMod_designate (env : AccEnv) (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) :
    ChMod c.1 (designate env gas ω μ c).ctx.1 := by
  rw [designate_eq]; unfold charged
  split
  · exact chMod_refl _
  · dsimp only
    split
    · exact chMod_refl _
    · split
      · exact chMod_refl _
      · exact chMod_of_acc rfl

theorem chMod_assign (env : AccEnv) (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) :
    ChMod c.1 (assign env gas ω μ c).ctx.1 := by
  rw [assign_eq]; unfold charged
  split
  · exact chMod_refl _
  · dsimp only
    split
    · exact chMod_refl _
    · split
      · exact chMod_refl _
      · split
        · exact chMod_refl _
        · split
          · exact chMod_refl _
          · exact chMod_of_acc rfl

theorem chMod_bless (env : AccEnv) (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) :
    ChMod c.1 (bless env gas ω μ c).ctx.1 := by
  rw [bless_eq]; unfold charged
  split
  · exact chMod_refl _
  · dsimp only
    split
    · exact chMod_blessStep _ _ _ _ _ _ _ _ _
    · exact chMod_refl _

theorem chMod_upgrade (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) :
    ChMod c.1 (upgrade gas ω μ c).ctx.1 := by
  rw [upgrade_eq]; unfold charged
  split
  · exact chMod_refl _
  · cases readMem μ (reg ω 8) 32 with
    | none => exact chMod_refl _
    | some hh => exact chMod_upgradeStep _ _ _ _ _

theorem chMod_query (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) : ChMod c.1 (query gas ω μ c).ctx.1 := by
  rw [query_eq]; unfold charged
  split
  · exact chMod_refl _
  · dsimp only
    split
    · exact chMod_refl _
    · cases readMem μ (reg ω 8) 32 with
      | none => exact chMod_refl _
      | some hh =>
        dsimp only
        cases namedAccount c.1.self c.1.state.accounts (reg ω 7) with
        | none => exact chMod_refl _
        | some _ => exact chMod_refl _

theorem chMod_solicit (env : AccEnv) (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) :
    ChMod c.1 (solicit env gas ω μ c).ctx.1 := by
  rw [solicit_eq]; unfold charged
  split
  · exact chMod_refl _
  · dsimp only
    split
    · exact chMod_refl _
    · cases readMem μ (reg ω 8) 32 with
      | none => exact chMod_refl _
      | some hh => exact chMod_solicitStep _ _ _ _ _

theorem chMod_forget (env : AccEnv) (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) :
    ChMod c.1 (forget env gas ω μ c).ctx.1 := by
  rw [forget_eq]; unfold charged
  split
  · exact chMod_refl _
  · dsimp only
    split
    · exact chMod_refl _
    · cases readMem μ (reg ω 8) 32 with
      | none => exact chMod_refl _
      | some hh => exact chMod_forgetStep _ _ _ _ _ _

theorem chMod_provide (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) :
    ChMod c.1 (provide gas ω μ c).ctx.1 := by
  rw [provide_eq]; unfold charged
  split
  · exact chMod_refl _
  · dsimp only
    split
    · exact chMod_refl _
    · cases readMem μ (reg ω 8) (reg ω 9) with
      | none => exact chMod_refl _
      | some i => exact chMod_provideStep _ _ i _

theorem chMod_supervisor (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) :
    ChMod c.1 (supervisor gas ω μ c).ctx.1 := by
  rw [supervisor_eq]; unfold charged
  split
  · exact chMod_refl _
  · exact chMod_supervisorStep _ _ _

theorem chMod_new (env : AccEnv) (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx)
    (hfresh : c.1.state.accounts.contains c.1.nextFree = false) : ChMod c.1 (new env gas ω μ c).ctx.1 := by
  rw [new_eq]; unfold charged
  split
  · exact chMod_refl _
  · cases readMem μ (reg ω 10) 60 with
    | none => exact chMod_refl _
    | some bs => exact chMod_newStep _ hfresh _ _ _ _ bs

theorem chMod_eject (env : AccEnv) (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) :
    ChMod c.1 (eject env gas ω μ c).ctx.1 := by
  rw [eject_eq]; unfold charged
  split
  · exact chMod_refl _
  · exact chMod_ejectStep _ _ _

theorem chMod_transfer (env : AccEnv) (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) :
    ChMod c.1 (transfer env gas ω μ c).ctx.1 := by
  rw [transfer_eq]
  dsimp only
  generalize (if reg ω 12 = 0 then some [] else readMem μ (reg ω 12) env.params.memoSize) = mo
  cases mo with
  | none =>
    unfold charged
    by_cases hg : gas < 575 <;> simp only [hg, ↓reduceIte, AccHost.panic] <;> exact chMod_refl _
  | some memo =>
    dsimp only
    cases hT : transferCode c.1 (tgt (reg ω 7) c.1.id) (tgt (reg ω 8) c.1.id) (reg ω 9) (reg ω 10)
        (reg ω 11) (reg ω 12) with
    | error e' =>
      dsimp only; unfold charged
      by_cases hg : gas < 575 <;> simp only [hg, ↓reduceIte, r7] <;> exact chMod_refl _
    | ok d' =>
      dsimp only; unfold charged
      by_cases hg : gas < 575 + if reg ω 12 = 0 then 0 else reg ω 11
      · simp only [hg, ↓reduceIte]; exact chMod_refl _
      · simp only [hg, ↓reduceIte, r7, updX]
        exact chMod_transferCommit c.1 hT _

theorem chMod_dispatch (env : AccEnv) (n gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx)
    (hfresh : c.1.state.accounts.contains c.1.nextFree = false) : ChMod c.1 (dispatch env n gas ω μ c).ctx.1 := by
  unfold dispatch
  split
  · rw [hostGas_ctx]; exact chMod_refl _
  · rw [hostGrowHeap_ctx]; exact chMod_refl _
  · rw [hostFetch_ctx]; exact chMod_refl _
  · rw [hostLookup_ctx]; exact chMod_refl _
  · rw [hostRead_ctx]; exact chMod_refl _
  · exact chMod_write gas ω μ c
  · rw [hostInfo_ctx]; exact chMod_refl _
  · exact chMod_bless env gas ω μ c
  · exact chMod_assign env gas ω μ c
  · exact chMod_designate env gas ω μ c
  · exact chMod_checkpoint gas ω μ c
  · exact chMod_new env gas ω μ c hfresh
  · exact chMod_upgrade gas ω μ c
  · exact chMod_transfer env gas ω μ c
  · exact chMod_eject env gas ω μ c
  · exact chMod_query gas ω μ c
  · exact chMod_solicit env gas ω μ c
  · exact chMod_forget env gas ω μ c
  · exact chMod_yield gas ω μ c
  · exact chMod_provide gas ω μ c
  · exact chMod_supervisor gas ω μ c
  · split <;> exact chMod_refl _

/-! ## The results -/

/-- Every host call marks each account it changes, unless the account is new, in $x$'s modified set
    (given `hfresh`, that $x$'s next free id is not an account, which `new` relies on: it inserts there
    without marking the id modified). `hfresh` is discharged by `RunInv2.fresh` under `IdRoom`, which
    excludes the case GP leaves undefined (id range full; findings F8). -/
theorem dispatch_changed_modified (env : AccEnv) (n gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) (k : Nat)
    (hfresh : c.1.state.accounts.contains c.1.nextFree = false)
    (hk : (dispatch env n gas ω μ c).ctx.1.state.accounts.get? k ≠ c.1.state.accounts.get? k) :
    c.1.state.accounts.get? k = none ∨ (dispatch env n gas ω μ c).ctx.1.modified.contains k = true :=
  chMod_dispatch env n gas ω μ c hfresh k hk

/-- In particular a host call that lowers an existing account's balance or supervisor balance marks it
    modified (the fact conservation's merge relies on through `discardIfBoth`). `hfresh` as in
    `dispatch_changed_modified`: discharged by `RunInv2.fresh` under `IdRoom` (findings F8). -/
theorem dispatch_debit_modified (env : AccEnv) (n gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) (k : Nat)
    (hfresh : c.1.state.accounts.contains c.1.nextFree = false)
    (a a' : ServiceAccount) (ha : c.1.state.accounts.get? k = some a)
    (ha' : (dispatch env n gas ω μ c).ctx.1.state.accounts.get? k = some a') (hlt : weight a' < weight a) :
    (dispatch env n gas ω μ c).ctx.1.modified.contains k = true := by
  have hne : (dispatch env n gas ω μ c).ctx.1.state.accounts.get? k ≠ c.1.state.accounts.get? k := by
    rw [ha, ha']; intro h; cases h; exact Nat.lt_irrefl _ hlt
  rcases dispatch_changed_modified env n gas ω μ c k hfresh hne with h | h
  · rw [ha] at h; cases h
  · exact h

end Spec.Acc
