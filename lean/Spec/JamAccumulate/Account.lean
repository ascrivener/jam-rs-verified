import Spec.JamAccumulate.Privileged
import Spec.JamAccumulate.Balance

/-! # Characterisations of jam-lean's account host functions (GP v0.8.1 Appendix B)

`upgrade`, `supervisor`, `new` and `eject`, restated so the refinement proofs in
`Refines/JamAccumulate/Account.lean` never unfold jam-lean's definitions. -/

namespace Spec.Acc

open JAM PVM AccHost

theorem acct_consts : Constants.CgasU = 1028 ∧ Constants.CgasV = 1000 ∧ Constants.CgasN = 3855 ∧
    Constants.CgasJ = 458 ∧ Constants.Cminpublicindex = 65536 := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem CASH_eq : Result.CASH = 2 ^ 64 - 7 := rfl

/-- `upgrade`'s outcome on $x$ for a service $d$ and the hash $h$, once the read succeeds. -/
def upgradeStep (X : Implications) (D : Nat) (h : List UInt8) (g m : Nat) : Nat × Implications :=
  match X.state.accounts.get? D with
  | none => (Result.WHO, X)
  | some a =>
    if !mayModify X D then (Result.HUH, X)
    else (Result.OK, putAcct X D { a with codeHash := h, minAccGas := g, minMemoGas := m })

/-- $\Omega_U$, `upgrade`. -/
theorem upgrade_eq (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) :
    upgrade gas ω μ c =
      charged 1028 gas ω μ c fun out =>
        match readMem μ (reg ω 8) 32 with
        | none => panic out
        | some h =>
          let s := upgradeStep c.1 (tgt (reg ω 7) c.1.id) h (reg ω 9) (reg ω 10)
          { out with regs := setR7 out.regs s.1, ctx := (s.2, out.ctx.2) } := by
  unfold upgrade upgradeStep
  rw [show Constants.CgasU = 1028 from rfl]
  unfold charged
  by_cases hg : gas < 1028
  · simp only [hg, ↓reduceIte]
  · simp only [hg, ↓reduceIte]
    cases readMem μ (reg ω 8) 32 with
    | none => rfl
    | some h =>
      dsimp only
      cases c.1.state.accounts.get? (tgt (reg ω 7) c.1.id) with
      | none => rfl
      | some a => dsimp only; split <;> rfl

/-- `supervisor`'s outcome on $x$ for services $d$ and $u$. -/
def supervisorStep (X : Implications) (D U : Nat) : Nat × Implications :=
  match X.state.accounts.get? D, X.state.accounts.get? U with
  | some a, some ua =>
    if X.id ≠ effectiveSupervisor X.state.accounts D then (Result.HUH, X)
    else (Result.OK, putAcct X D { a with supervisor := U, supervisorCreated := ua.created })
  | _, _ => (Result.WHO, X)

/-- $\Omega_V$, `supervisor`. -/
theorem supervisor_eq (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) :
    supervisor gas ω μ c =
      charged 1000 gas ω μ c fun out =>
        let s := supervisorStep c.1 (tgt (reg ω 7) c.1.id) (tgt (reg ω 8) c.1.id)
        { out with regs := setR7 out.regs s.1, ctx := (s.2, out.ctx.2) } := by
  unfold supervisor supervisorStep
  rw [show Constants.CgasV = 1000 from rfl]
  unfold charged
  by_cases hg : gas < 1000
  · simp only [hg, ↓reduceIte]
  · simp only [hg, ↓reduceIte]
    cases c.1.state.accounts.get? (tgt (reg ω 7) c.1.id) <;>
      cases c.1.state.accounts.get? (tgt (reg ω 8) c.1.id) <;> dsimp only <;> try rfl
    split <;> rfl

/-- `eject`'s outcome on $x$ for a service $d$ at the timeslot `slot`. -/
def ejectStep (X : Implications) (D slot : Nat) : Nat × Implications :=
  match X.state.accounts.get? D with
  | none => (Result.WHO, X)
  | some da =>
    if D = X.id ∨ X.id ≠ effectiveSupervisor X.state.accounts D ∨ da.created = slot ∨ da.items ≠ 0 then
      (Result.HUH, X)
    else
      let s' := { X.self with balance := X.self.balance + da.balance + da.supervisorBalance }
      (Result.OK, { X with state := { X.state with accounts := (X.state.accounts.erase D).insert X.id s' },
                           modified := (X.modified.insert D).insert X.id })

/-- $\Omega_J$, `eject`. -/
theorem eject_eq (env : AccEnv) (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) :
    eject env gas ω μ c =
      charged 458 gas ω μ c fun out =>
        let s := ejectStep c.1 (reg ω 7) env.slot
        { out with regs := setR7 out.regs s.1, ctx := (s.2, out.ctx.2) } := by
  unfold eject ejectStep
  rw [show Constants.CgasJ = 458 from rfl]
  unfold charged
  by_cases hg : gas < 458
  · simp only [hg, ↓reduceIte]
  · simp only [hg, ↓reduceIte]
    cases c.1.state.accounts.get? (reg ω 7) with
    | none => rfl
    | some da => dsimp only; split <;> rfl

/-- $x_s$ is `getD` of the accounts at $x$'s id. -/
theorem self_eq (x : Implications) : x.self = x.state.accounts.getD x.id default := rfl

/-- jam-lean's default account (used by `Implications.self` when $x_s$ is absent). -/
theorem default_account_eq :
    (default : ServiceAccount) = { codeHash := [], balance := 0, minAccGas := 0, minMemoGas := 0 } := rfl

theorem checkId_zero (d : Accounts) (i : Nat) : checkId d 0 i = i := rfl
theorem checkId_succ (d : Accounts) (n i : Nat) :
    checkId d (n + 1) i =
      if d.contains i then checkId d n ((i - 65536 + 1) % (2 ^ 32 - 2 ^ 8 - 65536) + 65536) else i := rfl

/-- `new`'s outcome on $x$ once the 60 octets `e` are read: payer $s$, desired id $i$, mode, at the
    timeslot `slot`. -/
def newStep (X : Implications) (slot s i mode : Nat) (e : List UInt8) : Nat × Implications :=
  let S := 65536
  let p := X.state
  let d := p.accounts
  let ch := e.take 32
  let l := Num.decodeLE ((e.drop 32).take 4)
  let g := Num.decodeLE ((e.drop 36).take 8)
  let m := Num.decodeLE ((e.drop 44).take 8)
  let f := Num.decodeLE ((e.drop 52).take 8)
  let a0 : ServiceAccount := ServiceAccount.requestSet
    { codeHash := ch, balance := 0, supervisor := X.id, supervisorCreated := X.self.created,
      minAccGas := g, minMemoGas := m, created := slot, gratis := f, lastAcc := 0,
      parent := X.id } ch l []
  let t := a0.minBalance
  let b := if mode = 0 ∨ mode = 1 then t else 0
  let a := { a0 with balance := b, supervisorBalance := t - b }
  let (i', iStar) :=
    if X.id = p.registrar ∧ i < S then (i, X.nextFree)
    else (X.nextFree, checkId d (d.size + 1) (S + (X.nextFree - S + 42) % (2 ^ 32 - S - 2 ^ 8)))
  if l ≥ ServiceAccount.requestLenBound then (Result.HUH, X)
  else match d.get? s with
  | none => (Result.WHO, X)
  | some sa =>
    let fromBal := mode = 0 ∨ mode = 2
    let allowed : Bool :=
      if fromBal then mayModify X s else X.id == effectiveSupervisor d s
    if mode > 3 || !allowed || (f ≠ 0 && X.id ≠ p.manager) then (Result.HUH, X)
    else
      let bal : Int := if fromBal then (sa.balance : Int) - t else sa.balance
      let sbal : Int := if fromBal then sa.supervisorBalance else (sa.supervisorBalance : Int) - t
      if bal < 0 ∨ sbal < 0 ∨ bal + sbal < sa.minBalance then (Result.CASH, X)
      else if X.id = p.registrar ∧ i < S ∧ d.contains i then (Result.FULL, X)
      else
        let sa' := { sa with balance := bal.toNat, supervisorBalance := sbal.toNat }
        (i', putAcct { X with state := { p with accounts := d.insert i' a }, nextFree := iStar } s sa')

/-- $\Omega_N$, `new`. -/
theorem new_eq (env : AccEnv) (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) :
    new env gas ω μ c =
      charged 3855 gas ω μ c fun out =>
        match readMem μ (reg ω 10) 60 with
        | none => panic out
        | some e =>
          let s := newStep c.1 env.slot (tgt (reg ω 7) c.1.id) (reg ω 8) (reg ω 9) e
          { out with regs := setR7 out.regs s.1, ctx := (s.2, out.ctx.2) } := by
  unfold new newStep
  rw [show Constants.CgasN = 3855 from rfl, show Constants.Cminpublicindex = 65536 from rfl]
  unfold charged
  by_cases hg : gas < 3855
  · simp only [hg, ↓reduceIte]
  · simp only [hg, ↓reduceIte]
    cases readMem μ (reg ω 10) 60 with
    | none => rfl
    | some e =>
      dsimp only
      cases c.1.state.accounts.get? (tgt (reg ω 7) c.1.id) with
      | none => simp only [r7]; split <;> rfl
      | some sa =>
        simp only [r7, updX]
        repeat' split
        all_goals first | rfl | simp_all

/-- `eject` moves balance and creates none: with $x_s$ an account, the total is unchanged. -/
theorem ejectStep_total (X : Implications) (D slot : Nat) (s : ServiceAccount)
    (hs : X.state.accounts.get? X.id = some s) :
    total (ejectStep X D slot).2.state.accounts = total X.state.accounts := by
  unfold ejectStep
  cases hd : X.state.accounts.get? D with
  | none => rfl
  | some da =>
    dsimp only
    split
    · rfl
    · rename_i hok
      have hne : D ≠ X.id := fun h => hok (Or.inl h)
      have hself : X.self = s := by
        rw [self_eq, Std.ExtTreeMap.getD_eq_getD_getElem?, ← Std.ExtTreeMap.get?_eq_getElem?, hs]; rfl
      have he : (X.state.accounts.erase D).get? X.id = some s := by
        rw [Std.ExtTreeMap.get?_eq_getElem?, Std.ExtTreeMap.getElem?_erase]
        have : compare D X.id ≠ .eq := fun h => hne (Nat.compare_eq_eq.mp h)
        simp only [this, ↓reduceIte, ← Std.ExtTreeMap.get?_eq_getElem?, hs]
      have h1 := total_insert (X.state.accounts.erase D) X.id
        { X.self with balance := X.self.balance + da.balance + da.supervisorBalance }
      have h2 := total_erase X.state.accounts D
      rw [he] at h1; rw [hd] at h2
      simp only [weight, hself] at h1 h2 ⊢
      omega

/-- `eject`'s credit fits: $x_s$'s and $d$'s weights are at most the total. -/
theorem eject_credit_le (X : Implications) (D : Nat) (s da : ServiceAccount) (hne : D ≠ X.id)
    (hs : X.state.accounts.get? X.id = some s) (hd : X.state.accounts.get? D = some da) :
    s.balance + da.balance + da.supervisorBalance ≤ total X.state.accounts := by
  have := weight_two_le_total _ _ _ _ _ (Ne.symm hne) hs hd
  simp only [weight] at this; omega

/-- `eject` keeps $x$'s id, and $x_s$ stays an account. -/
theorem ejectStep_self (X : Implications) (D slot : Nat) (h : (X.state.accounts.get? X.id).isSome) :
    (ejectStep X D slot).2.id = X.id ∧
      ((ejectStep X D slot).2.state.accounts.get? (ejectStep X D slot).2.id).isSome := by
  unfold ejectStep
  cases X.state.accounts.get? D with
  | none => exact ⟨rfl, h⟩
  | some da =>
    dsimp only
    split
    · exact ⟨rfl, h⟩
    · refine ⟨rfl, ?_⟩
      simp [Std.ExtTreeMap.get?_eq_getElem?, Std.ExtTreeMap.getElem?_insert]

theorem putAcct_get (X : Implications) (D : Nat) (a : ServiceAccount) (k : Nat) :
    (putAcct X D a).state.accounts.get? k = if D = k then some a else X.state.accounts.get? k := by
  rw [putAcct_eq]
  simp only [Std.ExtTreeMap.get?_eq_getElem?, Std.ExtTreeMap.getElem?_insert]
  by_cases h : D = k
  · subst h; simp
  · have : compare D k ≠ .eq := fun e => h (Nat.compare_eq_eq.mp e)
    simp [this, h]

theorem putAcct_total (X : Implications) (D : Nat) (a old : ServiceAccount)
    (h : X.state.accounts.get? D = some old) :
    total (putAcct X D a).state.accounts + weight old = total X.state.accounts + weight a := by
  rw [putAcct_eq]
  have := total_insert X.state.accounts D a
  rw [h] at this; exact this

/-- `upgrade` keeps $x_s$ an account and moves no balance. -/
theorem upgradeStep_inv (X : Implications) (D : Nat) (h : List UInt8) (g m : Nat)
    (hs : (X.state.accounts.get? X.id).isSome) :
    (upgradeStep X D h g m).2.id = X.id ∧
    ((upgradeStep X D h g m).2.state.accounts.get? (upgradeStep X D h g m).2.id).isSome ∧
    total (upgradeStep X D h g m).2.state.accounts = total X.state.accounts := by
  unfold upgradeStep
  cases hd : X.state.accounts.get? D with
  | none => exact ⟨rfl, hs, rfl⟩
  | some a =>
    dsimp only
    split
    · exact ⟨rfl, hs, rfl⟩
    · refine ⟨rfl, ?_, ?_⟩
      · rw [putAcct_get]; split
        · simp
        · rw [putAcct_eq] at *; exact hs
      · have := putAcct_total X D { a with codeHash := h, minAccGas := g, minMemoGas := m } a hd
        dsimp only; simp only [weight] at this; omega

/-- `supervisor` keeps $x_s$ an account and moves no balance. -/
theorem supervisorStep_inv (X : Implications) (D U : Nat) (hs : (X.state.accounts.get? X.id).isSome) :
    (supervisorStep X D U).2.id = X.id ∧
    ((supervisorStep X D U).2.state.accounts.get? (supervisorStep X D U).2.id).isSome ∧
    total (supervisorStep X D U).2.state.accounts = total X.state.accounts := by
  unfold supervisorStep
  split
  · rename_i a ua hd hu
    split
    · exact ⟨rfl, hs, rfl⟩
    · refine ⟨rfl, ?_, ?_⟩
      · rw [putAcct_get]; split
        · simp
        · rw [putAcct_eq] at *; exact hs
      · have := putAcct_total X D { a with supervisor := U, supervisorCreated := ua.created } a hd
        dsimp only; simp only [weight] at this; omega
  · exact ⟨rfl, hs, rfl⟩

theorem new_ok_inv (X : Implications) (s i' iStar : Nat) (sa a sa' : ServiceAccount)
    (hsa : X.state.accounts.get? s = some sa) (hs : (X.state.accounts.get? X.id).isSome)
    (hw : weight a + weight sa' ≤ weight sa) :
    (putAcct { X with state := { X.state with accounts := X.state.accounts.insert i' a }, nextFree := iStar } s sa').id = X.id ∧
    ((putAcct { X with state := { X.state with accounts := X.state.accounts.insert i' a }, nextFree := iStar } s sa').state.accounts.get?
      (putAcct { X with state := { X.state with accounts := X.state.accounts.insert i' a }, nextFree := iStar } s sa').id).isSome ∧
    total (putAcct { X with state := { X.state with accounts := X.state.accounts.insert i' a }, nextFree := iStar } s sa').state.accounts ≤
      total X.state.accounts := by
  refine ⟨rfl, ?_, ?_⟩
  · rw [putAcct_get]; split
    · simp
    · simp only [Std.ExtTreeMap.get?_eq_getElem?, Std.ExtTreeMap.getElem?_insert]
      split
      · simp
      · rw [← Std.ExtTreeMap.get?_eq_getElem?]; exact hs
  · have h1 := total_insert X.state.accounts i' a
    have hY : (X.state.accounts.insert i' a).get? s = if i' = s then some a else some sa := by
      simp only [Std.ExtTreeMap.get?_eq_getElem?, Std.ExtTreeMap.getElem?_insert]
      by_cases h : i' = s
      · subst h; simp
      · have : compare i' s ≠ .eq := fun e => h (Nat.compare_eq_eq.mp e)
        simp only [this, h, ↓reduceIte, ← Std.ExtTreeMap.get?_eq_getElem?, hsa]
    by_cases hi : i' = s
    · rw [if_pos hi] at hY
      have h2 := putAcct_total { X with state := { X.state with accounts := X.state.accounts.insert i' a }, nextFree := iStar } s sa' a hY
      subst hi; rw [hsa] at h1
      dsimp only at h1 h2 ⊢; omega
    · rw [if_neg hi] at hY
      have h2 := putAcct_total { X with state := { X.state with accounts := X.state.accounts.insert i' a }, nextFree := iStar } s sa' sa hY
      dsimp only at h1 h2 ⊢
      split at h1 <;> omega

/-- `new` keeps $x$'s id and $x_s$ an account, and does not increase the total balance: the new
    account's threshold is paid by $s$. (The total falls only if the new id coincides with $s$, an
    edge `findings.md` records.) -/
theorem newStep_inv (X : Implications) (slot s i mode : Nat) (e : List UInt8)
    (hs : (X.state.accounts.get? X.id).isSome) :
    (newStep X slot s i mode e).2.id = X.id ∧
    ((newStep X slot s i mode e).2.state.accounts.get? (newStep X slot s i mode e).2.id).isSome ∧
    total (newStep X slot s i mode e).2.state.accounts ≤ total X.state.accounts := by
  unfold newStep
  dsimp only
  repeat' split
  all_goals first | exact ⟨rfl, hs, Nat.le_refl _⟩ | skip
  all_goals
    refine new_ok_inv X s _ _ _ _ _ (by assumption) hs ?_
    simp only [weight]
    rename_i hcash _ _ _
    simp_all
    omega

/-- The invariants a host function on the context keeps for $x$: its id, $x_s$ an account, and a
    total balance no larger. -/
def KeepsX (X X' : Implications) : Prop :=
  X'.id = X.id ∧ (X'.state.accounts.get? X'.id).isSome ∧ total X'.state.accounts ≤ total X.state.accounts

theorem keepsX_refl (X : Implications) (hs : (X.state.accounts.get? X.id).isSome) : KeepsX X X :=
  ⟨rfl, hs, Nat.le_refl _⟩

theorem upgrade_keeps (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx)
    (hs : (c.1.state.accounts.get? c.1.id).isSome) : KeepsX c.1 (upgrade gas ω μ c).ctx.1 := by
  rw [upgrade_eq]; unfold charged
  split
  · exact keepsX_refl _ hs
  · cases readMem μ (reg ω 8) 32 with
    | none => exact keepsX_refl _ hs
    | some h =>
      obtain ⟨h1, h2, h3⟩ := upgradeStep_inv c.1 (tgt (reg ω 7) c.1.id) h (reg ω 9) (reg ω 10) hs
      exact ⟨h1, h2, Nat.le_of_eq h3⟩

theorem supervisor_keeps (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx)
    (hs : (c.1.state.accounts.get? c.1.id).isSome) : KeepsX c.1 (supervisor gas ω μ c).ctx.1 := by
  rw [supervisor_eq]; unfold charged
  split
  · exact keepsX_refl _ hs
  · obtain ⟨h1, h2, h3⟩ := supervisorStep_inv c.1 (tgt (reg ω 7) c.1.id) (tgt (reg ω 8) c.1.id) hs
    exact ⟨h1, h2, Nat.le_of_eq h3⟩

theorem new_keeps (env : AccEnv) (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx)
    (hs : (c.1.state.accounts.get? c.1.id).isSome) : KeepsX c.1 (new env gas ω μ c).ctx.1 := by
  rw [new_eq]; unfold charged
  split
  · exact keepsX_refl _ hs
  · cases readMem μ (reg ω 10) 60 with
    | none => exact keepsX_refl _ hs
    | some e => exact newStep_inv c.1 env.slot (tgt (reg ω 7) c.1.id) (reg ω 8) (reg ω 9) e hs

end Spec.Acc
