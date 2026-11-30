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

end Spec.Acc
