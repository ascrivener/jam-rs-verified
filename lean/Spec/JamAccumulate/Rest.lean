import Spec.JamAccumulate.Account

/-! # Characterisations of jam-lean's `transfer`, `query`, `solicit`, `forget` and `provide`
(GP v0.8.1 Appendix B)

Restated so the refinement proofs in `Refines/JamAccumulate/Rest.lean` never unfold jam-lean's
definitions. -/

namespace Spec.Acc

open JAM PVM AccHost

theorem rest_consts : Constants.CgasT = 575 ∧ Constants.CgasQ = 643 ∧ Constants.CgasS = 2193 ∧
    Constants.CgasF = 3250 ∧ Constants.CgasAriesconst = 3980 ∧ Constants.CgasArieslinear = 2264 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem LOW_eq : Result.LOW = 2 ^ 64 - 8 := rfl

/-! ## transfer -/

/-- $\Omega_T$, `transfer`, with its pieces named. -/
theorem transfer_eq (env : AccEnv) (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) :
    transfer env gas ω μ c =
      let mode := reg ω 9; let amount := reg ω 10; let l := reg ω 11; let o := reg ω 12
      let src := tgt (reg ω 7) c.1.id
      let dst := tgt (reg ω 8) c.1.id
      match (if o = 0 then some [] else readMem μ o env.params.memoSize) with
      | none => charged 575 gas ω μ c panic
      | some memo =>
        match transferCode c.1 src dst mode amount l o with
        | .error e => charged 575 gas ω μ c fun out => r7 out e
        | .ok d' =>
          charged (575 + if o = 0 then 0 else l) gas ω μ c fun out =>
            let t : List DeferredTransfer := if o = 0 then [] else
              [{ source := src, dest := dst, destSupervisor := mode = 2 ∨ mode = 3, amount,
                 memo := ⟨memo.toArray⟩, gas := l }]
            let w : List Nat := if o = 0 then [src, dst] else [src]
            r7 (updX out { c.1 with state := { c.1.state with accounts := d' }, xfers := c.1.xfers ++ t,
                                    modified := w.foldl (fun s i => s.insert i) c.1.modified }) Result.OK := by
  unfold transfer
  rw [show Constants.CgasT = 575 from rfl]
  dsimp only
  by_cases ho : reg ω 12 = 0
  · simp only [ho, ↓reduceIte, Option.map_some]
    cases transferCode c.1 (tgt (reg ω 7) c.1.id) (tgt (reg ω 8) c.1.id) (reg ω 9) (reg ω 10) (reg ω 11) 0 <;>
      simp
  · simp only [ho, ↓reduceIte]
    cases readMem μ (reg ω 12) env.params.memoSize with
    | none => rfl
    | some memo =>
      simp only [Option.map_some]
      cases transferCode c.1 (tgt (reg ω 7) c.1.id) (tgt (reg ω 8) c.1.id) (reg ω 9) (reg ω 10) (reg ω 11)
          (reg ω 12) <;> simp

/-- The source after the debit: mode $x \in \{0, 2\}$ debits the balance, $\{1, 3\}$ the supervisor balance. -/
def debitAcct (sa : ServiceAccount) (mode amount : Nat) : ServiceAccount :=
  if mode = 0 ∨ mode = 2 then { sa with balance := sa.balance - amount }
  else { sa with supervisorBalance := sa.supervisorBalance - amount }

/-- An account after the credit: mode $x \in \{2, 3\}$ credits the supervisor balance, $\{0, 1\}$ the balance. -/
def creditAcct (da : ServiceAccount) (mode amount : Nat) : ServiceAccount :=
  if mode = 2 ∨ mode = 3 then { da with supervisorBalance := da.supervisorBalance + amount }
  else { da with balance := da.balance + amount }

/-- The debited balance covers the amount. -/
def debitOk (sa : ServiceAccount) (mode amount : Nat) : Bool :=
  if mode = 0 ∨ mode = 2 then decide (amount ≤ sa.balance) else decide (amount ≤ sa.supervisorBalance)

/-- The source after the debit and, for $s = d$ with $o = 0$, the credit. -/
def srcAfter (sa : ServiceAccount) (mode amount : Nat) (creditSelf : Bool) : ServiceAccount :=
  if creditSelf then creditAcct (debitAcct sa mode amount) mode amount else debitAcct sa mode amount

/-- $\mathbf{d}'$ of a transfer that commits. -/
def transferAccts (d : Accounts) (src dst mode amount o : Nat) (sa : ServiceAccount) : Accounts :=
  transferCredit (d.insert src (debitAcct sa mode amount)) dst mode amount o

theorem transferCredit_eq (d : Accounts) (dst mode amount o : Nat) :
    transferCredit d dst mode amount o =
      if o ≠ 0 then d else match d.get? dst with
        | some da => d.insert dst (creditAcct da mode amount)
        | none => d := by
  unfold transferCredit creditAcct; rfl

theorem minBalance_debit (sa : ServiceAccount) (mode amount : Nat) :
    (debitAcct sa mode amount).minBalance = sa.minBalance := by
  unfold debitAcct; split <;> rfl

theorem minBalance_credit (sa : ServiceAccount) (mode amount : Nat) :
    (creditAcct sa mode amount).minBalance = sa.minBalance := by
  unfold creditAcct; split <;> rfl

/-- `transferCode` with its checks in order and its CASH test on the source's balances. -/
theorem transferCode_eq (x : Implications) (src dst mode amount l o : Nat) :
    transferCode x src dst mode amount l o =
      match x.state.accounts.get? src, x.state.accounts.get? dst with
      | some sa, some da =>
        if mode > 3 || !transferPs x src mode || !transferPd x src dst mode o then .error Result.HUH
        else if (o ≠ 0 && decide (l < da.minMemoGas)) then .error Result.LOW
        else if !debitOk sa mode amount then .error Result.CASH
        else if weight (srcAfter sa mode amount (o = 0 && src = dst)) < sa.minBalance then .error Result.CASH
        else .ok (transferAccts x.state.accounts src dst mode amount o sa)
      | _, _ => .error Result.WHO := by
  unfold transferCode
  dsimp only
  have hc : ∀ k, x.state.accounts.contains k = (x.state.accounts.get? k).isSome := fun k => by
    rw [Std.ExtTreeMap.get?_eq_getElem?, Std.ExtTreeMap.isSome_getElem?_eq_contains]
  rw [hc src, hc dst]
  cases hs : x.state.accounts.get? src with
  | none => simp
  | some sa =>
    cases hd : x.state.accounts.get? dst with
    | none => simp
    | some da =>
      have hgd : x.state.accounts.getD dst default = da := by
        rw [Std.ExtTreeMap.getD_eq_getD_getElem?, ← Std.ExtTreeMap.get?_eq_getElem?, hd]; rfl
      simp only [Option.isSome_some, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hgd]
      by_cases h1 : (decide (mode > 3) || !transferPs x src mode || !transferPd x src dst mode o) = true
      · simp only [h1, ↓reduceIte]
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : (o ≠ 0 ∧ l < da.minMemoGas)
        · have h2' : (decide (o ≠ 0) && decide (l < da.minMemoGas)) = true := by simpa using h2
          simp only [h2', h2, ↓reduceIte, ne_eq, decide_not, Bool.and_eq_true, Bool.not_eq_true',
            decide_eq_false_iff_not, decide_eq_true_eq]
          simp_all
        · have h2' : (decide (o ≠ 0) && decide (l < da.minMemoGas)) = false := by
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
          have h2'' : ¬ ((decide (o ≠ 0) && decide (l < da.minMemoGas)) = true) := by rw [h2']; exact Bool.false_ne_true
          rw [ite_cond_eq_false _ _ (by simpa using h2'')]
          have hdeb : transferDebit x.state.accounts src mode amount =
              if debitOk sa mode amount then some (x.state.accounts.insert src (debitAcct sa mode amount))
              else none := by
            unfold transferDebit debitOk debitAcct
            rw [hs]; dsimp only
            by_cases hm : mode = 0 ∨ mode = 2 <;> simp only [hm, ↓reduceIte] <;>
              by_cases ha : amount ≤ sa.balance <;> (try by_cases hb : amount ≤ sa.supervisorBalance) <;>
                simp_all
          rw [hdeb]
          have hlow : ¬ (o ≠ 0 && decide (l < da.minMemoGas)) = true := h2''
          cases hok : debitOk sa mode amount with
          | false =>
            simp only [hok, ↓reduceIte, Option.map_none, Bool.not_false]
            have : ¬ (¬o = 0 ∧ l < da.minMemoGas) := h2
            simp [this]
          | true =>
            simp only [↓reduceIte, Option.map_some, Bool.not_true, Bool.false_eq_true]
            have hget : (transferCredit (x.state.accounts.insert src (debitAcct sa mode amount)) dst mode amount o).getD
                src default = srcAfter sa mode amount (o = 0 && src = dst) := by
              rw [transferCredit_eq]
              unfold srcAfter
              by_cases ho : o = 0
              · by_cases hsd : src = dst
                · subst hsd
                  simp only [ho, ne_eq, not_true_eq_false, ↓reduceIte, decide_true, Bool.and_self]
                  rw [Std.ExtTreeMap.get?_eq_getElem?, Std.ExtTreeMap.getElem?_insert_self]
                  dsimp only
                  rw [Std.ExtTreeMap.getD_eq_getD_getElem?, Std.ExtTreeMap.getElem?_insert_self]; rfl
                · have hne : ¬ compare dst src = .eq := by
                    rw [Nat.compare_eq_eq]; exact fun h => hsd h.symm
                  simp only [ho, ne_eq, not_true_eq_false, ↓reduceIte, decide_true, Bool.true_and,
                    decide_eq_true_eq, hsd, Bool.false_eq_true]
                  rw [Std.ExtTreeMap.get?_eq_getElem?, Std.ExtTreeMap.getElem?_insert, if_neg (by
                    rw [Nat.compare_eq_eq]; exact fun h => hsd h), ← Std.ExtTreeMap.get?_eq_getElem?, hd]
                  dsimp only
                  rw [Std.ExtTreeMap.getD_eq_getD_getElem?, Std.ExtTreeMap.getElem?_insert, if_neg hne,
                    Std.ExtTreeMap.getElem?_insert_self]; rfl
              · simp only [ho, ne_eq, not_false_eq_true, ↓reduceIte, decide_false, Bool.false_and,
                  Bool.false_eq_true]
                rw [Std.ExtTreeMap.getD_eq_getD_getElem?, Std.ExtTreeMap.getElem?_insert_self]; rfl
            rw [hget]
            unfold weight
            have hmb : (srcAfter sa mode amount (o = 0 && src = dst)).minBalance = sa.minBalance := by
              unfold srcAfter; split
              · rw [minBalance_credit, minBalance_debit]
              · rw [minBalance_debit]
            rw [hmb]
            unfold transferAccts
            split <;> rfl

theorem weight_debit (sa : ServiceAccount) (mode amount : Nat) (h : debitOk sa mode amount = true) :
    weight (debitAcct sa mode amount) + amount = weight sa := by
  unfold debitOk at h; unfold debitAcct weight
  split <;> rename_i hm <;> simp only [hm, ↓reduceIte, decide_eq_true_eq] at h <;> dsimp only <;> omega

theorem weight_credit (da : ServiceAccount) (mode amount : Nat) :
    weight (creditAcct da mode amount) = weight da + amount := by
  unfold creditAcct weight; split <;> dsimp only <;> omega

/-- A committed transfer keeps the total for $o = 0$ and lowers it by the amount (now in the deferred
    transfer) otherwise. -/
theorem transferAccts_total (d : Accounts) (src dst mode amount o : Nat) (sa : ServiceAccount)
    (hs : d.get? src = some sa) (hok : debitOk sa mode amount = true) (hd : (d.get? dst).isSome = true) :
    total (transferAccts d src dst mode amount o sa) + (if o = 0 then 0 else amount) = total d := by
  unfold transferAccts
  have h1 := total_insert d src (debitAcct sa mode amount)
  rw [hs] at h1; dsimp only at h1
  have hw := weight_debit sa mode amount hok
  rw [transferCredit_eq]
  by_cases ho : o = 0
  · simp only [ho, ne_eq, not_true_eq_false, ↓reduceIte, Nat.add_zero]
    have hg : (d.insert src (debitAcct sa mode amount)).get? dst =
        some (if src = dst then debitAcct sa mode amount else (d.get? dst).get hd) := by
      rw [Std.ExtTreeMap.get?_eq_getElem?, Std.ExtTreeMap.getElem?_insert]
      by_cases e : src = dst
      · subst e; simp
      · have : ¬ compare src dst = .eq := by rw [Nat.compare_eq_eq]; exact e
        simp only [this, ↓reduceIte, e, ← Std.ExtTreeMap.get?_eq_getElem?]; simp
    rw [hg]; dsimp only
    have h2 := total_insert (d.insert src (debitAcct sa mode amount)) dst
      (creditAcct (if src = dst then debitAcct sa mode amount else (d.get? dst).get hd) mode amount)
    rw [hg] at h2; dsimp only at h2
    rw [weight_credit] at h2
    omega
  · simp only [ho, ne_eq, not_false_eq_true, ↓reduceIte]
    omega

/-- A committed transfer keeps the set of accounts. -/
theorem transferAccts_contains (d : Accounts) (src dst mode amount o : Nat) (sa : ServiceAccount)
    (hs : d.get? src = some sa) (k : Nat) :
    (transferAccts d src dst mode amount o sa).contains k = d.contains k := by
  unfold transferAccts
  rw [transferCredit_eq]
  have h1 : (d.insert src (debitAcct sa mode amount)).contains k = d.contains k := by
    rw [Std.ExtTreeMap.contains_insert]
    by_cases e : src = k
    · subst e
      have : d.contains src = true := by
        rw [← Std.ExtTreeMap.isSome_getElem?_eq_contains, ← Std.ExtTreeMap.get?_eq_getElem?, hs]; rfl
      simp [this]
    · have : ¬ compare src k = .eq := by rw [Nat.compare_eq_eq]; exact e
      simp [this]
  split
  · exact h1
  · split
    · rename_i da hda
      rw [Std.ExtTreeMap.contains_insert, h1]
      by_cases e : dst = k
      · subst e
        have : (d.insert src (debitAcct sa mode amount)).contains dst = true := by
          rw [← Std.ExtTreeMap.isSome_getElem?_eq_contains, ← Std.ExtTreeMap.get?_eq_getElem?, hda]; rfl
        rw [h1] at this; simp [this]
      · have : ¬ compare dst k = .eq := by rw [Nat.compare_eq_eq]; exact e
        simp [this]
    · exact h1

/-- `transferCode`'s errors are the nonzero codes WHO, HUH, LOW, CASH. -/
theorem transferCode_err (x : Implications) (src dst mode amount l o e : Nat)
    (h : transferCode x src dst mode amount l o = .error e) :
    e = Result.WHO ∨ e = Result.HUH ∨ e = Result.LOW ∨ e = Result.CASH := by
  rw [transferCode_eq] at h
  split at h
  · split at h <;> (try split at h) <;> (try split at h) <;> (try split at h) <;>
      simp only [Except.error.injEq, reduceCtorEq] at h <;> subst h <;> simp
  · simp only [Except.error.injEq] at h; subst h; simp

theorem transferCode_err_ne (x : Implications) (src dst mode amount l o e : Nat)
    (h : transferCode x src dst mode amount l o = .error e) : e ≠ 0 := by
  rcases transferCode_err x src dst mode amount l o e h with h | h | h | h <;> subst h <;> decide

/-- A transfer that commits found both accounts, the debit covered, and $\mathbf{d}'$ as `transferAccts`. -/
theorem transferCode_ok (x : Implications) (src dst mode amount l o : Nat) (d' : Accounts)
    (h : transferCode x src dst mode amount l o = .ok d') :
    ∃ A D, x.state.accounts.get? src = some A ∧ x.state.accounts.get? dst = some D ∧
      debitOk A mode amount = true ∧ d' = transferAccts x.state.accounts src dst mode amount o A := by
  rw [transferCode_eq] at h
  split at h
  · rename_i A D hA hD
    refine ⟨A, D, hA, hD, ?_⟩
    split at h
    · simp at h
    · split at h
      · simp at h
      · split at h
        · simp at h
        · rename_i hdo
          split at h
          · simp at h
          · simp only [Except.ok.injEq] at h
            exact ⟨by simpa using hdo, h.symm⟩
  · simp at h

/-- `transfer` keeps $x_s$ an account and never raises the total. -/
theorem transfer_keeps (env : AccEnv) (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx)
    (hs : (c.1.state.accounts.get? c.1.id).isSome) : KeepsX c.1 (transfer env gas ω μ c).ctx.1 := by
  rw [transfer_eq]
  dsimp only
  generalize (if reg ω 12 = 0 then some [] else readMem μ (reg ω 12) env.params.memoSize) = mo
  cases mo with
  | none =>
    unfold charged
    by_cases hg : gas < 575 <;> simp only [hg, ↓reduceIte, AccHost.panic] <;> exact keepsX_refl _ hs
  | some memo =>
    dsimp only
    cases hT : transferCode c.1 (tgt (reg ω 7) c.1.id) (tgt (reg ω 8) c.1.id) (reg ω 9) (reg ω 10)
        (reg ω 11) (reg ω 12) with
    | error e =>
      dsimp only; unfold charged
      by_cases hg : gas < 575 <;> simp only [hg, ↓reduceIte, r7] <;> exact keepsX_refl _ hs
    | ok d' =>
      dsimp only; unfold charged
      by_cases hg : gas < 575 + if reg ω 12 = 0 then 0 else reg ω 11
      · simp only [hg, ↓reduceIte]; exact keepsX_refl _ hs
      · simp only [hg, ↓reduceIte]
        obtain ⟨A, D, hA, hD, hdo, rfl⟩ := transferCode_ok _ _ _ _ _ _ _ _ hT
        simp only [r7, updX]
        refine ⟨rfl, ?_, ?_⟩
        · show ((transferAccts _ _ _ _ _ _ A).get? c.1.id).isSome = true
          rw [Std.ExtTreeMap.get?_eq_getElem?, Std.ExtTreeMap.isSome_getElem?_eq_contains,
            transferAccts_contains _ _ _ _ _ _ _ hA, ← Std.ExtTreeMap.isSome_getElem?_eq_contains,
            ← Std.ExtTreeMap.get?_eq_getElem?]
          exact hs
        · show total (transferAccts _ _ _ _ _ _ A) ≤ _
          have := transferAccts_total _ _ _ _ _ (reg ω 12) _ hA hdo (by rw [hD]; rfl)
          omega

/-! ## query -/

/-- $(\varphi'_7, \varphi'_8)$ of `query` for a request history (or none). -/
def queryRegs : Option (List Nat) → Nat × Nat
  | none => (Result.NONE, 0)
  | some [] => (0, 0)
  | some [x] => (1 + 2 ^ 32 * x, 0)
  | some [x, y] => (2 + 2 ^ 32 * x, y)
  | some [x, y, w] => (3 + 2 ^ 32 * x, y + 2 ^ 32 * w)
  | some _ => (Result.NONE, 0)

/-- $\Omega_Q$, `query`. -/
theorem query_eq (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) :
    query gas ω μ c =
      charged 643 gas ω μ c fun out =>
        if reg ω 9 ≥ ServiceAccount.requestLenBound then r7 out Result.HUH
        else match readMem μ (reg ω 8) 32 with
          | none => panic out
          | some h =>
            match namedAccount c.1.self c.1.state.accounts (reg ω 7) with
            | none => r7 out Result.WHO
            | some s =>
              let q := queryRegs (s.requestGet h (reg ω 9))
              { out with regs := (out.regs.set 7 (UInt64.ofNat q.1)).set 8 (UInt64.ofNat q.2) } := by
  unfold query
  rw [show Constants.CgasQ = 643 from rfl]
  unfold charged
  by_cases hg : gas < 643
  · simp only [hg, ↓reduceIte]
  · simp only [hg, ↓reduceIte]
    split
    · rfl
    · cases readMem μ (reg ω 8) 32 with
      | none => rfl
      | some h =>
        dsimp only
        cases namedAccount c.1.self c.1.state.accounts (reg ω 7) with
        | none => rfl
        | some s =>
          dsimp only
          rcases hq : s.requestGet h (reg ω 9) with _ | ⟨⟩ | ⟨a, ⟨⟩ | ⟨b, ⟨⟩ | ⟨w, ⟨⟩ | ⟨v, t⟩⟩⟩⟩ <;> rfl

/-- With $x_s$ an account, `namedAccount` of $x_s$ is the account at `tgt`. -/
theorem namedAccount_self (x : Implications) (w : Nat) (hs : x.state.accounts.contains x.id = true) :
    namedAccount x.self x.state.accounts w = x.state.accounts.get? (tgt w x.id) := by
  unfold namedAccount tgt
  split
  · rw [self_eq, Std.ExtTreeMap.get?_eq_getElem?, Std.ExtTreeMap.getElem?_eq_some_getD_of_contains hs]
  · rfl

/-! ## solicit -/

/-- The history `solicit` sets: $[]$ for a new request, $[p, q, t]$ after $[p, q]$. -/
def solicitHistory (t : Option (List Nat)) (slot : Nat) : Option (List Nat) :=
  match t with
  | none => some []
  | some [p, q] => some [p, q, slot]
  | some _ => none

/-- `solicit`'s outcome on $x$ for a service $d$ and request $(h, z)$ at the timeslot `slot`. -/
def solicitStep (X : Implications) (D : Nat) (h : List UInt8) (z slot : Nat) : Nat × Implications :=
  match X.state.accounts.get? D with
  | none => (Result.WHO, X)
  | some a =>
    match solicitHistory (a.requestGet h z) slot with
    | none => (Result.HUH, X)
    | some t =>
      let a' := a.requestSet h z t
      if !mayModify X D then (Result.HUH, X)
      else if overFull a' then (Result.FULL, X)
      else (Result.OK, putAcct X D a')

/-- $\Omega_S$, `solicit`. -/
theorem solicit_eq (env : AccEnv) (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) :
    solicit env gas ω μ c =
      charged 2193 gas ω μ c fun out =>
        if reg ω 9 ≥ ServiceAccount.requestLenBound then r7 out Result.HUH
        else match readMem μ (reg ω 8) 32 with
          | none => panic out
          | some h =>
            let s := solicitStep c.1 (tgt (reg ω 7) c.1.id) h (reg ω 9) env.slot
            { out with regs := setR7 out.regs s.1, ctx := (s.2, out.ctx.2) } := by
  unfold solicit solicitStep
  rw [show Constants.CgasS = 2193 from rfl]
  unfold charged
  by_cases hg : gas < 2193
  · simp only [hg, ↓reduceIte]
  · simp only [hg, ↓reduceIte]
    split
    · rfl
    · cases readMem μ (reg ω 8) 32 with
      | none => rfl
      | some h =>
        dsimp only
        cases c.1.state.accounts.get? (tgt (reg ω 7) c.1.id) with
        | none => rfl
        | some a =>
          dsimp only
          rcases hq : a.requestGet h (reg ω 9) with _ | ⟨⟩ | ⟨p, ⟨⟩ | ⟨q, ⟨⟩ | ⟨w, t⟩⟩⟩ <;>
            simp only [solicitHistory] <;> (try rfl) <;> (split <;> (try rfl); split <;> rfl)

/-! ## forget -/

/-- What `forget` does to a request history: the new account, or none (HUH). -/
def forgetAccount (a : ServiceAccount) (h : List UInt8) (z slot period : Nat) : Option ServiceAccount :=
  let old (y : Nat) : Bool := (y : Int) < (slot : Int) - period
  match a.requestGet h z with
  | some [] => some (a.requestErase h z)
  | some [_, y] => if old y then some { a.requestErase h z with preimages := a.preimages.erase h } else none
  | some [p] => some (a.requestSet h z [p, slot])
  | some [_, y, w] => if old y then some (a.requestSet h z [w, slot]) else none
  | _ => none

/-- `forget`'s outcome on $x$ for a service $d$ and request $(h, z)$. -/
def forgetStep (X : Implications) (D : Nat) (h : List UInt8) (z slot period : Nat) : Nat × Implications :=
  match X.state.accounts.get? D with
  | none => (Result.WHO, X)
  | some a =>
    match forgetAccount a h z slot period with
    | some a' => if !mayModify X D then (Result.HUH, X) else (Result.OK, putAcct X D a')
    | none => (Result.HUH, X)

/-- $\Omega_F$, `forget`. -/
theorem forget_eq (env : AccEnv) (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) :
    forget env gas ω μ c =
      charged 3250 gas ω μ c fun out =>
        if reg ω 9 ≥ ServiceAccount.requestLenBound then r7 out Result.HUH
        else match readMem μ (reg ω 8) 32 with
          | none => panic out
          | some h =>
            let s := forgetStep c.1 (tgt (reg ω 7) c.1.id) h (reg ω 9) env.slot env.params.expungePeriod
            { out with regs := setR7 out.regs s.1, ctx := (s.2, out.ctx.2) } := by
  unfold forget forgetStep forgetAccount
  rw [show Constants.CgasF = 3250 from rfl]
  unfold charged
  by_cases hg : gas < 3250
  · simp only [hg, ↓reduceIte]
  · simp only [hg, ↓reduceIte]
    split
    · rfl
    · cases readMem μ (reg ω 8) 32 with
      | none => rfl
      | some h =>
        dsimp only
        cases c.1.state.accounts.get? (tgt (reg ω 7) c.1.id) with
        | none => rfl
        | some a =>
          dsimp only
          by_cases hm : mayModify c.1 (tgt (reg ω 7) c.1.id) = true
          · rcases hq : a.requestGet h (reg ω 9) with _ | ⟨⟩ | ⟨p, ⟨⟩ | ⟨q, ⟨⟩ | ⟨w, ⟨⟩ | ⟨v, t⟩⟩⟩⟩ <;>
              simp only [hm, Bool.not_true] <;> (try rfl) <;>
              (by_cases ho : ((q : Nat) : Int) < (env.slot : Int) - env.params.expungePeriod <;>
                simp only [ho, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true] <;> rfl)
          · rcases hq : a.requestGet h (reg ω 9) with _ | ⟨⟩ | ⟨p, ⟨⟩ | ⟨q, ⟨⟩ | ⟨w, ⟨⟩ | ⟨v, t⟩⟩⟩⟩ <;>
              simp only [hm, Bool.not_false, Bool.false_eq_true, ↓reduceIte] <;> (try rfl) <;>
              (by_cases ho : ((q : Nat) : Int) < (env.slot : Int) - env.params.expungePeriod <;>
                simp only [ho, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true] <;> rfl)

/-! ## provide -/

/-- `provide`'s outcome on $x$ for a service $s$ and the blob $\mathbf{i}$ of length $z$. -/
def provideStep (X : Implications) (S : Nat) (i : List UInt8) (z : Nat) : Nat × Implications :=
  match X.state.accounts.get? S with
  | none => (Result.WHO, X)
  | some a =>
    if a.requestGet (Blake2b.hash256 ⟨i.toArray⟩).toList z ≠ some [] then (Result.HUH, X)
    else if X.provisions.contains (S, i) then (Result.HUH, X)
    else (Result.OK, { X with provisions := X.provisions.insert (S, i) })

/-- $\Omega_{\text{♈}}$, `provide`. -/
theorem provide_eq (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) :
    provide gas ω μ c =
      charged (3980 + memGas 2264 (reg ω 9)) gas ω μ c fun out =>
        if reg ω 9 ≥ ServiceAccount.requestLenBound then r7 out Result.HUH
        else match readMem μ (reg ω 8) (reg ω 9) with
          | none => panic out
          | some i =>
            let s := provideStep c.1 (tgt (reg ω 7) c.1.id) i (reg ω 9)
            { out with regs := setR7 out.regs s.1, ctx := (s.2, out.ctx.2) } := by
  unfold provide provideStep
  rw [show Constants.CgasAriesconst = 3980 from rfl, show Constants.CgasArieslinear = 2264 from rfl]
  unfold charged
  dsimp only
  by_cases hg : gas < 3980 + memGas 2264 (reg ω 9)
  · simp only [hg, ↓reduceIte]
  · simp only [hg, ↓reduceIte]
    split
    · rfl
    · cases readMem μ (reg ω 8) (reg ω 9) with
      | none => rfl
      | some i =>
        dsimp only
        cases c.1.state.accounts.get? (tgt (reg ω 7) c.1.id) with
        | none => rfl
        | some a =>
          dsimp only
          by_cases h1 : a.requestGet (Blake2b.hash256 ⟨i.toArray⟩).toList (reg ω 9) = some []
          · by_cases h2 : c.1.provisions.contains (tgt (reg ω 7) c.1.id, i) = true <;>
              simp only [h1, h2, ne_eq, not_true_eq_false, ↓reduceIte, Bool.false_eq_true] <;> rfl
          · simp only [h1, ne_eq, not_false_eq_true, ↓reduceIte]; rfl

end Spec.Acc
