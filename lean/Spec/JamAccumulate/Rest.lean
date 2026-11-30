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
