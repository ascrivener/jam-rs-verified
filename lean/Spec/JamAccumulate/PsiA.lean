import JAM.Accumulation

/-! # Characterisation of jam-lean's Ψ_A (GP v0.8.1 eq. `accinvocation`)

`Refines/JamAccumulate/PsiA.lean` uses jam-lean's `psiA`, `psiARun`, `initImplications` and
`ServiceAccount.code` only through these restatements (each `rfl`). -/

namespace Spec.Acc

open JAM

/-- The incoming transfers among Ψ_A's inputs. -/
def xfersIn (inputs : List AccumulateInput) : List DeferredTransfer :=
  inputs.filterMap fun | .transfer x => some x | _ => none

/-- Ψ_A's credited state: `a`'s balance and supervisor balance raised by the incoming transfers. -/
def creditedState (e : PartialState) (s : Nat) (a : ServiceAccount) (inputs : List AccumulateInput) :
    PartialState :=
  let xs := xfersIn inputs
  let toBal := ((xs.filter (!·.destSupervisor)).map (·.amount)).sum
  let toSup := ((xs.filter (·.destSupervisor)).map (·.amount)).sum
  let a' : ServiceAccount :=
    { a with balance := a.balance + toBal, supervisorBalance := a.supervisorBalance + toSup }
  { e with accounts := e.accounts.insert s a' }

/-- $\Psi_A$: nothing without an account, else `psiARun` from the credited state. -/
theorem psiA_eq (params : Params) (entropy : List UInt8) (e : PartialState) (t s g : Nat)
    (inputs : List AccumulateInput) :
    psiA params entropy e t s g inputs =
      match e.accounts.get? s with
      | none => ⟨e, ∅, [], none, 0, ∅⟩
      | some a => psiARun params entropy (creditedState e s a inputs) t s g inputs
          (if (xfersIn inputs).isEmpty then ∅ else (∅ : Std.ExtTreeSet Nat).insert s) := rfl

/-- `psiARun`: look up the code, check its size, run $\Psi_M$ and pick the dimension. -/
theorem psiARun_eq (params : Params) (entropy : List UInt8) (st : PartialState) (t s g : Nat)
    (inputs : List AccumulateInput) (m : Std.ExtTreeSet Nat) :
    psiARun params entropy st t s g inputs m =
      match (st.accounts.get? s).bind (·.code) with
      | none => ⟨st, m, [], none, 0, ∅⟩
      | some c =>
        if c.size > Constants.Cmaxservicecodesize then ⟨st, m, [], none, 0, ∅⟩
        else
          let env : AccEnv := { params, slot := t, entropy, inputs, code := c }
          let x := initImplications st s t entropy m
          let args : ByteArray := ⟨(Codec.nat t ++ Codec.nat s ++ Codec.nat inputs.length).toArray⟩
          let r := PVM.psiM c 5 (UInt64.ofNat (min g (2 ^ 64 - 1))) args (accHostFn env) (x, x)
          match r.2.1 with
          | .oog | .panic => ⟨r.2.2.2.state, r.2.2.2.modified, r.2.2.2.xfers, r.2.2.2.yield, r.1,
              r.2.2.2.provisions⟩
          | .ok out =>
            if out.size = 32 then ⟨r.2.2.1.state, r.2.2.1.modified, r.2.2.1.xfers, some out.toList, r.1,
              r.2.2.1.provisions⟩
            else ⟨r.2.2.1.state, r.2.2.1.modified, r.2.2.1.xfers, r.2.2.1.yield, r.1, r.2.2.1.provisions⟩ := by
  unfold psiARun
  rfl

/-- $I(\mathbf{e}, \mathbf{m}, s)$, field by field. -/
theorem initImplications_eq (e : PartialState) (s slot : Nat) (entropy : List UInt8)
    (m : Std.ExtTreeSet Nat) :
    initImplications e s slot entropy m =
      { id := s, state := e,
        nextFree := checkId e.accounts (e.accounts.size + 1)
          (PVM.Num.decodeLE ((Blake2b.hash256 ⟨(Codec.nat s ++ entropy ++ Codec.nat slot).toArray⟩).toList.take 4) %
            (2 ^ 32 - Constants.Cminpublicindex - 2 ^ 8) + Constants.Cminpublicindex),
        modified := m } := rfl

/-- $a_c$: the preimage of the code hash. -/
theorem code_eq (a : ServiceAccount) :
    a.code = (a.preimages.get? a.codeHash).map fun p => ⟨p.toArray⟩ := rfl

/-- Δ₁'s inputs for `s`: its transfers, then its operand tuples report by report. -/
def accInputs (t : List DeferredTransfer) (r : List WorkReport) (s : Nat) : List AccumulateInput :=
  (t.filter (·.dest == s)).map AccumulateInput.transfer ++
    r.flatMap fun w => (w.digests.filter (·.service == s)).map fun d =>
      AccumulateInput.operand
        { packageHash := w.spec.packageHash, segmentRoot := w.spec.segmentRoot,
          authorizer := w.authorizerHash, payloadHash := d.payloadHash, gasLimit := d.gasLimit,
          authTrace := w.authTrace, result := d.result }

/-- Δ₁'s gas for `s`. -/
def accGas (t : List DeferredTransfer) (r : List WorkReport) (f : Std.ExtTreeMap Nat Nat) (s : Nat) : Nat :=
  f.getD s 0 + ((t.filter (·.dest == s)).map (·.gas)).sum +
    (r.flatMap fun w => (w.digests.filter (·.service == s)).map (·.gasLimit)).sum

/-- $\Delta_1$ (GP v0.8.1 eq. `accone`). -/
theorem accOne_eq (params : Params) (entropy : List UInt8) (slot : Nat) (e : PartialState)
    (t : List DeferredTransfer) (r : List WorkReport) (f : Std.ExtTreeMap Nat Nat) (s : Nat) :
    accOne params entropy slot e t r f s = psiA params entropy e slot s (accGas t r f s) (accInputs t r s) := rfl

end Spec.Acc
