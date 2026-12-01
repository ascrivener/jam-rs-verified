import Refines.JamBlock.Discharge
import Spec.StateInv.Chain
import Refines.JamBlock.Witness

/-! # The chain invariant in block import's terms

`Spec.StateInv.stateInv_preserved` takes `BlockRoom` at the block's accumulation pre-state and
`FootprintInv` at every round's starting state (`hroom`, `hAC`). These are exactly conjunct 2 of
`Discharge.BlockAccOK` and the body of `Discharge.AcctCap` (the undischarged row (A′)), which
`Discharge.import_block_with_spec` already assumes. `stateInv_preserved_of` states the result with
those, so a reader sees block import's hypotheses only; `0 < E` is the one addition. Both are per
block: chaining along a chain needs them at every block. -/

namespace Refines.JamBlock.Discharge

open JAM Spec.BlockImport Spec.StateInv

/-- **Block import keeps `StateInv`**, under block import's own `BlockAccOK` and `AcctCap` at this
    block, and `0 < E`. -/
theorem stateInv_preserved_of {P : Params} {c : Crypto} {chain : Chain} {σ σ' : State} {B : Block}
    {t : ImportTrace} (hE : 0 < P.epochLen) (h : importBlockWith P c chain σ B = .ok (σ', t))
    (hI : StateInv P σ) (hBA : BlockAccOK P c chain σ B) (hAC : AcctCap P c chain σ B) :
    StateInv P σ' :=
  stateInv_preserved hE h hI (fun p hp => (hBA p hp).2.1) hAC

end Refines.JamBlock.Discharge

namespace Refines.JamBlock.Witness

open Bridge.Block

/-- **The hypotheses are satisfiable**: jam-lean accepts the witness block b0 on s0 under the accepting
    crypto `cA`, and the post-state meets `StateInv` (`stateInv_preserved_of` at the witness). -/
theorem stateInv_witness : ∃ σ' t, JAM.importBlockWith JAM.Params.tiny cA chain0 (stateOf s0) (blockOf b0) = .ok (σ', t) ∧
    Spec.StateInv.StateInv JAM.Params.tiny σ' := by
  have hok := import_isOk
  cases h : JAM.importBlockWith JAM.Params.tiny cA chain0 (stateOf s0) (blockOf b0) with
  | error e => rw [h] at hok; simp [Except.isOk, Except.toBool] at hok
  | ok r =>
    obtain ⟨σ', t⟩ := r
    exact ⟨σ', t, rfl, Discharge.stateInv_preserved_of (by decide) h witness_hI (witness_hBA _ _) (witness_hAC _ _)⟩

end Refines.JamBlock.Witness
