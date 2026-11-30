import JAM.State

/-! # Characterisation lemmas for the block-import stage proofs

`state_safrole`: jam-lean's `σ.safrole` (the part of σ that Safrole reads and writes) as its nine
fields of σ. The stage proofs in `Refines/JamBlock/` use `State.safrole` only through this lemma. -/

namespace Spec.BlockImportStages

open JAM

theorem state_safrole (σ : State) :
    σ.safrole =
      { tau := σ.tau, eta := σ.eta, prev := σ.prev, active := σ.active, pending := σ.pending,
        staging := σ.staging, accumulator := σ.accumulator, sealKeys := σ.sealKeys,
        ringRoot := σ.ringRoot } := rfl

end Spec.BlockImportStages
