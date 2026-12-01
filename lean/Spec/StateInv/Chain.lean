import Spec.StateInv.AccPreserved

/-! # Block import keeps the chain invariant

`stateInv_preserved`: if σ meets `StateInv` and `importBlockWith` accepts block `B` on σ, the
post-state σ′ meets `StateInv`, field by field from the block-level lemmas. Its hypotheses beyond
`StateInv params σ` and the import's success:

- `hE : 0 < params.epochLen` (S4b; with E = 0 and ξ = [] the post-state's ξ′ has one entry);
- `hroom`: `BlockRoom` at the block's own accumulation pre-state (S6a, `balanceBound_preserved`; a
  conjunct of block import's `BlockAccOK`). It is per block: chaining the theorem along a chain of
  blocks needs it at every block. -/

namespace Spec.StateInv

open JAM Spec.BlockImport

/-- **Block import keeps `StateInv`**, given `E > 0` and `BlockRoom` at this block. -/
theorem stateInv_preserved {params : Params} {c : Crypto} {chain : Chain} {σ σ' : State} {B : Block}
    {t : ImportTrace} (hE : 0 < params.epochLen) (h : importBlockWith params c chain σ B = .ok (σ', t))
    (hI : StateInv params σ)
    (hroom : ∀ pre, throughGuarantees params c chain σ B = .ok pre →
      Spec.Acc.BlockRoom params (accPreOf σ pre) B.header.slot pre.avail) :
    StateInv params σ' where
  rho := rho_preserved h hI.rho
  psi := psi_preserved h hI.psi
  belt := belt_preserved h hI.belt
  ready := ready_preserved h hI.rho hI.ready
  stats := Spec.BlockStats.statsBound_preserved h hI.stats
  readyDeps := readyDeps_preserved h hI.rho hI.readyDeps
  accumulated := accumulated_preserved hE h hI.rho hI.ready hI.accumulated
  balance := balanceBound_preserved hI.balance hroom h
  alwaysAccSize := alwaysAccSize_preserved hI.alwaysAccSize h
  lengths := lengths_preserved h hI.lengths

end Spec.StateInv
