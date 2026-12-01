import Spec.StateInv.AccPreserved

/-! # Block import keeps the chain invariant

`stateInv_preserved`: if σ meets `StateInv` and `importBlockWith` accepts block `B` on σ, the
post-state σ′ meets `StateInv`, field by field from the block-level lemmas. Its hypotheses beyond
`StateInv params σ` and the import's success:

- `hE : 0 < params.epochLen` (S4b; with E = 0 and ξ = [] the post-state's ξ′ has one entry);
- `hroom`: `BlockRoom` at the block's own accumulation pre-state (S6a, `balanceBound_preserved`; a
  conjunct of block import's `BlockAccOK`);
- `hAC`: `FootprintInv` at every round's starting state of the block's accumulation (S6c,
  `footprint_preserved`; the body of block import's undischarged row (A′) `AcctCap`).

`hroom` and `hAC` are per block: chaining the theorem along a chain of blocks needs them at every
block. σ's own `footprint` field is not used (it is `hAC`'s round-0 conjunct). -/

namespace Spec.StateInv

open JAM Spec.BlockImport

/-- **Block import keeps `StateInv`**, given `E > 0`, `BlockRoom` and the `AcctCap` row at this block. -/
theorem stateInv_preserved {params : Params} {c : Crypto} {chain : Chain} {σ σ' : State} {B : Block}
    {t : ImportTrace} (hE : 0 < params.epochLen) (h : importBlockWith params c chain σ B = .ok (σ', t))
    (hI : StateInv params σ)
    (hroom : ∀ pre, throughGuarantees params c chain σ B = .ok pre →
      Spec.Acc.BlockRoom params (accPreOf σ pre) B.header.slot pre.avail)
    (hAC : ∀ p, throughGuarantees params c chain σ B = .ok p →
      Spec.Acc.AllRounds params (accPreOf σ p).entropy B.header.slot (fun e => Spec.Acc.FootprintInv e.accounts)
        (Spec.Acc.accPrep params (accPreOf σ p) B.header.slot p.avail).2.2
        (Spec.Acc.accPrep params (accPreOf σ p) B.header.slot p.avail).2.1 []
        (Spec.Acc.accPrep params (accPreOf σ p) B.header.slot p.avail).1
        (accPreOf σ p).pstate (accPreOf σ p).pstate.alwaysAcc) :
    StateInv params σ' where
  rho := rho_preserved h hI.rho
  psi := psi_preserved h hI.psi
  belt := belt_preserved h hI.belt
  ready := ready_preserved h hI.rho hI.ready
  stats := Spec.BlockStats.statsBound_preserved h hI.stats
  readyDeps := readyDeps_preserved h hI.rho hI.readyDeps
  accumulated := accumulated_preserved hE h hI.rho hI.ready hI.accumulated
  balance := balanceBound_preserved hI.balance hroom h
  deposit := deposit_preserved h hI.deposit
  footprint := footprint_preserved h hAC
  alwaysAccSize := alwaysAccSize_preserved hI.alwaysAccSize h
  lengths := lengths_preserved h hI.lengths

end Spec.StateInv
