import Spec.BlockImport
import Spec.BlockImportStages
import Spec.BlockStats

/-! # Characterisation lemmas for the block-import assembly

`safroleStage_ok`: when jam-lean's Safrole stage succeeds, the block's timeslot is after σ's
(`badSlot` otherwise) and the tickets extrinsic has at most `K` entries (`unexpectedTicket`
otherwise). -/

namespace Spec.BlockImportAssembly

open JAM Spec.BlockImport

theorem safroleStage_ok {params : Params} {c : Crypto} {σ : State} {B : Block} {dOut : DisputesOutput}
    {saf' : SafroleState} (h : safroleStage params c σ B dOut = .ok saf') :
    σ.tau < B.header.slot ∧ B.extrinsic.tickets.length ≤ params.maxBlockTickets := by
  unfold safroleStage at h
  rcases hs : safrole params c σ.safrole
    { slot := B.header.slot, entropy := c.bsOut B.header.vrfSig.toList, tickets := B.extrinsic.tickets,
      offenders := dOut.state.offenders.toList } with e | r
  · simp [hs, Except.mapError, bind, Except.bind] at h
  · have h1 := Spec.BlockStats.safrole_ok_slot hs
    rw [Spec.BlockImportStages.state_safrole] at h1
    exact ⟨h1, Spec.BlockStats.safrole_ok_tickets hs⟩

end Spec.BlockImportAssembly
