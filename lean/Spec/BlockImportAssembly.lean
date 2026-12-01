import Spec.BlockImport
import Spec.BlockImportStages
import Spec.BlockStats
import Spec.StateInv.DisputesStage
import Spec.Reports
import Spec.StateInv.Lengths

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

/-- **The block's available reports are bounded by S1**: when the prefix through guarantees succeeds
    from σ with `RhoBound` (|ρ| = C, each pending report with ≤ I digests and ≤ J dependencies), its
    **R** has at most C reports, each meeting `ReportOK`. Through disputes (`disputesTransition_rhoBound`)
    and assurances (`assurances_rhoBound`). -/
theorem throughGuarantees_avail {params : Params} {c : Crypto} {chain : Chain} {σ : State} {B : Block}
    {p : Pre} (h : throughGuarantees params c chain σ B = .ok p)
    (hρ : Spec.StateInv.RhoBound params σ.avail) :
    p.avail.length ≤ params.coreCount ∧ ∀ r ∈ p.avail, Spec.StateInv.ReportOK params r := by
  rw [throughGuarantees_stages] at h
  obtain ⟨-, -, h⟩ := Spec.BlockStats.bind_ok' h
  obtain ⟨dOut, hd, h⟩ := Spec.BlockStats.bind_ok' h
  obtain ⟨saf', -, h⟩ := Spec.BlockStats.bind_ok' h
  obtain ⟨-, -, h⟩ := Spec.BlockStats.bind_ok' h
  obtain ⟨x, ha, h⟩ := Spec.BlockStats.bind_ok' h
  obtain ⟨g, -, h⟩ := Spec.BlockStats.bind_ok' h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  unfold disputesStage at hd
  obtain ⟨d0, hd0, hd⟩ := Spec.BlockStats.bind_ok' hd
  obtain ⟨-, -, hd⟩ := Spec.BlockStats.bind_ok' hd
  simp only [pure, Except.pure, Except.ok.injEq] at hd
  subst hd
  have hρ1 := Spec.StateInv.disputesTransition_rhoBound (Spec.BlockStats.mapError_ok hd0) hρ
  unfold assurancesStage at ha
  have := Spec.StateInv.assurances_rhoBound params c _ _ _ x.1 x.2 (Spec.BlockStats.mapError_ok ha) hρ1
  exact this.2

/-- **An accepted block's guarantees are core-ascending, on valid cores, within the work-package
    limits and with at most I digests**: from the guarantees stage's success
    (`Spec.Reports.guarantees_ok_load`, `guarantees_ok_bounds`). -/
theorem throughGuarantees_go {params : Params} {c : Crypto} {chain : Chain} {σ : State} {B : Block}
    {p : Pre} (h : throughGuarantees params c chain σ B = .ok p) :
    orderedUniqByNat (·.report.core) B.extrinsic.guarantees = true ∧
    ∀ g ∈ B.extrinsic.guarantees, Spec.Reports.LoadOK params g.report ∧
      g.report.core < params.coreCount ∧ g.report.digests.length ≤ params.maxPackageItems := by
  rw [throughGuarantees_stages] at h
  obtain ⟨-, -, h⟩ := Spec.BlockStats.bind_ok' h
  obtain ⟨dOut, -, h⟩ := Spec.BlockStats.bind_ok' h
  obtain ⟨saf', -, h⟩ := Spec.BlockStats.bind_ok' h
  obtain ⟨-, -, h⟩ := Spec.BlockStats.bind_ok' h
  obtain ⟨x, -, h⟩ := Spec.BlockStats.bind_ok' h
  obtain ⟨g, hg, -⟩ := Spec.BlockStats.bind_ok' h
  unfold guaranteesStage at hg
  have hg := Spec.BlockStats.mapError_ok hg
  obtain ⟨h1, h2⟩ := Spec.Reports.guarantees_ok_load _ _ _ _ _ _ _ hg
  have h3 := Spec.Reports.guarantees_ok_bounds _ _ _ _ _ _ _ hg
  exact ⟨h1, fun g hg => ⟨h2 g hg, h3 g hg⟩⟩

open JAM.AccHost in
/-- **Safrole keeps |κ′| in 𝕍**: when the Safrole stage succeeds from σ meeting L1, the posterior active
    set's size is a valid key count (κ′ is γ_P minus offenders on an epoch change, κ otherwise). -/
theorem safroleStage_active {params : Params} {c : Crypto} {σ : State} {B : Block} {dOut : DisputesOutput}
    {saf' : SafroleState} (h : safroleStage params c σ B dOut = .ok saf')
    (hl : Spec.StateInv.Lengths params σ) : validKeyCount params.coreCount saf'.active.length = true := by
  obtain ⟨o, hsaf⟩ := Spec.StateInv.safroleStage_eq h
  obtain ⟨-, -, -, -, -, hc1, hc2⟩ := safrole_shape hsaf
  by_cases he : epochChange params σ.safrole
      { slot := B.header.slot, entropy := c.bsOut B.header.vrfSig.toList,
        tickets := B.extrinsic.tickets, offenders := dOut.state.offenders.toList }
  · obtain ⟨p, -, -⟩ := hc1 he
    rw [p]; exact hl.pending
  · obtain ⟨p, -, -⟩ := hc2 he
    rw [p]; exact hl.active

/-- |κ′| < 2^32 from `safroleStage_active` and 3C < 2^32. -/
theorem safroleStage_active_lt {params : Params} {c : Crypto} {σ : State} {B : Block} {dOut : DisputesOutput}
    {saf' : SafroleState} (h : safroleStage params c σ B dOut = .ok saf')
    (hl : Spec.StateInv.Lengths params σ) (hV : 3 * params.coreCount < 2 ^ 32) :
    saf'.active.length < 2 ^ 32 := by
  have := safroleStage_active h hl
  rw [Spec.Acc.validKeyCount_eq] at this
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
  omega

end Spec.BlockImportAssembly
