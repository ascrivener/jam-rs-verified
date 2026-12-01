import JAM.State
import Spec.StateInv.Rho
import Spec.StateInv.Disputes
import Spec.StateInv.History
import Spec.StateInv.Privileged
import Spec.AccumulateTop
import Spec.BlockStats
import Spec.StateInv.Lengths

/-! # The chain invariant `StateInv` and its checker

`StateInv params σ` collects the semantic bounds on jam-lean's `State` that block import keeps
(docs/chain-invariant-handoff.md). `checkStateInv` decides it (`checkStateInv_iff`), using only core
and Std, so it runs on the trace states.

**Limitation (τ-indexed bounds).** S2 (`PsiBound`) and S3 (`BeltBound`) bound sizes by the slot τ
(|ψ_G|, |ψ_B|, |ψ_W| ≤ 16τ, |ψ_O| ≤ 32τ, |β_B| ≤ τ + 1). Every state reached from a state meeting
them by accepted blocks meets them, since τ strictly increases and each block adds at most that
much; but the Gray Paper does not require them of an arbitrary state. A GP-valid state with, for
example, a ψ set larger than 16τ (possible only if it was not reached block by block from such a
state, e.g. a hand-made genesis with τ = 0 and a non-empty ψ) fails `StateInv` and
`checkStateInv` returns `false` on it.

S4 `ready` and S5 `stats` are fields (#159's `ReadyBound`, #173's `StatsBound`).

**L1–L8 need $\mathsf{C} \ge 2$.** L1 asks $|\kappa|, |\lambda|, |\iota|, |\gamma_P| \in \mathbb{V} =
\{3c \mid 2 \le c \le \mathsf{C}\}$ (GP eq. `valcount`, jam-lean's `validKeyCount`), and 𝕍 is empty
for $\mathsf{C} \le 1$, so `StateInv` is unsatisfiable then (`two_le_of_stateInv`); the witness
`stateInv_minimal` takes `2 ≤ C`. -/

namespace Spec.StateInv

set_option linter.dupNamespace false

open JAM

/-- **S4a**: every ready-queue entry has at most `J` dependencies. -/
def ReadyDeps (params : Params) (ω : List (List ReadyEntry)) : Prop :=
  ∀ q ∈ ω, ∀ e ∈ q, e.2.size ≤ params.maxReportDeps

/-- **S4b**: ξ has `E` entries, each with at most `C·(E+1)` packages (one block accumulates at most
    the `C·E` queued reports plus `C` new ones). -/
def AccumulatedBound (params : Params) (ξ : List OctetSet) : Prop :=
  ξ.length = params.epochLen ∧ ∀ x ∈ ξ, x.size ≤ params.coreCount * (params.epochLen + 1)

/-- σ's ready queue and ξ seen as an accumulation state, so that #159's `ReadyBound` (which reads
    only `ready`) applies to σ. Logic-free: a field-by-field copy. -/
def accView (σ : JAM.State) : AccState :=
  { slot := σ.tau, entropy := [], ready := σ.ready, accumulated := σ.accumulated, pstate := σ.partialState }

/-- `ReadyBound` reads only the ready queue: it holds of any accumulation state with σ's queue iff it
    holds of `accView σ` (e.g. of block import's accumulation pre-state). -/
theorem readyBound_accView_iff (params : Params) (σ : JAM.State) (A : AccState) (h : A.ready = σ.ready) :
    Spec.AccTop.ReadyBound params A ↔ Spec.AccTop.ReadyBound params (accView σ) := by
  unfold Spec.AccTop.ReadyBound; rw [h]; rfl

/-- **The chain invariant** on jam-lean's state (semantic bounds). -/
structure StateInv (params : Params) (σ : JAM.State) : Prop where
  /-- S1: |ρ| = C and every pending report has ≤ I digests and ≤ J dependencies. -/
  rho : RhoBound params σ.avail
  /-- S2: the ψ sets grow at most 16 (offenders 32) per slot. -/
  psi : PsiBound σ.disputes σ.tau
  /-- S3: the MMR belt has at most τ + 1 peaks. -/
  belt : BeltBound σ.recent.belt σ.tau
  /-- S4: ω has `E` slots, each with at most `C` entries whose reports have at most `I` digests
      (#159's `ReadyBound`). -/
  ready : Spec.AccTop.ReadyBound params (accView σ)
  /-- S5: π_V's counters are at most `τ % E + 1` blocks' worth, π_L's at most `E + 1` (#173's
      `StatsBound`). -/
  stats : Spec.BlockStats.StatsBound params σ
  /-- S4a. -/
  readyDeps : ReadyDeps params σ.ready
  /-- S4b. -/
  accumulated : AccumulatedBound params σ.accumulated
  /-- S6a: the total balance is below 2^64 (an economic assumption at genesis). -/
  balance : Spec.Acc.BalanceBound σ.accounts
  /-- S6b: every account keeps its threshold balance, and its gratis offset fits 64 bits. -/
  deposit : Spec.Acc.DepositOK σ.accounts
  /-- S6c: every account's dictionary has at most `items` entries. Redundant for now:
      `stateInv_preserved` derives σ′'s from the `AcctCap` row, whose round-0 conjunct contains σ's. -/
  footprint : Spec.Acc.FootprintInv σ.accounts
  /-- R-c: |χ_Z| ≤ ⌊2^32/12⌋. -/
  alwaysAccSize : σ.alwaysAcc.size ≤ aaMax
  /-- **L1–L8**: the validator sets' sizes in 𝕍, and the lengths of α, φ, χ_A, γ_A, γ_S, η and β_H
      (`Spec.StateInv.Lengths`). -/
  lengths : Lengths params σ

/-! ## The checker -/

def checkReport (params : Params) (r : WorkReport) : Bool :=
  decide (r.digests.length ≤ params.maxPackageItems) &&
    decide (r.segmentRootLookup.size + r.context.prerequisites.size ≤ params.maxReportDeps)

def checkRho (params : Params) (ρ : AvailAssignments) : Bool :=
  decide (ρ.length = params.coreCount) &&
    ρ.all fun o => match o with
      | some a => checkReport params a.guarantee.report
      | none => true

def checkPsi (ψ : DisputesState) (tau : Nat) : Bool :=
  decide (ψ.good.size ≤ 16 * tau) && decide (ψ.bad.size ≤ 16 * tau) &&
    decide (ψ.wonky.size ≤ 16 * tau) && decide (ψ.offenders.size ≤ 32 * tau)

def checkReady (params : Params) (ω : List (List ReadyEntry)) : Bool :=
  decide (ω.length = params.epochLen) &&
    ω.all fun q => decide (q.length ≤ params.coreCount) &&
      q.all fun e => decide (e.1.digests.length ≤ params.maxPackageItems)

def checkRec (mt n : Nat) (r : ValidatorRecord) : Bool :=
  decide (r.blocks ≤ n) && decide (r.tickets ≤ n * mt) && decide (r.preimages ≤ n * 256) &&
    decide (r.preimagesSize ≤ n * 2 ^ 25) && decide (r.guarantees ≤ n) && decide (r.assurances ≤ n)

def checkStats (params : Params) (σ : JAM.State) : Bool :=
  σ.valStats.all (checkRec params.maxBlockTickets (σ.tau % params.epochLen + 1)) &&
    σ.valStatsLast.all (checkRec params.maxBlockTickets (params.epochLen + 1))

def checkReadyDeps (params : Params) (ω : List (List ReadyEntry)) : Bool :=
  ω.all fun q => q.all fun e => decide (e.2.size ≤ params.maxReportDeps)

def checkAccumulated (params : Params) (ξ : List OctetSet) : Bool :=
  decide (ξ.length = params.epochLen) &&
    ξ.all fun x => decide (x.size ≤ params.coreCount * (params.epochLen + 1))

def checkAccounts (d : Accounts) : Bool :=
  decide (Spec.Acc.total d < 2 ^ 64) &&
    d.toList.all fun p =>
      decide (p.2.minBalance ≤ p.2.balance + p.2.supervisorBalance) && decide (p.2.gratis < 2 ^ 64) &&
        decide (p.2.entries.size ≤ p.2.items)

def checkLengths (p : Params) (σ : JAM.State) : Bool :=
  JAM.AccHost.validKeyCount p.coreCount σ.active.length &&
    JAM.AccHost.validKeyCount p.coreCount σ.prev.length &&
    JAM.AccHost.validKeyCount p.coreCount σ.staging.length &&
    JAM.AccHost.validKeyCount p.coreCount σ.pending.length &&
    decide (σ.authPools.length = p.coreCount) && σ.authPools.all (fun a => decide (a.length ≤ p.authPoolSize)) &&
    decide (σ.authQueue.length = p.coreCount) && σ.authQueue.all (fun q => decide (q.length = p.authQueueSize)) &&
    decide (σ.assigners.length = p.coreCount) && decide (σ.accumulator.length ≤ p.epochLen) &&
    decide (σ.sealKeys.length = p.epochLen) && decide (σ.eta.length = 4) &&
    decide (σ.recent.history.length ≤ p.recentHistoryLen) &&
    σ.recent.history.all (fun b => decide (b.reported.size ≤ p.coreCount))

/-- **The checker**: decides `StateInv params σ` (`checkStateInv_iff`). -/
def checkStateInv (params : Params) (σ : JAM.State) : Bool :=
  checkRho params σ.avail && checkPsi σ.disputes σ.tau &&
    decide (σ.recent.belt.length ≤ σ.tau + 1) && checkReady params σ.ready &&
    checkStats params σ && checkReadyDeps params σ.ready &&
    checkAccumulated params σ.accumulated && checkAccounts σ.accounts &&
    decide (σ.alwaysAcc.size ≤ aaMax) && checkLengths params σ

/-! ## Soundness and completeness -/

theorem checkRho_iff (params : Params) (ρ : AvailAssignments) :
    checkRho params ρ = true ↔ RhoBound params ρ := by
  unfold checkRho RhoBound DigestsOK ReportOK
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨hl, h⟩
    refine ⟨hl, fun o ho a hoa => ?_⟩
    subst hoa
    have := h _ ho
    simpa [checkReport] using this
  · rintro ⟨hl, h⟩
    refine ⟨hl, fun o ho => ?_⟩
    cases o with
    | none => rfl
    | some a => simpa [checkReport] using h _ ho a rfl

theorem checkPsi_iff (ψ : DisputesState) (tau : Nat) : checkPsi ψ tau = true ↔ PsiBound ψ tau := by
  unfold checkPsi PsiBound
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]

theorem checkReady_iff (params : Params) (σ : JAM.State) :
    checkReady params σ.ready = true ↔ Spec.AccTop.ReadyBound params (accView σ) := by
  unfold checkReady Spec.AccTop.ReadyBound accView
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]

theorem checkRec_iff (mt n : Nat) (r : ValidatorRecord) :
    checkRec mt n r = true ↔ Spec.BlockStats.RecBound mt n r := by
  unfold checkRec
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩; exact ⟨h1, h2, h3, h4, h5, h6⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩; exact ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩

theorem checkStats_iff (params : Params) (σ : JAM.State) :
    checkStats params σ = true ↔ Spec.BlockStats.StatsBound params σ := by
  unfold checkStats Spec.BlockStats.StatsBound
  simp only [Bool.and_eq_true, List.all_eq_true, checkRec_iff]

theorem checkReadyDeps_iff (params : Params) (ω : List (List ReadyEntry)) :
    checkReadyDeps params ω = true ↔ ReadyDeps params ω := by
  unfold checkReadyDeps ReadyDeps
  simp only [List.all_eq_true, decide_eq_true_eq]

theorem checkAccumulated_iff (params : Params) (ξ : List OctetSet) :
    checkAccumulated params ξ = true ↔ AccumulatedBound params ξ := by
  unfold checkAccumulated AccumulatedBound
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]

theorem checkAccounts_iff (d : Accounts) : checkAccounts d = true ↔
    Spec.Acc.BalanceBound d ∧ Spec.Acc.DepositOK d ∧ Spec.Acc.FootprintInv d := by
  unfold checkAccounts Spec.Acc.BalanceBound Spec.Acc.DepositOK Spec.Acc.FootprintInv Spec.Acc.AcctOK
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  have hm : ∀ k a, (k, a) ∈ d.toList ↔ d.get? k = some a := fun k a => by
    rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.get?_eq_getElem?]
  constructor
  · rintro ⟨hb, h⟩
    refine ⟨hb, fun k a hk => ?_, fun k a hk => ?_⟩
    · have := h (k, a) ((hm k a).2 hk); exact ⟨this.1.1, this.1.2⟩
    · exact (h (k, a) ((hm k a).2 hk)).2
  · rintro ⟨hb, hd, hf⟩
    refine ⟨hb, fun p hp => ?_⟩
    have hk := (hm p.1 p.2).1 hp
    exact ⟨⟨(hd _ _ hk).1, (hd _ _ hk).2⟩, hf _ _ hk⟩

theorem checkLengths_iff (p : Params) (σ : JAM.State) : checkLengths p σ = true ↔ Lengths p σ := by
  unfold checkLengths
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_assoc]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩

/-- **`checkStateInv` decides `StateInv`** (sound and complete). -/
theorem checkStateInv_iff (params : Params) (σ : JAM.State) :
    checkStateInv params σ = true ↔ StateInv params σ := by
  unfold checkStateInv
  simp only [Bool.and_eq_true, decide_eq_true_eq, checkRho_iff, checkPsi_iff, checkReady_iff, checkStats_iff, checkReadyDeps_iff,
    checkAccumulated_iff, checkAccounts_iff, checkLengths_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h0⟩, hs⟩, h4⟩, h5⟩, ⟨h6, h7, h8⟩⟩, h9⟩, hl⟩
    exact ⟨h1, h2, h3, h0, hs, h4, h5, h6, h7, h8, h9, hl⟩
  · rintro ⟨h1, h2, h3, h0, hs, h4, h5, h6, h7, h8, h9, hl⟩
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h0⟩, hs⟩, h4⟩, h5⟩, ⟨h6, h7, h8⟩⟩, h9⟩, hl⟩

theorem stateInv_of_check {params : Params} {σ : State} (h : checkStateInv params σ = true) :
    StateInv params σ := (checkStateInv_iff params σ).1 h

/-- **`StateInv` needs $\mathsf{C} \ge 2$**: 𝕍 is empty for $\mathsf{C} \le 1$ (GP eq. `valcount`). -/
theorem two_le_of_stateInv {params : Params} {σ : State} (h : StateInv params σ) : 2 ≤ params.coreCount :=
  two_le_of_validKeyCount h.lengths.active

end Spec.StateInv

namespace Spec.StateInv

open JAM

/-! ## Satisfiability: a state meeting `StateInv` for any parameters -/

/-- A minimal state: ρ, α, φ and χ_A have `C` entries (empty, `Q` empty hashes, empty, 0), ω and ξ have
    `E` empty entries, γ_S has `E` empty keys, η four empty hashes, κ, λ, ι and γ_P six null keys
    ($6 = 3 \cdot 2 \in \mathbb{V}$ for $\mathsf{C} \ge 2$), and everything else is empty or zero. -/
def minimalState (params : Params) : State :=
  { authPools := List.replicate params.coreCount [],
    authQueue := List.replicate params.coreCount (List.replicate params.authQueueSize []),
    recent := { history := [], belt := [] }, lastAccOut := [],
    pending := List.replicate 6 ValidatorKey.null, ringRoot := [],
    sealKeys := .keys (List.replicate params.epochLen []), accumulator := [], accounts := ∅,
    eta := List.replicate 4 [], staging := List.replicate 6 ValidatorKey.null,
    active := List.replicate 6 ValidatorKey.null, prev := List.replicate 6 ValidatorKey.null,
    avail := List.replicate params.coreCount none, tau := 0,
    manager := 0, assigners := List.replicate params.coreCount 0, delegator := 0, registrar := 0,
    alwaysAcc := ∅, disputes := {},
    valStats := [], valStatsLast := [], coreStats := [], serviceStats := ∅, ready := List.replicate params.epochLen [],
    accumulated := List.replicate params.epochLen ∅ }

theorem validKeyCount_six {C : Nat} (hC : 2 ≤ C) : JAM.AccHost.validKeyCount C 6 = true := by
  rw [Spec.Acc.validKeyCount_eq]
  simpa using hC

/-- **`StateInv` is satisfiable** for every parameter set with $\mathsf{C} \ge 2$ (the only ones for
    which it can hold, `two_le_of_stateInv`). -/
theorem stateInv_minimal (params : Params) (hC : 2 ≤ params.coreCount) :
    StateInv params (minimalState params) where
  rho := ⟨List.length_replicate .., fun o ho a hoa => by
    rw [List.eq_of_mem_replicate ho] at hoa; cases hoa⟩
  psi := psiBound_empty 0
  belt := by unfold BeltBound; simp [minimalState]
  ready := ⟨List.length_replicate .., fun q hq => by
    simp only [accView, minimalState] at hq; rw [List.eq_of_mem_replicate hq]; simp⟩
  stats := Spec.BlockStats.statsBound_of_zero _ _ (fun r hr => by simp [minimalState] at hr)
    (fun r hr => by simp [minimalState] at hr)
  readyDeps := fun q hq e he => by
    simp only [minimalState] at hq; rw [List.eq_of_mem_replicate hq] at he; cases he
  accumulated := ⟨List.length_replicate .., fun x hx => by
    rw [List.eq_of_mem_replicate hx]; simp⟩
  balance := by
    unfold Spec.Acc.BalanceBound Spec.Acc.total; simp only [minimalState]
    rw [Std.ExtTreeMap.toList_eq_nil_iff.mpr rfl]; decide
  deposit := fun k a h => by simp [minimalState] at h
  footprint := fun k a h => by simp [minimalState] at h
  alwaysAccSize := by simp [minimalState]
  lengths := by
    have h6 := validKeyCount_six hC
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [minimalState, SealKeys.length, h6]

/-- At the tiny parameters (a satisfiability witness, not the trace genesis; the trace genesis states are checked by `Tools/StateInvTraces.lean`). -/
theorem stateInv_witness_tiny : StateInv Params.tiny (minimalState Params.tiny) :=
  stateInv_minimal _ (by decide)

/-- At the full parameters. -/
theorem stateInv_witness_full : StateInv Params.full (minimalState Params.full) :=
  stateInv_minimal _ (by decide)

end Spec.StateInv
