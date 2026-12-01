import JAM.Params
import Refines.JamAccumulate.StfCap
import Spec.BlockStats

/-! # `ParamsOK`: the protocol parameters block import is proved for

The conjunction of the parameter bounds the component theorems take, each naming the theorem that
needs it, with witnesses at the three parameter sets jam-lean defines (`Params.full`, `Params.tiny`,
`Params.fuzz`) by `decide`. -/

namespace Refines.JamBlock

/-- The parameter bounds block import needs. -/
structure ParamsOK (p : JAM.Params) : Prop where
  /-- $\mathsf{I} \cdot \mathsf{C} \cdot (\mathsf{E} + 1) < 2^{32}$: the ready queue and the block's
      reports hold at most this many digests, so the digest count fits a `u32`
      (`Refines.JamAccumulate.accumulate_spec_cap`'s `hpar`, through `accDigestsFit_of`). -/
  digests : p.maxPackageItems * p.coreCount * (p.epochLen + 1) < 2 ^ 32
  /-- $0 < \mathsf{I}$: with `digests`, bounds the report count $\mathsf{C} \cdot (\mathsf{E} + 1)$
      (`Refines.JamAccumulate.accumulate_spec_cap`'s `hpar`). -/
  items_pos : 0 < p.maxPackageItems
  /-- $\mathsf{K} < 2^{32}$: a validator's ticket count stays below $2^{64}$ over an epoch
      (`Spec.BlockStats.RecBound.lt_u64`'s `hmt`, for the statistics fit). -/
  tickets : p.maxBlockTickets < 2 ^ 32
  /-- $\mathsf{C} \cdot (\mathsf{G}_R + \mathsf{W}_M + \mathsf{W}_X + \mathsf{T} + \mathsf{W}_I + \mathsf{I}) < 2^{64}$:
      a service's refinement counters in π′_S stay below $2^{64}$
      (`Refines.JamStatistics.serviceStats_fits`'s `hlim`). -/
  serviceLim : p.coreCount * (p.packageRefGas + p.maxPackageImports + p.maxPackageExports +
    p.maxPackageXts + p.maxInputSize + p.maxPackageItems) < 2 ^ 64
  /-- $\mathsf{C} < 2^{16}$: core indices are `u16` (π′_C's fit, `Refines.JamStatistics.coreStats_fits_bridged`'s
      `hC`); it also gives `ParamsOK.validators` (3C < 2^32). -/
  coreBound : p.coreCount < 2 ^ 16
  /-- $2 \le \mathsf{C}$: 𝕍 = {3c | c ∈ ℕ_{2…C+1}} (GP eq. valcount; jam-lean `validKeyCount`) is
      empty for C ≤ 1, so no state meets `StateInv`'s validator-length invariant then. -/
  cores : 2 ≤ p.coreCount
  /-- $\mathsf{J} < 2^{32}$: a pending report has at most J dependencies (`StateInv`'s S1), so a report's
      prerequisite and lookup counts plus one fit a 64-bit vector length
      (`Refines.JamBlock.Discharge.prepFits_of_inv`, for the accumulation setup's `PrepCap`). -/
  reportDeps : p.maxReportDeps < 2 ^ 32
  /-- $3\mathsf{C} + 257 \le 2^{16}$: the Bandersnatch ring domain for $3\mathsf{C}$ keys
      (`Spec.BlockImportClosed.ringDomainOf`) lies within the range `257 ≤ dom ≤ 2^16` the proved ring
      instance supports. -/
  ringFits : 3 * p.coreCount + 257 ≤ 2 ^ 16
  /-- $(\mathsf{H} + \mathsf{E}(\mathsf{E}+1) + \mathsf{E} + 1)\mathsf{C} < 2^{64}$: the known work packages
      (β_H's reported, ≤ H·C; ξ, ≤ E·C(E+1); ω, ≤ E·C; ρ, ≤ C; `StateInv` L8, S4b, S4, S1), concatenated,
      fit a 64-bit vector length (the block import's `KnownFits`). -/
  knownLim : (p.recentHistoryLen + p.epochLen * (p.epochLen + 1) + p.epochLen + 1) * p.coreCount < 2 ^ 64

/-- $3\mathsf{C} < 2^{32}$ (from `coreBound`): |κ|, |λ|, |ι|, |γ_P| ∈ 𝕍 ⊆ [6, 3C] (the `StateInv` length
    invariant, GP eq. valcount and Ω_D), so each validator set's length fits a `u32` (piece A's `hκ`). -/
theorem ParamsOK.validators {p : JAM.Params} (h : ParamsOK p) : 3 * p.coreCount < 2 ^ 32 := by
  have := h.coreBound; omega

theorem paramsOK_full : ParamsOK JAM.Params.full := ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
theorem paramsOK_tiny : ParamsOK JAM.Params.tiny := ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
theorem paramsOK_fuzz : ParamsOK JAM.Params.fuzz := ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

end Refines.JamBlock
