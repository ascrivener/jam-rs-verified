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

theorem paramsOK_full : ParamsOK JAM.Params.full := ⟨by decide, by decide, by decide⟩
theorem paramsOK_tiny : ParamsOK JAM.Params.tiny := ⟨by decide, by decide, by decide⟩
theorem paramsOK_fuzz : ParamsOK JAM.Params.fuzz := ⟨by decide, by decide, by decide⟩

end Refines.JamBlock
