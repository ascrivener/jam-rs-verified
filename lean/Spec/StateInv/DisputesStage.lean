import Spec.Disputes
import Spec.StateInv.Disputes
import Spec.StateInv.Rho

/-! # StateInv S1 and S2 through the disputes stage (S5 `stats` pending)

A successful `JAM.disputesTransition` returns ψ′ = `disputesPosterior ψ v x` and
ρ† = `clearNonPositive ρ v` for some verdict list **v** with |**v**| = |E_V| ≤ 16, and at most 16
culprits and 16 faults (`disputesTransition_ok`, from #117's `Spec.Disputes.disputesTransition_eq`).
So S1 (`RhoBound`) passes to ρ† (`disputesTransition_rhoBound`) and S2 (`PsiBound`) passes from τ
to any τ′ > τ (`disputesTransition_psiBound`). jam-lean side only. -/

namespace Spec.StateInv

open JAM

/-- **What a successful disputes transition returns.** -/
theorem disputesTransition_ok {params : Params} {crypto : Crypto} {i : DisputesInput}
    {ψ : DisputesState} {ρ : AvailAssignments} {x : Disputes} {out : DisputesOutput}
    (h : disputesTransition params crypto i ψ ρ x = .ok out) :
    ∃ v : List (List UInt8 × Outcome), v.length ≤ 16 ∧ x.culprits.length ≤ 16 ∧
      x.faults.length ≤ 16 ∧ out.state = disputesPosterior ψ v x ∧
      out.assignments = clearNonPositive ρ v := by
  rw [Spec.Disputes.disputesTransition_eq] at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  rename_i h1 h2 h3 _
  split at h; · cases h
  split at h; · cases h
  rename_i v hv
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  cases h
  refine ⟨v, ?_, by omega, by omega, rfl, rfl⟩
  rw [verdicts_length params i x.verdicts v hv]; omega

/-- **S1 through disputes**: ρ† keeps `RhoBound`. -/
theorem disputesTransition_rhoBound {params : Params} {crypto : Crypto} {i : DisputesInput}
    {ψ : DisputesState} {ρ : AvailAssignments} {x : Disputes} {out : DisputesOutput}
    (h : disputesTransition params crypto i ψ ρ x = .ok out) (hρ : RhoBound params ρ) :
    RhoBound params out.assignments := by
  obtain ⟨v, -, -, -, -, ha⟩ := disputesTransition_ok h
  rw [ha]; exact clearNonPositive_rhoBound params ρ v hρ

/-- **S2 through disputes**: ψ′ meets `PsiBound` at any slot above one where ψ meets it. -/
theorem disputesTransition_psiBound {params : Params} {crypto : Crypto} {i : DisputesInput}
    {ψ : DisputesState} {ρ : AvailAssignments} {x : Disputes} {out : DisputesOutput}
    (h : disputesTransition params crypto i ψ ρ x = .ok out) {tau tau' : Nat}
    (hψ : PsiBound ψ tau) (hslot : tau < tau') : PsiBound out.state tau' := by
  obtain ⟨v, hv, hc, hf, hs, -⟩ := disputesTransition_ok h
  rw [hs]; exact psiBound_step ψ v x tau tau' hψ hslot hv hc hf

end Spec.StateInv
