import Refines.JamBlock.StagesPre

/-! # Stage invariants: ρ's `RhoInv` through assurances

`assurances_stage_inv`: the assurances stage's **R** carries `ReportSorted` and its ρ‡‡ keeps `RhoInv`
(from `assurances_rhoInv`). -/

open Aeneas Aeneas.Std Result

namespace Refines.JamBlock.StageInv

open jam_block Bridge Bridge.Block Refines.JamBlock.Import

theorem assurances_stage_inv {Hs E : Type} (hinst : jam_shuffle.Hasher Hs) (einst : jam_ed25519.EdVerify E)
    (hH : HashRefines hinst.hash256) (c : JAM.Crypto) (hE : EdVerifyRefines einst.ed_verify c)
    (rp : jam_work.Params) (b : jam_codec.Block) (d : jam_disputes.DisputesOutput)
    (saf : jam_safrole.SafroleState) (active_ed : alloc.vec.Vec Hash32)
    (hρ : RhoInv d.assignments.val) :
    import.assurances_stage hinst einst rp active_ed saf d.assignments
      (alloc.vec.Vec.deref b.extrinsic.assurances) b.header ⦃ r =>
      ∀ R out, r = .Ok (R, out) → (∀ x ∈ R.val, ReportSorted x) ∧ RhoInv out.val ⦄ := by
  unfold import.assurances_stage
  simp only [lift, Std.bind_ok]
  step with Refines.JamAssurances.assurances_rhoInv hinst einst hH c hE rp.assurance_timeout _ d.assignments _ hρ
    as ⟨r, hr⟩
  cases r with
  | Ok o =>
    obtain ⟨w, a⟩ := o
    simp only [WP.spec_ok]
    intro R out h; cases h; exact hr w a rfl
  | Err e => simp only [WP.spec_ok]; intro R out h; cases h

end Refines.JamBlock.StageInv
