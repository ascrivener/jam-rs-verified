import Refines.JamBlock.StagesPre

/-! # Stage invariants: ρ's `RhoInv` through disputes and assurances

`disputes_stage_rho`: the disputes stage's ρ‡ keeps `RhoInv` (from `disputes_transition_spec_rho`).
`assurances_stage_inv`: the assurances stage's **R** carries `ReportSorted` and its ρ‡‡ keeps `RhoInv`
(from `assurances_rhoInv`). -/

open Aeneas Aeneas.Std Result

namespace Refines.JamBlock.StageInv

open jam_block Bridge Bridge.Block Refines.JamBlock.Import

theorem disputes_stage_rho {Hs E : Type} (hinst : jam_hash.Blake2b256 Hs) (einst : jam_ed25519.EdVerify E)
    (hH : HashRefines hinst.hash256) (c : JAM.Crypto) (hE : EdVerifyRefines einst.ed_verify c)
    (rp : jam_work.Params) (s : state.State) (b : jam_codec.Block) (active_ed prev_ed : Slice Hash32)
    (hψ : StateInv s.disputes) (hcap : StateCap s.disputes) (hρ : RhoInv s.avail.val) :
    import.disputes_stage hinst einst rp s.tau active_ed prev_ed s.disputes s.avail b.extrinsic.disputes
      b.header ⦃ r => ∀ o, r = .Ok o → RhoInv o.assignments.val ⦄ := by
  unfold import.disputes_stage
  step with Refines.JamDisputes.disputes_transition_spec_rho hinst einst hH c hE (Work.paramsOf rp) rp.epoch_len
    s.tau rfl active_ed prev_ed s.disputes hψ hcap s.avail hρ b.extrinsic.disputes as ⟨r, _h1, _h2, hρ'⟩
  cases r with
  | Ok o =>
    simp only
    step with hashes_eq_spec as ⟨bb, _hb⟩
    cases bb with
    | true => simp only [ite_true, WP.spec_ok]; intro o' ho'; cases ho'; exact hρ' o rfl
    | false => simp only [Bool.false_eq_true, ite_false, WP.spec_ok]; intro o' ho'; cases ho'
  | Err e => simp only [WP.spec_ok]; intro o' ho'; cases ho'

theorem assurances_stage_inv {Hs E : Type} (hinst : jam_hash.Blake2b256 Hs) (einst : jam_ed25519.EdVerify E)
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
