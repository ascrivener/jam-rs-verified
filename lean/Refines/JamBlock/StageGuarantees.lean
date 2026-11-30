import Refines.JamBlock.ImportHelpers
import Refines.JamReports
import Refines.JamBlock.Reporters
import Bridge.JamBlockError
import Bridge.JamBlockType
import Spec.BlockImport
import Spec.ByteArray

/-! # Stage 6: `guarantees_stage` is jam-lean's `guaranteesStage`

The Rust stage builds the guarantees input from these pieces:
- from the post-Safrole state: κ′'s and λ′'s Ed25519 keys and η′₂, η′₃;
- from the disputes output: ψ′_O;
- from the spine: β_H^†, the known packages and ρ^‡;
- from σ: α and δ.

It also builds the ancestor set A from the retained headers and the block's own header
(`ancestry_known`), then runs `jam_reports::guarantees`. The theorem below says the result is
jam-lean's `Spec.BlockImport.guaranteesStage`. Its hypotheses:
- the crypto refinements of `guarantees_spec` and `ancestry_known`;
- jam-lean's retained headers `chain.ancestors` are the bridged `ancestors`;
- the derived pieces are what the spine's helper specs give;
- the component invariants. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamBlock.StageGuarantees

open jam_block Bridge Bridge.JamCollections Bridge.JamSafrole Bridge.Block Bridge.Work Bridge.Account
open Refines.JamBlock.Import Refines.JamBlock.Anchor Refines.JamReports

@[local simp] private theorem deref_val {α : Type} (v : alloc.vec.Vec α) :
    (alloc.vec.Vec.deref v).val = v.val := by
  unfold alloc.vec.Vec.deref; simp

private theorem cloneId_set32 (s : jam_collections.SortedSet (Std.Array U8 32#usize)) :
    jam_collections.SortedSet.Insts.CoreCloneClone.clone
      jam_collections.ArrayU832.Insts.Jam_collectionsKey s = ok s := by
  simp only [jam_collections.SortedSet.Insts.CoreCloneClone.clone]
  have := Refines.JamCollections.cloneId_vec
    (Refines.JamCollections.cloneId_array (n := 32#usize) Refines.JamCollections.cloneId_u8) s
  change alloc.vec.CloneVec.clone _ s = ok s at this
  show (do let v ← alloc.vec.CloneVec.clone _ s; ok v) = ok s
  rw [this]; simp

private theorem cloneId_pools (p : alloc.vec.Vec (alloc.vec.Vec (Std.Array U8 32#usize))) :
    alloc.vec.CloneVec.clone (core.clone.CloneallocvecVec
      (core.clone.CloneArray 32#usize core.clone.CloneU8)) p = ok p := by
  have := Refines.JamCollections.cloneId_vec (Refines.JamCollections.cloneId_vec
    (Refines.JamCollections.cloneId_array (n := 32#usize) Refines.JamCollections.cloneId_u8)) p
  simpa [core.clone.CloneallocvecVec] using this

/-- **Stage 6.** `guarantees_stage` is jam-lean's `guaranteesStage` on the bridged σ, block,
    disputes output, post-Safrole state and ρ^‡. -/
theorem guarantees_stage_spec {H E : Type} (binst : jam_hash.Blake2b256 H)
    (hinst : jam_shuffle.Hasher H) (hB : HashRefines binst.hash256) (hH : HashRefines hinst.hash256)
    (einst : jam_ed25519.EdVerify E) (c : JAM.Crypto) (hE : EdVerifyRefines einst.ed_verify c)
    (rp : jam_work.Params) (chain : JAM.Chain) (ancestors : Slice jam_codec.Header)
    (s : state.State) (b : jam_codec.Block)
    (hanc : chain.ancestors = ancestors.val.map header)
    (hfit : ∀ g ∈ ancestors.val ++ [b.header], (header g).encode.length ≤ Usize.max)
    (saf : jam_safrole.SafroleState) (psi : jam_disputes.DisputesState) (dOut : JAM.DisputesOutput)
    (hpsi : dOut.state = disputesState psi) (hψ : SetInv octets32 psi.offenders)
    (recent_dagger : Slice jam_codec.RecentBlock)
    (hrd : recent_dagger.val.map recentBlock =
      JAM.Recent.withParentRoot (stateOf s).recent.history (header b.header).priorStateRoot.toList)
    (hrdi : ∀ y ∈ recent_dagger.val, MapInv octets32 y.reported)
    (known : jam_collections.SortedSet (Std.Array U8 32#usize))
    (hk : sortedSet octets32 known = JAM.knownPackages (stateOf s).recent.history
      (stateOf s).accumulated ((stateOf s).ready.flatten.map (·.1)) (stateOf s).avail)
    (hki : SetInv octets32 known) (hd : AccountsInv s.accounts)
    (rho : alloc.vec.Vec (Option jam_codec.AvailAssignment))
    (hall : ∀ x ∈ b.extrinsic.guarantees.val, GuaranteeOk x) :
    import.guarantees_stage binst hinst einst rp ancestors b.header saf psi recent_dagger
      s.auth_pools s.accounts known rho b.extrinsic.guarantees ⦃ r =>
      Lifts reportsOutput r (Spec.BlockImport.guaranteesStage (paramsOf rp) c chain (stateOf s)
        (blockOf b) dOut (Bridge.JamSafrole.state saf) (availAssignments rho.val)) ⦄ := by
  unfold import.guarantees_stage
  step with eds_spec (alloc.vec.Vec.deref saf.active) as ⟨v, hv⟩
  step with eds_spec (alloc.vec.Vec.deref saf.prev) as ⟨v1, hv1⟩
  step as ⟨a, ha⟩
  step as ⟨a1, ha1⟩
  rw [cloneId_set32]
  step with clone_recents_spec recent_dagger as ⟨v2, hv2⟩
  rw [cloneId_pools]
  step with ancestry_known binst hB ancestors b.header hfit as ⟨anc, hA⟩
  step with guarantees_spec hinst hH einst c hE anchor.Ancestry.Insts.Jam_reportsLookupAnchor anc
    (JAM.lookupAnchorKnown ((ancestors.val ++ [b.header]).map header)) hA rp
    { slot := b.header.slot, active_ed := v, previous_ed := v1, entropy2 := a, entropy3 := a1,
      offenders := psi.offenders, recent := v2, auth_pools := s.auth_pools, known }
    ⟨hψ, hki, by simp only [hv2]; exact hrdi⟩ s.accounts hd rho b.extrinsic.guarantees hall as ⟨r, hr⟩
  have e32 : ∀ x : Std.Array U8 32#usize, octets32 x = alist x := fun x => by
    rw [alist_eq_hashList, hashList_eq_octets32]
  have hin : reportsInput
      { slot := b.header.slot, active_ed := v, previous_ed := v1, entropy2 := a, entropy3 := a1,
        offenders := psi.offenders, recent := v2, auth_pools := s.auth_pools, known := known }
      (JAM.lookupAnchorKnown (List.map header (ancestors.val ++ [b.header]))) =
    { slot := (blockOf b).header.slot, activeEd := (state saf).active.map JAM.ValidatorKey.ed,
      previousEd := (state saf).prev.map JAM.ValidatorKey.ed,
      entropy2 := ⟨((state saf).eta.getD 2 []).toArray⟩,
      entropy3 := ⟨((state saf).eta.getD 3 []).toArray⟩,
      offenders := dOut.state.offenders,
      recent := JAM.Recent.withParentRoot (stateOf s).recent.history
        (blockOf b).header.priorStateRoot.toList,
      authPools := (stateOf s).authPools,
      known := JAM.knownPackages (stateOf s).recent.history (stateOf s).accumulated
        ((stateOf s).ready.flatten.map (·.1)) (stateOf s).avail,
      lookupAnchorKnown := JAM.lookupAnchorKnown (chain.ancestors ++ [(blockOf b).header]) } := by
    simp only [reportsInput, JAM.ReportsInput.mk.injEq]
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hk, ?_⟩
    · rw [List.map_congr_left (fun x _ => e32 x), hv]; simp [state]
    · rw [List.map_congr_left (fun x _ => e32 x), hv1]; simp [state]
    · rw [ha]
      have hl : saf.eta.val.length = 4 := by simp
      simp only [state, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem (show 2 < saf.eta.val.length by omega), Option.map_some,
        Option.getD_some, alist]
      apply ByteArray.ext; simp [Spec.toList_eq_data]
    · rw [ha1]
      have hl : saf.eta.val.length = 4 := by simp
      simp only [state, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem (show 3 < saf.eta.val.length by omega), Option.map_some,
        Option.getD_some, alist]
      apply ByteArray.ext; simp [Spec.toList_eq_data]
    · rw [hpsi]; rfl
    · rw [hv2, hrd]; rfl
    · simp [stateOf, pools, hashes, hashList_eq_octets32]
    · rw [hanc]; simp [blockOf]
  unfold Spec.BlockImport.guaranteesStage
  rw [← hin]
  have h1 : (stateOf s).accounts = accountsOf s.accounts := rfl
  have h2 : (blockOf b).extrinsic.guarantees = b.extrinsic.guarantees.val.map guarantee := rfl
  simp only [h1, h2]
  rw [← hr]
  cases r <;> simp [Lifts, reportsResult, blockErrorOf, Except.mapError, WP.spec_ok]

/-- **Stage 6's invariants.** On success, ρ′ keeps `RhoInv` and the reporters set is ascending, given
    `RhoInv` of ρ^‡ and that `reportBound` fits a `usize` (`guarantees_rhoInv`, `guarantees_reporters`). -/
theorem guarantees_stage_inv {H E : Type} (binst : jam_hash.Blake2b256 H)
    (hinst : jam_shuffle.Hasher H) (hB : HashRefines binst.hash256) (hH : HashRefines hinst.hash256)
    (einst : jam_ed25519.EdVerify E) (c : JAM.Crypto) (hE : EdVerifyRefines einst.ed_verify c)
    (rp : jam_work.Params) (ancestors : Slice jam_codec.Header) (s : state.State) (b : jam_codec.Block)
    (hfit : ∀ g ∈ ancestors.val ++ [b.header], (header g).encode.length ≤ Usize.max)
    (saf : jam_safrole.SafroleState) (psi : jam_disputes.DisputesState) (hψ : SetInv octets32 psi.offenders)
    (recent_dagger : Slice jam_codec.RecentBlock)
    (hrdi : ∀ y ∈ recent_dagger.val, MapInv octets32 y.reported)
    (known : jam_collections.SortedSet (Std.Array U8 32#usize))
    (hki : SetInv octets32 known) (hd : AccountsInv s.accounts)
    (rho : alloc.vec.Vec (Option jam_codec.AvailAssignment)) (hρ : RhoInv rho.val)
    (hK : reportBound (paramsOf rp) ≤ Usize.max)
    (hall : ∀ x ∈ b.extrinsic.guarantees.val, GuaranteeOk x) :
    import.guarantees_stage binst hinst einst rp ancestors b.header saf psi recent_dagger
      s.auth_pools s.accounts known rho b.extrinsic.guarantees ⦃ r =>
      ∀ o, r = .Ok o → RhoInv o.assignments.val ∧ SetInv octets32 o.reporters ⦄ := by
  unfold import.guarantees_stage
  step with eds_spec (alloc.vec.Vec.deref saf.active) as ⟨v, hv⟩
  step with eds_spec (alloc.vec.Vec.deref saf.prev) as ⟨v1, hv1⟩
  step as ⟨a, ha⟩
  step as ⟨a1, ha1⟩
  rw [cloneId_set32]
  step with clone_recents_spec recent_dagger as ⟨v2, hv2⟩
  rw [cloneId_pools]
  step with ancestry_known binst hB ancestors b.header hfit as ⟨anc, hA⟩
  have hi : InputInv ⟨b.header.slot, v, v1, a, a1, psi.offenders, v2, s.auth_pools, known⟩ :=
    ⟨hψ, hki, by simp only [hv2]; exact hrdi⟩
  step with WP.spec_and
    (guarantees_rhoInv hinst hH einst c hE anchor.Ancestry.Insts.Jam_reportsLookupAnchor anc
      (JAM.lookupAnchorKnown ((ancestors.val ++ [b.header]).map header)) hA rp _ hi s.accounts hd rho
      b.extrinsic.guarantees hall hρ hK)
    (Reporters.guarantees_reporters hinst hH einst c hE anchor.Ancestry.Insts.Jam_reportsLookupAnchor anc
      (JAM.lookupAnchorKnown ((ancestors.val ++ [b.header]).map header)) hA rp _ hi s.accounts hd rho
      b.extrinsic.guarantees hall) as ⟨r, h1, h2⟩
  cases r with
  | Ok o => simp only [WP.spec_ok]; intro o' ho'; cases ho'; exact ⟨h1 o rfl, h2 o rfl⟩
  | Err e => simp [WP.spec_ok]

end Refines.JamBlock.StageGuarantees
