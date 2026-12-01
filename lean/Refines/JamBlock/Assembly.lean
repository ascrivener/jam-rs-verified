import Refines.JamBlock.StagesPre
import Refines.JamBlock.StagesPost
import Refines.JamBlock.StageGuarantees
import Refines.JamBlock.StageHeader
import Refines.JamBlock.Spine
import Refines.JamBlock.Inputs
import Spec.BlockImportAssembly
import Refines.JamBlock.StageInv
import Spec.StateInv.Block

/-! # Block import, assembled (`import_block_with`)

The Rust `import_block_with` against jam-lean's `importBlockWith`, from the stage theorems. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamBlock.Assembly

open jam_block Bridge Bridge.Block Bridge.JamCollections Refines.JamBlock.Import

theorem ok_bind' {ε α β : Type} (a : α) (f : α → Except ε β) : (Except.ok a >>= f) = f a := rfl
theorem err_bind' {ε α β : Type} (y : ε) (f : α → Except ε β) : (Except.error y >>= f) = Except.error y := rfl

/-- One stage: split on the Rust result; the error case is closed, the success case rewrites jam-lean's
    stage to `.ok`. -/
macro "stage " h:ident " as " a:ident : tactic =>
  `(tactic| (rcases $a:ident with $a:ident | _x
             swap
             · obtain ⟨_y, _hy, _he⟩ := $h:ident
               simp only [WP.spec_ok, _he, err_bind']
               exact ⟨⟨_y, _hy, rfl⟩, fun _ h => by cases h⟩
             simp only [Lifts] at $h:ident
             simp only [$h:ident, ok_bind']))

/-- `reportBound` (jam-reports' bound on a report's encoding) fits a 64-bit `usize`: each parameter it
    reads is a `u32`. -/
theorem reportBound_le (rp : jam_work.Params) (h64 : 2 ^ 32 < Usize.max) :
    Refines.JamReports.reportBound (Work.paramsOf rp) ≤ Usize.max := by
  rw [Refines.JamAccumulate.SeqCap.usize_max_eq h64]
  have h1 := rp.max_report_deps.hBounds
  have h2 := rp.max_report_var_size.hBounds
  have h3 := rp.max_package_items.hBounds
  simp only [Refines.JamReports.reportBound, Work.paramsOf]
  simp only [UScalarTy.numBits] at h1 h2 h3
  omega

/-- **Accumulation-setup capacity**, on jam-lean's values: ξ's total size, each report's dependency
    count, and ω's total length plus twice the report count fit a 64-bit vector length. -/
def PrepFits (A : JAM.AccState) (R : List JAM.WorkReport) : Prop :=
  (A.accumulated.map (·.size)).sum + 1 ≤ 2 ^ 64 - 1 ∧
    (∀ r ∈ R, r.context.prerequisites.size + r.segmentRootLookup.size + 1 ≤ 2 ^ 64 - 1) ∧
    (A.ready.map (·.length)).sum + 2 * R.length + 2 < 2 ^ 64 - 1

/-- `PrepFits` on the bridged values gives the Rust setup's `PrepCap` (under the order invariants, a
    bridged set has as many entries as the Rust vector). -/
theorem prepCap_of_fits (pre : jam_accumulate.accumulation.AccState) (reports : Slice jam_codec.WorkReport)
    (hinv : Bridge.Acc.AccStateInv pre) (hrs : ∀ r ∈ reports.val, ReportSorted r)
    (h64 : 2 ^ 32 < Usize.max)
    (h : PrepFits (Bridge.Acc.accStateOf pre) (reports.val.map workReport)) :
    Refines.JamAccumulate.Stf.PrepCap pre reports := by
  unfold Refines.JamAccumulate.Stf.PrepCap
  rw [Refines.JamAccumulate.SeqCap.usize_max_eq h64]
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · have : Refines.JamAccumulate.Stf.totalLen pre.accumulated.val =
        ((Bridge.Acc.accStateOf pre).accumulated.map (·.size)).sum := by
      simp only [Refines.JamAccumulate.Stf.totalLen, Bridge.Acc.accStateOf, List.map_map]
      congr 1
      apply List.map_congr_left
      intro a ha
      simp only [Function.comp_apply]
      rw [Refines.JamReports.hashSet_size a (hinv.2.1 a ha)]
    omega
  · intro r hr
    have := h2 (workReport r) (List.mem_map_of_mem hr)
    simp only [workReport, refineContext] at this
    rw [Refines.JamReports.hashSet_size _ (hrs r hr).1, Refines.JamReports.hashDict_size _ (hrs r hr).2]
      at this
    simp only [Refines.JamAccumulate.Stf.depLen]
    omega
  · have : Refines.JamAccumulate.Stf.readyLen pre = ((Bridge.Acc.accStateOf pre).ready.map (·.length)).sum := by
      simp [Refines.JamAccumulate.Stf.readyLen, Bridge.Acc.accStateOf, List.map_map, Function.comp_def]
    have hl : reports.length = (reports.val.map workReport).length := by simp
    omega

local notation "TG" => Spec.BlockImport.throughGuarantees

set_option maxHeartbeats 1000000 in
theorem import_block_with_spec_run_tr {H K E V R I M : Type} (hB : jam_hash.Blake2b256 H)
    (kI : jam_hash.Keccak256 K) (einst : jam_ed25519.EdVerify E) (vinst : jam_safrole.BsVrf V)
    (rinst : jam_safrole.BsRing R) (invI : jam_accumulate.invoke.Invoke I M) (memI : jam_pvm.mem.Mem M)
    (hHB : HashRefines hB.hash256)
    (rp : jam_work.Params) (ring : R) (inv : I) (c : JAM.Crypto)
    (chain : JAM.Chain) (ancestors : Slice jam_codec.Header)
    (hanc : chain.ancestors = ancestors.val.map header)
    (root xh : Std.Array U8 32#usize) (s : state.State) (b : jam_codec.Block)
    (hfit : ∀ g ∈ ancestors.val ++ [b.header], (header g).encode.length ≤ Usize.max)
    (hroot : hashList root = (stateOf s).root) (hxh : hashList xh = (blockOf b).extrinsic.hash)
    (hsort : BlockSorted b) (hs : StateInvR s) (hk : KnownFits s) (hcap : Bridge.StateCap s.disputes)
    (hE : EdVerifyRefines einst.ed_verify c) (hR : BsRingRefines rinst ring c) (hV : BsVrfRefines vinst c)
    (hu : (header b.header).encodeUnsigned.length + 300 ≤ Usize.max)
    (Rm : M → PVM.Memory → Prop)
    (hinv : Refines.JamAccumulate.InvokeRefinesInv invI Rm) (hok : Bridge.Pvm.MemOK memI Rm)
    (hK : KeccakRefines kI.keccak256) (h64 : 2 ^ 32 < Usize.max)
    (hP : Refines.JamBlock.ParamsOK (Work.paramsOf rp)) (hall : ∀ g ∈ b.extrinsic.guarantees.val, Refines.JamReports.GuaranteeOk g)
    (hκ : ∀ d saf', Spec.BlockImport.disputesStage (Work.paramsOf rp) c (stateOf s) (blockOf b) = .ok d →
      Spec.BlockImport.safroleStage (Work.paramsOf rp) c (stateOf s) (blockOf b) d = .ok saf' →
      saf'.active.length < 2 ^ 32)
    (hbelt : s.belt.length < Usize.max)
    (hfitR : ∀ p, TG (Work.paramsOf rp) c chain (stateOf s) (blockOf b) = .ok p →
      Spec.Acc.AccFits (Work.paramsOf rp) (Spec.StateInv.accPreOf (stateOf s) p) (blockOf b).header.slot p.avail)
    (hgR : ∀ p, TG (Work.paramsOf rp) c chain (stateOf s) (blockOf b) = .ok p →
      Refines.JamAccumulate.Stf.AccGasBound (Work.paramsOf rp) (Spec.StateInv.accPreOf (stateOf s) p)
        (blockOf b).header.slot p.avail)
    (hAR : ∀ p, TG (Work.paramsOf rp) c chain (stateOf s) (blockOf b) = .ok p →
      Spec.AccTop.ReadyBound (Work.paramsOf rp) (Spec.StateInv.accPreOf (stateOf s) p))
    (hRR : ∀ p, TG (Work.paramsOf rp) c chain (stateOf s) (blockOf b) = .ok p →
      Spec.AccTop.ReportsBound (Work.paramsOf rp) p.avail)
    (hprepR : ∀ p, TG (Work.paramsOf rp) c chain (stateOf s) (blockOf b) = .ok p →
      PrepFits (Spec.StateInv.accPreOf (stateOf s) p) p.avail)
    (hfree : (stateOf s).alwaysAcc.size < 2 ^ 32)
    (hresR : ∀ p, TG (Work.paramsOf rp) c chain (stateOf s) (blockOf b) = .ok p →
      let P := Work.paramsOf rp; let A := Spec.StateInv.accPreOf (stateOf s) p
      let slot := (blockOf b).header.slot
      Refines.JamAccumulate.SeqCap.AllRes P A.entropy slot (Spec.Acc.accPrep P A slot p.avail).2.2
        (Spec.Acc.accPrep P A slot p.avail).2.1 [] (Spec.Acc.accPrep P A slot p.avail).1
        A.pstate A.pstate.alwaysAcc)
    (hpcR : ∀ p res, TG (Work.paramsOf rp) c chain (stateOf s) (blockOf b) = .ok p →
      JAM.accumulate (Work.paramsOf rp) (Spec.StateInv.accPreOf (stateOf s) p) (blockOf b).header.slot
        p.avail = .ok res →
      ∀ k a, res.state.pstate.accounts.get? k = some a →
        a.entries.size < Usize.max ∧ a.preimages.size + 256 ≤ Usize.max)
    (hSB : Spec.BlockStats.StatsBound (Work.paramsOf rp) (stateOf s))
    (hRlen : ∀ p, TG (Work.paramsOf rp) c chain (stateOf s) (blockOf b) = .ok p →
      p.avail.length ≤ (Work.paramsOf rp).coreCount)
    (hgoR : ∀ p, TG (Work.paramsOf rp) c chain (stateOf s) (blockOf b) = .ok p →
      JAM.orderedUniqByNat (·.report.core) (blockOf b).extrinsic.guarantees = true ∧
      ∀ g ∈ (blockOf b).extrinsic.guarantees, Spec.Reports.LoadOK (Work.paramsOf rp) g.report ∧
        g.report.core < (Work.paramsOf rp).coreCount ∧
        g.report.digests.length ≤ (Work.paramsOf rp).maxPackageItems)
    (hxfit : (blockOf b).extrinsic.encode.length ≤ Usize.max) :
    import.import_block_with hB kI einst vinst rinst invI memI rp ring inv ancestors root xh s b ⦃ p =>
      Lifts (fun st : state.State × ImportTrace => (stateOf st.1, importTrace st.2)) p.1
        (JAM.importBlockWith (Work.paramsOf rp) c chain (stateOf s) (blockOf b)) ∧
      ∀ st, p.1 = .Ok st → StateInvR st.1 ∧ ∀ r ∈ st.2.available.val, ReportSorted r ⦄ := by
  rw [Spec.BlockImport.importBlockWith_eq, Spec.BlockImport.throughGuarantees_stages]
  unfold import.import_block_with
  step with Inputs.collect_inputs_spec b.extrinsic hsort as ⟨inp, hinp, hinp2, hinp3, hinp4, hinp5⟩
  step as ⟨tc, htc⟩
  step with StageHeader.header_stage_spec hB hHB chain ancestors hanc
    (fun g hg => hfit g (List.mem_append_left _ hg)) root xh s b hroot hxh as ⟨r0, hr0⟩
  rw [show ∀ {α β : Type} (x : Except JAM.BlockError α) (f : α → Except JAM.BlockError β),
    Except.bind x f = x >>= f from fun _ _ => rfl]
  simp only [bind_assoc]
  stage hr0 as r0
  step with known_packages_known s hk as ⟨known, hkn, hki⟩
  step with eds_spec as ⟨active_ed, hae⟩
  step with eds_spec as ⟨prev_ed, hpe⟩
  step with clone_recents_spec as ⟨v, hv⟩
  step with Refines.JamHistory.with_parent_root_spec v b.header.prior_state_root as ⟨rd, hrd1, hrd2⟩
  step with WP.spec_and (StagesPre.disputes_stage_spec hB einst hHB c hE rp s b active_ed.deref prev_ed.deref
    (by simpa [alloc.vec.Vec.deref] using hae) (by simpa [alloc.vec.Vec.deref] using hpe)
    hs.disputes hcap hs.rho)
    (StageInv.disputes_stage_rho hB einst hHB c hE rp s b active_ed.deref prev_ed.deref hs.disputes hcap hs.rho)
    as ⟨r1, hr1, hψ1, hρ1x⟩
  stage hr1 as r1
  have hρ1 : RhoInv r1.assignments.val := hρ1x r1 rfl
  have hcl : alloc.vec.CloneVec.clone (core.clone.CloneArray 336#usize core.clone.CloneU8) s.staging =
      ok s.staging :=
    Refines.JamCollections.cloneId_vec (Refines.JamCollections.cloneId_array Refines.JamCollections.cloneId_u8)
      s.staging
  simp only [hcl, bind_ok, jam_collections.SortedSet.as_slice]
  step with StagesPre.safrole_stage_spec hB vinst rinst ring hHB c hR hV rp s b r1 (hψ1 r1 rfl) as ⟨r2, hr2⟩
  stage hr2 as r2
  step with StagesPre.seal_stage_spec vinst c hV rp r2 b hu as ⟨r4, hr4⟩
  stage hr4 as r4
  have hκ1 : r2.active.val.length < 2 ^ 32 := by
    have := hκ _ _ hr1 hr2
    simpa [JamSafrole.state] using this
  step with WP.spec_and (StagesPre.assurances_stage_spec hB einst hHB c hE rp s b r1 r2 active_ed
    (by simpa [alloc.vec.Vec.deref] using hae) hρ1 hκ1)
    (StageInv.assurances_stage_inv hB einst hHB c hE rp b r1 r2 active_ed hρ1) as ⟨r5, hr5, hinv5⟩
  stage hr5 as r5
  obtain ⟨avail, rho_dd⟩ := r5
  obtain ⟨hav, hρdd⟩ := hinv5 avail rho_dd rfl
  have hdr : (alloc.vec.Vec.deref s.recent_history).val = s.recent_history.val := by
    unfold alloc.vec.Vec.deref; simp
  rw [hdr] at hv
  have hrdA : (alloc.vec.Vec.deref rd).val.map recentBlock =
      JAM.Recent.withParentRoot (stateOf s).recent.history (header b.header).priorStateRoot.toList := by
    have hd' : (alloc.vec.Vec.deref rd).val = rd.val := by unfold alloc.vec.Vec.deref; simp
    rw [hd', hrd1, hv]; rfl
  have hrdB : ∀ y ∈ (alloc.vec.Vec.deref rd).val, MapInv octets32 y.reported := by
    intro y hy
    have hd' : (alloc.vec.Vec.deref rd).val = rd.val := by unfold alloc.vec.Vec.deref; simp
    obtain ⟨z, hz, hzr⟩ := hrd2 y (hd' ▸ hy)
    rw [hzr]
    exact hs.recent z (hv ▸ hz)
  step with WP.spec_and
    (StageGuarantees.guarantees_stage_spec hB hHB einst c hE rp chain ancestors s b hanc hfit
      r2 r1.state (disputesOutput r1) rfl (hψ1 r1 rfl).2.2.2 (alloc.vec.Vec.deref rd) hrdA hrdB known hkn hki
      hs.accounts rho_dd hall)
    (StageGuarantees.guarantees_stage_inv hB hHB einst c hE rp ancestors s b hfit
      r2 r1.state (hψ1 r1 rfl).2.2.2 (alloc.vec.Vec.deref rd) hrdB known hki
      hs.accounts rho_dd hρdd (reportBound_le rp h64) hall) as ⟨r7, hr7, hinv7⟩
  have hinv7' := hinv7
  stage hr7 as r7
  obtain ⟨hro7, hrep7⟩ := hinv7' r7 rfl
  have hrdC : ∀ y ∈ rd.val, MapInv octets32 y.reported := by
    intro y hy
    obtain ⟨z, hz, hzr⟩ := hrd2 y hy
    rw [hzr]
    exact hs.recent z (hv ▸ hz)
  have hst := Spec.BlockImportAssembly.safroleStage_ok hr2
  have htc' : tc.val = b.extrinsic.tickets.val.length := by
    rw [htc, UScalar.cast_val_eq]
    apply Nat.mod_eq_of_lt
    have := b.extrinsic.tickets.len.hBounds
    simp only [alloc.vec.Vec.len] at this ⊢
    rcases System.Platform.numBits_eq with h' | h' <;> simp [UScalarTy.numBits, h'] at * <;> omega
  have hp1 : (JAM.Recent.withParentRoot (stateOf s).recent.history
      (ByteArray.toList (blockOf b).header.priorStateRoot)) = rd.val.map recentBlock := by
    rw [hrd1, hv]; rfl
  have hTG : TG (Work.paramsOf rp) c chain (stateOf s) (blockOf b) = .ok
      { recentDagger := JAM.Recent.withParentRoot (stateOf s).recent.history
          (ByteArray.toList (blockOf b).header.priorStateRoot),
        dOut := disputesOutput r1, saf' := JamSafrole.state r2, avail := List.map workReport avail.val,
        rhoDD := availAssignments rho_dd.val, gOut := reportsOutput r7 } := by
    rw [Spec.BlockImport.throughGuarantees_stages]
    simp only [hr0, hr1, hr2, hr4, hr5, hr7, ok_bind']
    rfl
  have hA0 : Spec.StateInv.accPreOf (stateOf s)
      { recentDagger := JAM.Recent.withParentRoot (stateOf s).recent.history
          (ByteArray.toList (blockOf b).header.priorStateRoot),
        dOut := disputesOutput r1, saf' := JamSafrole.state r2, avail := List.map workReport avail.val,
        rhoDD := availAssignments rho_dd.val, gOut := reportsOutput r7 } =
      Bridge.Acc.accStateOf (StagesPost.accPreR s r2) := by
    rw [StagesPost.accPre_eq]; rfl
  have hfit' := hfitR _ hTG; rw [hA0] at hfit'
  have hg' := hgR _ hTG; rw [hA0] at hg'
  have hA' := hAR _ hTG; rw [hA0] at hA'
  have hR' := hRR _ hTG
  have hprep' := hprepR _ hTG; rw [hA0] at hprep'
  have hres' := hresR _ hTG; rw [hA0] at hres'
  have hpc' := fun res => hpcR _ res hTG; simp only [hA0] at hpc'
  have hgo' := hgoR _ hTG
  have hC' : ∀ r ∈ JAM.coreStats (Work.paramsOf rp) (b.extrinsic.guarantees.val.map (workReport ·.report))
      (avail.val.map workReport) (b.extrinsic.assurances.val.map (·.bitfield.val)), CFits r := by
    have hg1 : (blockOf b).extrinsic.guarantees.map (·.report) =
        b.extrinsic.guarantees.val.map (workReport ·.report) := by
      simp [blockOf, extrinsicOf, guarantee]
    have hlim := hP.serviceLim
    have hc2 := hP.cores
    have hsum := lt_of_le_of_lt (Nat.le_mul_of_pos_left ((Work.paramsOf rp).packageRefGas +
      (Work.paramsOf rp).maxPackageImports + (Work.paramsOf rp).maxPackageExports +
      (Work.paramsOf rp).maxPackageXts + (Work.paramsOf rp).maxInputSize +
      (Work.paramsOf rp).maxPackageItems) (by omega : 0 < (Work.paramsOf rp).coreCount)) hlim
    refine Refines.JamStatistics.coreStats_fits_bridged _ _ avail.val _ ?_ ?_ (by omega) (by omega)
      (by omega) (by omega) (by omega) ?_ hP.coreBound ?_
    · rw [← hg1, Spec.BlockSize.orderedUniqByNat_map]; exact hgo'.1
    · intro r hr
      rw [← hg1] at hr
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hr
      exact (hgo'.2 g hg).1
    · simpa using hRlen _ hTG
    · simp only [List.length_map]
      have h1 := b.extrinsic.assurances.property
      have h2 : Usize.max ≤ 2 ^ 64 - 1 := by
        rcases Usize.bounds_eq with h | h <;> simp [h, U32.max, U64.max, U32.numBits, U64.numBits]
      omega
  rw [show ∀ {α β : Type} (a : α) (f : α → Except JAM.BlockError β), (Except.pure a >>= f) = f a
    from fun _ _ => rfl]
  apply WP.spec_mono (StagesPost.after_guarantees_spec_tr hB kI invI memI Rm hinv hok hHB hK h64 rp hP inv
    s b hs inp ⟨hinp, hinp2, hinp3, hinp4, hinp5⟩ tc htc'
    ⟨rd, r1.state, r2, avail, r7⟩
    { recentDagger := JAM.Recent.withParentRoot (stateOf s).recent.history
        (ByteArray.toList (blockOf b).header.priorStateRoot),
      dOut := disputesOutput r1, saf' := JamSafrole.state r2, avail := List.map workReport avail.val,
      rhoDD := availAssignments rho_dd.val, gOut := reportsOutput r7 }
    hp1 rfl rfl rfl rfl
    (hψ1 r1 rfl) hro7 hrep7 hrdC hav hst.1 (by simpa [blockOf, extrinsicOf] using hst.2)
    (hfit _ (List.mem_append_right _ (List.mem_singleton_self _))) hbelt hfit'
    (prepCap_of_fits _ _ ⟨hs.ready, hs.accumulated, hs.accounts, hs.alwaysAcc⟩
      (by simpa [alloc.vec.Vec.deref] using hav) h64 (by simpa [alloc.vec.Vec.deref] using hprep')) hg' hA' hR' hfree
    hres' (fun res h => hpc' res h) hSB hC'
    hgo' hxfit)
  intro x hx
  exact ⟨hx.1, fun st hst => ⟨(hx.2 st hst).1, fun r hr => hav r (by have e := (hx.2 st hst).2; rw [e] at hr; exact hr)⟩⟩

/-- `import_block_with_spec_run_tr` without the trace conjunct (the original statement). -/
theorem import_block_with_spec_run {H K E V R I M : Type} (hB : jam_hash.Blake2b256 H)
    (kI : jam_hash.Keccak256 K) (einst : jam_ed25519.EdVerify E) (vinst : jam_safrole.BsVrf V)
    (rinst : jam_safrole.BsRing R) (invI : jam_accumulate.invoke.Invoke I M) (memI : jam_pvm.mem.Mem M)
    (hHB : HashRefines hB.hash256)
    (rp : jam_work.Params) (ring : R) (inv : I) (c : JAM.Crypto)
    (chain : JAM.Chain) (ancestors : Slice jam_codec.Header)
    (hanc : chain.ancestors = ancestors.val.map header)
    (root xh : Std.Array U8 32#usize) (s : state.State) (b : jam_codec.Block)
    (hfit : ∀ g ∈ ancestors.val ++ [b.header], (header g).encode.length ≤ Usize.max)
    (hroot : hashList root = (stateOf s).root) (hxh : hashList xh = (blockOf b).extrinsic.hash)
    (hsort : BlockSorted b) (hs : StateInvR s) (hk : KnownFits s) (hcap : Bridge.StateCap s.disputes)
    (hE : EdVerifyRefines einst.ed_verify c) (hR : BsRingRefines rinst ring c) (hV : BsVrfRefines vinst c)
    (hu : (header b.header).encodeUnsigned.length + 300 ≤ Usize.max)
    (Rm : M → PVM.Memory → Prop)
    (hinv : Refines.JamAccumulate.InvokeRefinesInv invI Rm) (hok : Bridge.Pvm.MemOK memI Rm)
    (hK : KeccakRefines kI.keccak256) (h64 : 2 ^ 32 < Usize.max)
    (hP : Refines.JamBlock.ParamsOK (Work.paramsOf rp)) (hall : ∀ g ∈ b.extrinsic.guarantees.val, Refines.JamReports.GuaranteeOk g)
    (hκ : ∀ d saf', Spec.BlockImport.disputesStage (Work.paramsOf rp) c (stateOf s) (blockOf b) = .ok d →
      Spec.BlockImport.safroleStage (Work.paramsOf rp) c (stateOf s) (blockOf b) d = .ok saf' →
      saf'.active.length < 2 ^ 32)
    (hbelt : s.belt.length < Usize.max)
    (hfitR : ∀ p, TG (Work.paramsOf rp) c chain (stateOf s) (blockOf b) = .ok p →
      Spec.Acc.AccFits (Work.paramsOf rp) (Spec.StateInv.accPreOf (stateOf s) p) (blockOf b).header.slot p.avail)
    (hgR : ∀ p, TG (Work.paramsOf rp) c chain (stateOf s) (blockOf b) = .ok p →
      Refines.JamAccumulate.Stf.AccGasBound (Work.paramsOf rp) (Spec.StateInv.accPreOf (stateOf s) p)
        (blockOf b).header.slot p.avail)
    (hAR : ∀ p, TG (Work.paramsOf rp) c chain (stateOf s) (blockOf b) = .ok p →
      Spec.AccTop.ReadyBound (Work.paramsOf rp) (Spec.StateInv.accPreOf (stateOf s) p))
    (hRR : ∀ p, TG (Work.paramsOf rp) c chain (stateOf s) (blockOf b) = .ok p →
      Spec.AccTop.ReportsBound (Work.paramsOf rp) p.avail)
    (hprepR : ∀ p, TG (Work.paramsOf rp) c chain (stateOf s) (blockOf b) = .ok p →
      PrepFits (Spec.StateInv.accPreOf (stateOf s) p) p.avail)
    (hfree : (stateOf s).alwaysAcc.size < 2 ^ 32)
    (hresR : ∀ p, TG (Work.paramsOf rp) c chain (stateOf s) (blockOf b) = .ok p →
      let P := Work.paramsOf rp; let A := Spec.StateInv.accPreOf (stateOf s) p
      let slot := (blockOf b).header.slot
      Refines.JamAccumulate.SeqCap.AllRes P A.entropy slot (Spec.Acc.accPrep P A slot p.avail).2.2
        (Spec.Acc.accPrep P A slot p.avail).2.1 [] (Spec.Acc.accPrep P A slot p.avail).1
        A.pstate A.pstate.alwaysAcc)
    (hpcR : ∀ p res, TG (Work.paramsOf rp) c chain (stateOf s) (blockOf b) = .ok p →
      JAM.accumulate (Work.paramsOf rp) (Spec.StateInv.accPreOf (stateOf s) p) (blockOf b).header.slot
        p.avail = .ok res →
      ∀ k a, res.state.pstate.accounts.get? k = some a →
        a.entries.size < Usize.max ∧ a.preimages.size + 256 ≤ Usize.max)
    (hSB : Spec.BlockStats.StatsBound (Work.paramsOf rp) (stateOf s))
    (hRlen : ∀ p, TG (Work.paramsOf rp) c chain (stateOf s) (blockOf b) = .ok p →
      p.avail.length ≤ (Work.paramsOf rp).coreCount)
    (hgoR : ∀ p, TG (Work.paramsOf rp) c chain (stateOf s) (blockOf b) = .ok p →
      JAM.orderedUniqByNat (·.report.core) (blockOf b).extrinsic.guarantees = true ∧
      ∀ g ∈ (blockOf b).extrinsic.guarantees, Spec.Reports.LoadOK (Work.paramsOf rp) g.report ∧
        g.report.core < (Work.paramsOf rp).coreCount ∧
        g.report.digests.length ≤ (Work.paramsOf rp).maxPackageItems)
    (hxfit : (blockOf b).extrinsic.encode.length ≤ Usize.max) :
    import.import_block_with hB kI einst vinst rinst invI memI rp ring inv ancestors root xh s b ⦃ p =>
      Lifts (fun st : state.State × ImportTrace => (stateOf st.1, importTrace st.2)) p.1
        (JAM.importBlockWith (Work.paramsOf rp) c chain (stateOf s) (blockOf b)) ∧
      ∀ st, p.1 = .Ok st → StateInvR st.1 ⦄  :=
  WP.spec_mono (import_block_with_spec_run_tr hB kI einst vinst rinst invI memI hHB rp ring inv c chain ancestors hanc root xh s b hfit hroot hxh hsort hs hk hcap hE hR hV hu Rm hinv hok hK h64 hP hall hκ hbelt hfitR hgR hAR hRR hprepR hfree hresR hpcR hSB hRlen hgoR hxfit) (fun _ h => ⟨h.1, fun st hst => (h.2 st hst).1⟩)

end Refines.JamBlock.Assembly
