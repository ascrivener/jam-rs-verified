import Refines.JamBlock.ImportHelpers
import Refines.JamBlock.Inputs
import Refines.JamBlock.Params
import Refines.JamBlock.Encode
import Refines.JamAccumulate.StfCap
import Refines.JamHistory
import Refines.JamPreimages
import Refines.JamAuthorization
import Refines.JamStatisticsService
import Refines.JamStatisticsServiceFits
import Spec.BlockSize
import Spec.BlockStats
import Bridge.JamBlock
import Bridge.JamBlockError

/-! # Block import after the guarantees transition (`after_guarantees`)

The Rust `after_guarantees` (`crates/jam-block/src/import.rs`) against jam-lean's
`Spec.BlockImport.afterGuarantees`: accumulation, recent history, preimages, authorizations, the
statistics and σ′.

* `acc_outputs_spec`, `acc_stats_spec`: the stage's local copy loops.
* `accPre_eq`: the accumulation pre-state the Rust builds is jam-lean's `accPre`.
* `after_guarantees_spec`: the stage is `afterGuarantees` through `Bridge.Block.Lifts` (never
  `Internal`), and σ′ keeps `StateInvR`. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamBlock.StagesPost

open jam_block Bridge

theorem acc_outputs_loop_spec (o : Slice (U32 × Std.Array U8 32#usize))
    (outs : alloc.vec.Vec jam_history.AccOutput) (i : Usize) (hi : i.val ≤ o.val.length)
    (hout : outs.val.length = i.val) :
    import.acc_outputs_loop o outs i ⦃ r =>
      r.val = outs.val ++ (o.val.drop i.val).map fun x => ({ service := x.1, hash := x.2 } : jam_history.AccOutput) ⦄ := by
  unfold import.acc_outputs_loop
  dsimp only
  split
  · step as ⟨sv, hh, ha⟩
    have hcap : outs.length < Usize.max := by have := o.property; scalar_tac
    step as ⟨outs1, houts1⟩
    step as ⟨i3, hi3⟩
    step with acc_outputs_loop_spec o outs1 i3 (by scalar_tac) (by simp [houts1, hout, hi3]) as ⟨r, hr⟩
    rw [hr, houts1, hi3, List.drop_eq_getElem_cons (i := i.val) (by scalar_tac)]
    rw [← ha]; simp [List.map_drop]
  · simp only [WP.spec_ok]
    have : o.val.length ≤ i.val := by scalar_tac
    simp [List.drop_eq_nil_of_le this]
termination_by o.val.length - i.val
decreasing_by scalar_decr_tac

/-- `acc_outputs o` is `o` as `AccOutput`s. -/
@[step] theorem acc_outputs_spec (o : Slice (U32 × Std.Array U8 32#usize)) :
    import.acc_outputs o ⦃ r =>
      r.val = o.val.map fun x => ({ service := x.1, hash := x.2 } : jam_history.AccOutput) ⦄ := by
  unfold import.acc_outputs
  step with acc_outputs_loop_spec o (alloc.vec.Vec.new _) 0#usize (by simp) (by simp) as ⟨r, hr⟩
  simpa using hr

/-- One accumulation statistics entry as `jam_work`'s `AccStat`. -/
def accStatW (x : U32 × jam_accumulate.accumulation.AccStat) : jam_work.AccStat :=
  { service := x.1, count := x.2.digests, transfers := x.2.transfers, gas := x.2.gas }

theorem acc_stats_loop_spec (a : Slice (U32 × jam_accumulate.accumulation.AccStat))
    (stats : alloc.vec.Vec jam_work.AccStat) (i : Usize) (hi : i.val ≤ a.val.length)
    (hout : stats.val.length = i.val) :
    import.acc_stats_loop a stats i ⦃ r => r.val = stats.val ++ (a.val.drop i.val).map accStatW ⦄ := by
  unfold import.acc_stats_loop
  dsimp only
  split
  · step as ⟨sv, x, hx⟩
    have hcap : stats.length < Usize.max := by have := a.property; scalar_tac
    step as ⟨stats1, hstats1⟩
    step as ⟨i2, hi2⟩
    step with acc_stats_loop_spec a stats1 i2 (by scalar_tac) (by simp [hstats1, hout, hi2]) as ⟨r, hr⟩
    rw [hr, hstats1, hi2, List.drop_eq_getElem_cons (i := i.val) (by scalar_tac)]
    rw [← hx]; simp [List.map_drop, accStatW]
  · simp only [WP.spec_ok]
    have : a.val.length ≤ i.val := by scalar_tac
    simp [List.drop_eq_nil_of_le this]
termination_by a.val.length - i.val
decreasing_by scalar_decr_tac

/-- `acc_stats a` is `a` as `jam_work` `AccStat`s. -/
@[step] theorem acc_stats_spec (a : Slice (U32 × jam_accumulate.accumulation.AccStat)) :
    import.acc_stats a ⦃ r => r.val = a.val.map accStatW ⦄ := by
  unfold import.acc_stats
  step with acc_stats_loop_spec a (alloc.vec.Vec.new _) 0#usize (by simp) (by simp) as ⟨r, hr⟩
  simpa using hr

/-- The bridged statistics agree: `jam_work`'s view of an entry is the accumulation's. -/
theorem accStatW_bridge (x : U32 × jam_accumulate.accumulation.AccStat) :
    Bridge.Work.accStatOf (accStatW x) = Bridge.Acc.statEntryOf x := rfl

/-! ## The stage -/

/-- The pieces of σ that `import_block_with` passes to `after_guarantees` unchanged. -/
def keptOf (s : jam_block.state.State) : import.Kept :=
  { tau := s.tau, auth_pools := s.auth_pools, auth_queue := s.auth_queue, belt := s.belt,
    accounts := s.accounts, staging := s.staging, manager := s.manager, assigners := s.assigners,
    delegator := s.delegator, registrar := s.registrar, always_acc := s.always_acc,
    val_stats := s.val_stats, val_stats_last := s.val_stats_last, ready := s.ready,
    accumulated := s.accumulated }

/-- The accumulation pre-state `after_guarantees` builds (the Rust value). -/
def accPreR (s : jam_block.state.State) (saf : jam_safrole.SafroleState) : jam_accumulate.accumulation.AccState where
  slot := s.tau
  entropy := saf.eta.val[0]!
  ready := s.ready
  accumulated := s.accumulated
  pstate := ⟨s.accounts, s.staging, s.auth_queue, s.manager, s.assigners, s.delegator, s.registrar,
    s.always_acc⟩

theorem alist_eq_octetsOf {n : Usize} (a : Std.Array U8 n) : alist a = Bridge.Acc.octetsOf a := by
  simp [alist, ablob, Bridge.Acc.octetsOf]

open Bridge.Block in
/-- The accumulation pre-state, bridged, is jam-lean's `accPre` in `afterGuarantees`. -/
theorem accPre_eq (s : jam_block.state.State) (saf : jam_safrole.SafroleState) :
    Bridge.Acc.accStateOf (accPreR s saf) =
      { slot := (stateOf s).tau, entropy := (Bridge.JamSafrole.state saf).eta.getD 0 [],
        ready := (stateOf s).ready, accumulated := (stateOf s).accumulated,
        pstate := (stateOf s).partialState } := by
  have he : (Bridge.JamSafrole.state saf).eta.getD 0 [] = alist saf.eta.val[0]! := by
    have hl := saf.eta.property
    simp only [Bridge.JamSafrole.state]
    rcases h : saf.eta.val with _ | ⟨x, xs⟩
    · simp [h] at hl
    · simp
  rw [he]
  simp only [Bridge.Acc.accStateOf, accPreR, stateOf, JAM.State.partialState,
    Bridge.Acc.partialStateOf, alist_eq_octetsOf, pools, hashes]
  simp only [JAM.AccState.mk.injEq, JAM.PartialState.mk.injEq, true_and, and_true]
  have h1 : (alist : Std.Array U8 336#usize → List UInt8) = Bridge.Acc.octetsOf := funext alist_eq_octetsOf
  have h2 : (hashList : Std.Array U8 32#usize → List UInt8) = Bridge.Acc.octetsOf :=
    funext fun x => by rw [← alist_eq_hashList, alist_eq_octetsOf]
  rw [h1, h2]; exact ⟨rfl, rfl⟩

open Bridge.JamCollections Refines.JamCollections in
theorem sortedMap_size {K K' V V' : Type} [Ord K'] [BEq K'] [LawfulBEq K']
    [Std.TransCmp (compare : K' → K' → Ordering)] [Std.LawfulEqCmp (compare : K' → K' → Ordering)] (bk : K → K') (bv : V → V')
    (m : jam_collections.SortedMap K V) (h : MapInv bk m) : (sortedMap bk bv m).size = m.val.length := by
  rw [← Std.ExtTreeMap.length_toList, sortedMap_toList bk bv m h, List.length_map]

open Bridge.JamCollections Refines.JamCollections Bridge.Account in
/-- `preimages_spec`'s `Cap`, read from the bridged accounts. -/
theorem cap_of_bridged (d : jam_collections.SortedMap U32 jam_account.ServiceAccount) (hd : AccountsInv d)
    (n : Nat) (h : ∀ k a, (accountsOf d).get? k = some a →
      a.entries.size < Usize.max ∧ a.preimages.size + n ≤ Usize.max) :
    Refines.JamPreimages.Cap d n := by
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  have hg := sortedMap_getElem?_of_found u32Nat accountOf d hd.1 d.val[i].key i hi rfl
  have := h _ _ (by rw [Std.ExtTreeMap.get?_eq_getElem?]; exact hg)
  have hinv := hd.2 _ he
  simp only [accountOf] at this
  rw [sortedMap_size _ _ _ hinv.1, sortedMap_size _ _ _ hinv.2] at this
  exact this

open Spec.BlockStats in
/-- Under `StatsBound`, one block's validator statistics fit 64 bits. -/
theorem vfits_of (P : JAM.Params) (hE : P.epochLen < 2 ^ 32) (ht : P.maxBlockTickets < 2 ^ 32)
    (σ : JAM.State) (hSB : StatsBound P σ) (i : JAM.ValidatorStatsInput) (hi : StatInc P.maxBlockTickets i)
    (hprior : i.priorSlot = σ.tau) (hslot : i.slot < 2 ^ 32) :
    ∀ r ∈ (JAM.validatorStats P σ.valStats σ.valStatsLast i).1 ++
      (JAM.validatorStats P σ.valStats σ.valStatsLast i).2, VFits r := by
  obtain ⟨h1, h2⟩ := validatorStats_bound P σ.valStats σ.valStatsLast i _ hi
    (by rw [hprior]; exact hSB.1) hSB.2
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · have hn : i.slot % P.epochLen + 1 ≤ 2 ^ 32 := by
      have := Nat.mod_le i.slot P.epochLen; omega
    exact (h1 r hr).lt_u64 hn ht
  · exact (h2 r hr).lt_u64 (by omega) ht

open Bridge.Block in
/-- π′_S fits `u64` for the block: from the guarantees stage's postconditions (`hgo`), the parameter
    bound `serviceLim`, the extrinsic encoding fitting a `usize` (`hxfit`, which bounds the preimages)
    and the Rust accumulation statistics being `u64`. -/
theorem sfits_of (P : JAM.Params)
    (hlim : P.coreCount * (P.packageRefGas + P.maxPackageImports + P.maxPackageExports +
      P.maxPackageXts + P.maxInputSize + P.maxPackageItems) < 2 ^ 64)
    (b : jam_codec.Block)
    (hgo : JAM.orderedUniqByNat (·.report.core) (blockOf b).extrinsic.guarantees = true ∧
      ∀ g ∈ (blockOf b).extrinsic.guarantees, Spec.Reports.LoadOK P g.report ∧
        g.report.core < P.coreCount ∧ g.report.digests.length ≤ P.maxPackageItems)
    (hxfit : (blockOf b).extrinsic.encode.length ≤ Usize.max) (st : List jam_work.AccStat) :
    ∀ (sv : Nat) r, (JAM.serviceStats (b.extrinsic.guarantees.val.map (workReport ·.report))
      (b.extrinsic.preimages.val.map preimage) (st.map Bridge.Work.accStatOf))[sv]? = some r → SFits r := by
  have hg1 : (blockOf b).extrinsic.guarantees.map (·.report) =
      b.extrinsic.guarantees.val.map (workReport ·.report) := by
    simp [blockOf, extrinsicOf, guarantee]
  have hpr : b.extrinsic.preimages.val.map preimage =
      (blockOf b).extrinsic.preimages.map fun p => (p.requester, p.blob.toList) := by
    simp [blockOf, extrinsicOf, preimageOf, preimage, vblob]
  have hU : Usize.max < 2 ^ 64 := by
    have : Usize.max ≤ U64.max := by
      rcases Usize.bounds_eq with h | h <;> simp [h, U32.max, U64.max, U32.numBits, U64.numBits]
    have : U64.max = 2 ^ 64 - 1 := by simp [U64.max, U64.numBits]
    omega
  refine Refines.JamStatistics.serviceStats_fits P _ _ _ ?_ ?_ ?_ hlim ?_ ?_
  · rw [← hg1, Spec.BlockSize.orderedUniqByNat_map]; exact hgo.1
  · intro r hr
    rw [← hg1] at hr
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hr
    exact (hgo.2 g hg).2.1
  · intro r hr
    rw [← hg1] at hr
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hr
    exact ⟨(hgo.2 g hg).1, (hgo.2 g hg).2.2⟩
  · have hs := Spec.BlockSize.preimages_size_le (blockOf b).extrinsic
    have hsum : (((blockOf b).extrinsic.preimages.map fun p => (p.requester, p.blob.toList)).map
        (·.2.length)).sum = ((blockOf b).extrinsic.preimages.map (·.blob.size)).sum := by
      rw [List.map_map]
      congr 1
      refine List.map_congr_left fun p _ => ?_
      simp only [Function.comp_apply]
      rw [Spec.toList_eq_data, Array.length_toList, ByteArray.size_data]
    rw [hpr, List.length_map, hsum]
    omega
  · intro x hx
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    simp only [Bridge.Work.accStatOf]
    refine ⟨?_, ?_, ?_⟩ <;> scalar_tac

open Refines.JamAccumulate Refines.JamAccumulate.Stf Refines.JamAccumulate.StfCap Bridge.Block Bridge.JamCollections in
/-- **Block import after the guarantees transition.** The Rust `after_guarantees` returns jam-lean's
`Spec.BlockImport.afterGuarantees params σ B pre` through `Lifts`: on success the bridged σ′ and
import trace; on failure (accumulation or preimages) the same `BlockError`. It never returns
`Internal`, and σ′ satisfies `StateInvR`.

Hypotheses: the parameter refinements (`hHB`, `hHB`, `hK`, `hinv`, `hok`), `h64`, `ParamsOK`, the
pre-state invariant, `collect_inputs_spec`'s and the earlier stages' postconditions (`hinp`, `hp1`–`hp5`,
`hpsi`, `hro`, `hrep`, `hrd`, `hav`), `hslot`, `htk`, the components' capacity hypotheses
(`hhdr`, `hbelt`, `hfit`, `hprep`, `hg`, `hA`, `hR`, `hfree`, `hres`, `hpc`), and the statistics'
fit hypotheses (`hSB`, `hC`); π′_S's fit is derived from the guarantees stage's postconditions (`hgo`)
and the extrinsic encoding's size (`hxfit`) by `sfits_of`. -/
theorem after_guarantees_spec_tr {H K I M : Type} (hB : jam_hash.Blake2b256 H)
    (kI : jam_hash.Keccak256 K) (invI : jam_accumulate.invoke.Invoke I M) (memI : jam_pvm.mem.Mem M)
    (Rm : M → PVM.Memory → Prop) (hinv : InvokeRefinesInv invI Rm) (hok : Bridge.Pvm.MemOK memI Rm)
    (hHB : HashRefines hB.hash256) (hK : KeccakRefines kI.keccak256)
    (h64 : 2 ^ 32 < Usize.max)
    (rp : jam_work.Params) (hP : Refines.JamBlock.ParamsOK (Bridge.Work.paramsOf rp)) (inv : I)
    (s : jam_block.state.State) (b : jam_codec.Block) (hs : StateInvR s)
    (inp : import.Inputs)
    (hinp : inp.reported.val = b.extrinsic.guarantees.val.map Inputs.repOf ∧
      inp.used.val = b.extrinsic.guarantees.val.map Inputs.usedOf ∧
      inp.incoming.val = b.extrinsic.guarantees.val.map (·.report) ∧
      inp.assurers.val = b.extrinsic.assurances.val.map (·.assurer) ∧
      inp.bitfields.val = b.extrinsic.assurances.val.map (·.bitfield))
    (ticket_count : U64) (htc : ticket_count.val = b.extrinsic.tickets.val.length)
    (pre : import.Pre) (p : Spec.BlockImport.Pre)
    (hp1 : p.recentDagger = pre.recent_dagger.val.map recentBlock)
    (hp2 : p.dOut.state = disputesState pre.psi)
    (hp3 : p.saf' = Bridge.JamSafrole.state pre.saf)
    (hp4 : p.avail = pre.avail.val.map workReport)
    (hp5 : p.gOut = reportsOutput pre.g_out)
    -- postconditions of the earlier stages
    (hpsi : Bridge.StateInv pre.psi) (hro : RhoInv pre.g_out.assignments.val)
    (hrep : SetInv octets32 pre.g_out.reporters)
    (hrd : ∀ x ∈ pre.recent_dagger.val, MapInv octets32 x.reported)
    (hav : ∀ r ∈ pre.avail.val, ReportSorted r)
    (hslot : s.tau.val < b.header.slot.val)
    (htk : b.extrinsic.tickets.val.length ≤ (Bridge.Work.paramsOf rp).maxBlockTickets)
    -- component hypotheses
    (hhdr : (header b.header).encode.length ≤ Usize.max)
    (hbelt : s.belt.length < Usize.max)
    (hfit : Spec.Acc.AccFits (Bridge.Work.paramsOf rp) (Bridge.Acc.accStateOf (accPreR s pre.saf))
      b.header.slot.val (pre.avail.val.map workReport))
    (hprep : PrepCap (accPreR s pre.saf) (alloc.vec.Vec.deref pre.avail))
    (hg : AccGasBound (Bridge.Work.paramsOf rp) (Bridge.Acc.accStateOf (accPreR s pre.saf))
      b.header.slot.val (pre.avail.val.map workReport))
    (hA : Spec.AccTop.ReadyBound (Bridge.Work.paramsOf rp) (Bridge.Acc.accStateOf (accPreR s pre.saf)))
    (hR : Spec.AccTop.ReportsBound (Bridge.Work.paramsOf rp) (pre.avail.val.map workReport))
    (hfree : (Bridge.Acc.accStateOf (accPreR s pre.saf)).pstate.alwaysAcc.size < 2 ^ 32)
    (hres : let P := Bridge.Work.paramsOf rp; let A := Bridge.Acc.accStateOf (accPreR s pre.saf)
      let R := pre.avail.val.map workReport
      SeqCap.AllRes P A.entropy b.header.slot.val (Spec.Acc.accPrep P A b.header.slot.val R).2.2
        (Spec.Acc.accPrep P A b.header.slot.val R).2.1 [] (Spec.Acc.accPrep P A b.header.slot.val R).1
        A.pstate A.pstate.alwaysAcc)
    (hpc : ∀ res, JAM.accumulate (Bridge.Work.paramsOf rp) (Bridge.Acc.accStateOf (accPreR s pre.saf))
        b.header.slot.val (pre.avail.val.map workReport) = .ok res →
      ∀ k a, res.state.pstate.accounts.get? k = some a →
        a.entries.size < Usize.max ∧ a.preimages.size + 256 ≤ Usize.max)
    (hSB : Spec.BlockStats.StatsBound (Bridge.Work.paramsOf rp) (stateOf s))
    (hC : ∀ r ∈ JAM.coreStats (Bridge.Work.paramsOf rp) (b.extrinsic.guarantees.val.map (workReport ·.report))
        (pre.avail.val.map workReport) (b.extrinsic.assurances.val.map (·.bitfield.val)), CFits r)
    (hgo : JAM.orderedUniqByNat (·.report.core) (blockOf b).extrinsic.guarantees = true ∧
      ∀ g ∈ (blockOf b).extrinsic.guarantees, Spec.Reports.LoadOK (Bridge.Work.paramsOf rp) g.report ∧
        g.report.core < (Bridge.Work.paramsOf rp).coreCount ∧
        g.report.digests.length ≤ (Bridge.Work.paramsOf rp).maxPackageItems)
    (hxfit : (blockOf b).extrinsic.encode.length ≤ Usize.max) :
    import.after_guarantees hB kI invI memI rp inv (keptOf s) pre b.header
      (alloc.vec.Vec.deref b.extrinsic.preimages) ticket_count inp ⦃ x =>
      Lifts (fun (st : jam_block.state.State × jam_block.ImportTrace) => (stateOf st.1, importTrace st.2)) x.1
        (Spec.BlockImport.afterGuarantees (Bridge.Work.paramsOf rp) (stateOf s) (blockOf b) p) ∧
      ∀ st, x.1 = .Ok st → StateInvR st.1 ∧ st.2.available = pre.avail ⦄ := by
  unfold import.after_guarantees
  simp only [keptOf]
  step as ⟨e0, he0⟩
  have hcl : jam_collections.SortedMap.Insts.CoreCloneClone.clone jam_collections.U32.Insts.Jam_collectionsKey
      jam_account.ServiceAccount.Insts.CoreCloneClone s.accounts = ok s.accounts :=
    Refines.JamCollections.cloneId_sortedMap jam_collections.U32.Insts.Jam_collectionsKey cloneId_account s.accounts
  rw [hcl]; simp only [bind_ok]
  have hpre : (⟨s.tau, e0, s.ready, s.accumulated, ⟨s.accounts, s.staging, s.auth_queue,
        s.manager, s.assigners, s.delegator, s.registrar, s.always_acc⟩⟩ : jam_accumulate.accumulation.AccState) =
      accPreR s pre.saf := by
    simp only [accPreR, he0]
    congr 1
    rw [getElem!_pos]
  rw [hpre]
  have hbs : (blockOf b).header.slot = b.header.slot.val := rfl
  have hxp : ((blockOf b).extrinsic.preimages.map fun p => (p.requester, p.blob.toList)) =
      (alloc.vec.Vec.deref b.extrinsic.preimages).val.map preimage := by
    simp [blockOf, extrinsicOf, preimageOf, preimage, vblob, alloc.vec.Vec.deref]
  have hd : (alloc.vec.Vec.deref pre.avail).val = pre.avail.val := by simp [alloc.vec.Vec.deref]
  have hpinv : Bridge.Acc.AccStateInv (accPreR s pre.saf) :=
    ⟨hs.ready, hs.accumulated, hs.accounts, hs.alwaysAcc⟩
  step with accumulate_spec_cap invI memI hB Rm hinv hok hHB h64 inv rp (accPreR s pre.saf) b.header.slot
    (alloc.vec.Vec.deref pre.avail) hpinv (by rw [hd]; exact hav) (by rw [hd]; exact hfit) hprep
    (by rw [hd]; exact hg) hA (by rw [hd]; exact hR) ⟨hP.digests, hP.items_pos⟩ hfree (by simp only [hd]; exact hres)
    as ⟨r, inv1, hr⟩
  -- jam-lean's accumulation pre-state
  have hA' := accPre_eq s pre.saf
  rcases r with a1 | e
  · dsimp only at hr ⊢
    obtain ⟨hacc, hainv, hasc⟩ := hr
    rw [hd, hA'] at hacc
    step as ⟨v, hv⟩
    step with Refines.JamHistory.acc_out_root_spec kI hK (alloc.vec.Vec.deref v) as ⟨aroot, haroot⟩
    step with Refines.JamBlock.header_hash_spec hB hHB b.header hhdr as ⟨hh, hhh⟩
    step as ⟨rl, hrl⟩
    step with Refines.JamHistory.recent_history_of_spec (Bridge.Work.paramsOf rp) kI hK rl pre.recent_dagger s.belt _
      (by simp [hrl, Bridge.Work.paramsOf]) hbelt as ⟨rh, belt', hrh2, hrh3, hrhinv⟩
    have hacc0 : JAM.accumulate (Bridge.Work.paramsOf rp) (Bridge.Acc.accStateOf (accPreR s pre.saf))
        b.header.slot.val (pre.avail.val.map workReport) = .ok (Bridge.Acc.accResultOf a1) := by
      rw [hA']; exact hacc
    have hcap := cap_of_bridged _ hainv.2.2.1 256 (hpc _ hacc0)
    step with Refines.JamPreimages.preimages_spec hB hHB s.accounts a1.state.pstate.accounts hs.accounts
      hainv.2.2.1 hcap (alloc.vec.Vec.deref b.extrinsic.preimages) b.header.slot as ⟨r1, hr1, hr1inv⟩
    rcases r1 with a3 | e
    · dsimp only at hr1 hr1inv ⊢
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step with Refines.JamAuthorization.authorizations_spec (Bridge.Work.paramsOf rp) i1 i2
        (alloc.vec.Vec.deref s.auth_pools) (alloc.vec.Vec.deref a1.state.pstate.auth_queue) b.header.slot
        (alloc.vec.Vec.deref inp.used) (by simp [hi1, Bridge.Work.paramsOf]) (by simp [hi2, Bridge.Work.paramsOf])
        as ⟨ap, hap⟩
      simp only [jam_collections.SortedSet.as_slice, bind_ok]
      step as ⟨v1, hv1⟩
      step with Refines.JamCodec.hashSet_from_sorted_spec v1 as ⟨o, ho1, ho2⟩
      have hv1' : v1.val = pre.g_out.reporters.val := by rw [hv1]; simp [alloc.vec.Vec.deref]
      have hasc : (v1.val.map hashList).Pairwise (fun a b => compare a b = .lt) := by
        rw [hv1', hashList_eq_octets32]; exact hrep
      rcases o with _ | r2
      · exact absurd hasc (ho2 rfl)
      obtain ⟨rfl, -⟩ := ho1 _ rfl
      dsimp only
      step as ⟨stats, hstats⟩
      step as ⟨v2, hv2⟩
      -- jam-lean's validator-statistics input
      have hdr : ∀ {α} (v : alloc.vec.Vec α), (alloc.vec.Vec.deref v).val = v.val := by
        intro α v; simp [alloc.vec.Vec.deref]
      have hvin : Refines.JamStatistics.vInput s.tau b.header.slot (alloc.vec.Vec.deref inp.assurers)
          b.header.author_index ticket_count (alloc.vec.Vec.deref b.extrinsic.preimages)
          (alloc.vec.Vec.deref v2) r2 =
          { priorSlot := (stateOf s).tau, slot := (blockOf b).header.slot,
            author := (blockOf b).header.authorIndex, ticketCount := (blockOf b).extrinsic.tickets.length,
            preimages := (blockOf b).extrinsic.preimages.map fun p => (p.requester, p.blob.toList),
            assurers := (blockOf b).extrinsic.assurances.map (·.assurer),
            activeEd := (Bridge.JamSafrole.state pre.saf).active.map JAM.ValidatorKey.ed,
            reporters := (reportsOutput pre.g_out).reporters } := by
        rw [hxp]
        simp only [Refines.JamStatistics.vInput, htc]
        have hal : (alist : Std.Array U8 32#usize → List UInt8) = hashList := funext alist_eq_hashList
        simp only [JAM.ValidatorStatsInput.mk.injEq]
        rw [hal] at hv2
        have hed : (alloc.vec.Vec.deref v2).val.map hashList =
            (Bridge.JamSafrole.state pre.saf).active.map JAM.ValidatorKey.ed := by
          rw [hdr v2, hv2, hdr pre.saf.active]
          simp [Bridge.JamSafrole.state, hal]
        and_intros
        all_goals first
          | rfl
          | trivial
          | (simp [blockOf, extrinsicOf]; done)
          | (simp [alloc.vec.Vec.deref, hinp.2.2.2.1, blockOf, extrinsicOf, assurance]; done)
          | exact hed
          | (simp only [hashSet, reportsOutput, sortedSet, hv1', hashList_eq_octets32]; done)
      have hpok := Spec.BlockStats.preimages_ok hr1.symm
      have hfitV := vfits_of (Bridge.Work.paramsOf rp) (by simp [Bridge.Work.paramsOf]; scalar_tac) hP.tickets
        (stateOf s) hSB (Refines.JamStatistics.vInput s.tau b.header.slot (alloc.vec.Vec.deref inp.assurers)
          b.header.author_index ticket_count (alloc.vec.Vec.deref b.extrinsic.preimages)
          (alloc.vec.Vec.deref v2) r2)
        ⟨hslot, by simp only [Refines.JamStatistics.vInput]; omega, hpok.1, hpok.2⟩ rfl
        (by simp only [Refines.JamStatistics.vInput]; scalar_tac)
      step with Refines.JamStatistics.validator_stats_spec (Bridge.Work.paramsOf rp) rp.epoch_len
        (alloc.vec.Vec.deref s.val_stats) (alloc.vec.Vec.deref s.val_stats_last) s.tau b.header.slot
        (alloc.vec.Vec.deref inp.assurers) b.header.author_index ticket_count
        (alloc.vec.Vec.deref b.extrinsic.preimages) (alloc.vec.Vec.deref v2) r2
        (by simp [Bridge.Work.paramsOf]) as ⟨o1, ho1⟩
      rw [hdr, hdr] at ho1
      rcases o1 with _ | ⟨vs, vl⟩
      · exact absurd hfitV ho1
      obtain ⟨hvs, hvl⟩ := ho1
      dsimp only
      step as ⟨i3, hi3⟩
      step with Refines.JamStatistics.core_stats_spec (Bridge.Work.paramsOf rp) i3
        (alloc.vec.Vec.deref inp.incoming) (alloc.vec.Vec.deref pre.avail) (alloc.vec.Vec.deref inp.bitfields)
        (by simp [hi3, Bridge.Work.paramsOf]) as ⟨o2, ho2⟩
      have hinc : (alloc.vec.Vec.deref inp.incoming).val.map workReport =
          b.extrinsic.guarantees.val.map (workReport ·.report) := by
        rw [hdr, hinp.2.2.1, List.map_map]; rfl
      have hbf : (alloc.vec.Vec.deref inp.bitfields).val.map (·.val) =
          b.extrinsic.assurances.val.map (·.bitfield.val) := by
        rw [hdr, hinp.2.2.2.2, List.map_map]; rfl
      rw [hinc, hbf, hdr] at ho2
      rcases o2 with _ | c
      · exact absurd hC ho2
      dsimp only
      step with Refines.JamStatistics.service_stats_spec h64 (alloc.vec.Vec.deref inp.incoming)
        (alloc.vec.Vec.deref b.extrinsic.preimages) (alloc.vec.Vec.deref stats) as ⟨o3, ho3⟩
      have hstw : (alloc.vec.Vec.deref stats).val.map Bridge.Work.accStatOf = (Bridge.Acc.accResultOf a1).stats := by
        rw [hdr, hstats, hdr, List.map_map]; rfl
      rw [hinc, hstw, hdr] at ho3
      rcases o3 with _ | m
      · have hsf := sfits_of _ hP.serviceLim b hgo hxfit (alloc.vec.Vec.deref stats).val
        rw [hstw] at hsf
        exact absurd hsf ho3
      obtain ⟨hm, hminv⟩ := ho3
      dsimp only
      simp only [WP.spec_ok]
      refine ⟨?_, ?_⟩
      swap
      · rintro st hst
        cases hst
        exact ⟨⟨hr1inv a3 rfl, hainv.2.2.2, hminv, hpsi, hro, hrhinv hrd, hainv.1, hainv.2.1⟩, rfl⟩
      show Spec.BlockImport.afterGuarantees _ _ _ _ = _
      simp only [Spec.BlockImport.afterGuarantees, hp3, hp4, hbs, hxp]
      rw [hacc]
      dsimp only [Except.mapError, Bind.bind, Except.bind, Bridge.Acc.accResultOf]
      have hsa : (stateOf s).accounts = Bridge.Account.accountsOf s.accounts := rfl
      have hpa : (Bridge.Acc.accStateOf a1.state).pstate.accounts =
          Bridge.Account.accountsOf a1.state.pstate.accounts := rfl
      rw [hsa, hpa, ← hr1]
      dsimp only [preimagesResult, Pure.pure, Except.pure]
      simp only [Except.ok.injEq, Prod.mk.injEq]
      have h1 : (alist : Std.Array U8 336#usize → List UInt8) = Bridge.Acc.octetsOf := funext alist_eq_octetsOf
      have h2 : (hashList : Std.Array U8 32#usize → List UInt8) = Bridge.Acc.octetsOf :=
        funext fun x => by rw [← alist_eq_hashList, alist_eq_octetsOf]
      have hq : (Bridge.Acc.accStateOf a1.state).pstate.authQueue = pools a1.state.pstate.auth_queue.val := by
        simp only [Bridge.Acc.accStateOf, Bridge.Acc.partialStateOf, pools, hashes, h2]
      have hstg : (Bridge.Acc.accStateOf a1.state).pstate.staging = a1.state.pstate.staging.val.map alist := by
        simp only [Bridge.Acc.accStateOf, Bridge.Acc.partialStateOf, h1]
      have hused : (alloc.vec.Vec.deref inp.used).val.map usedAuth =
          (blockOf b).extrinsic.guarantees.map (fun g => (g.report.core, g.report.authorizerHash.toList)) := by
        rw [hdr, hinp.2.1]; simp [blockOf, extrinsicOf, guarantee, usedAuth, Inputs.usedOf, workReport, hashList]
      have hout : (alloc.vec.Vec.deref v).val.map History.accOutput = a1.outputs.val.map Bridge.Acc.outputOf := by
        rw [hdr, hv, hdr, List.map_map]
        refine List.map_congr_left fun x _ => ?_
        simp [History.accOutput, Bridge.Acc.outputOf, h2]
      have hhi : History.historyInput
            { header_hash := hh, parent_state_root := b.header.prior_state_root,
              acc_root := aroot, slot := b.header.slot, reported := inp.reported } =
          { headerHash := (blockOf b).header.hash,
            parentStateRoot := ByteArray.toList (blockOf b).header.priorStateRoot,
            accRoot := JAM.accOutRoot (a1.outputs.val.map Bridge.Acc.outputOf), slot := b.header.slot.val,
            reported := (blockOf b).extrinsic.guarantees.map fun g =>
              (ByteArray.toList g.report.spec.packageHash, ByteArray.toList g.report.spec.segmentRoot) } := by
        simp only [History.historyInput, JAM.HistoryInput.mk.injEq]
        refine ⟨by rw [hashList_eq_octets32, hhh]; rfl, by simp [blockOf, header, hashList], by rw [haroot, hout],
          trivial, ?_⟩
        rw [hinp.1]
        simp [blockOf, extrinsicOf, guarantee, History.reported, Inputs.repOf, workReport, hashList,
          availabilitySpec, Function.comp_def]
      rw [hhi, ← hp1] at hrh2 hrh3
      rw [hvin, hxp, ← hp5] at hvs hvl
      have hg1 : (blockOf b).extrinsic.guarantees.map (·.report) =
          b.extrinsic.guarantees.val.map (workReport ·.report) := by
        simp [blockOf, extrinsicOf, guarantee]
      have hg2 : (blockOf b).extrinsic.assurances.map (·.bitfield) =
          b.extrinsic.assurances.val.map (·.bitfield.val) := by
        simp [blockOf, extrinsicOf, assurance]
      refine ⟨?_, ?_⟩
      · simp only [stateOf, JAM.State.mk.injEq]
        and_intros
        all_goals first
          | rfl
          | trivial
          | exact hstg
          | exact hq
          | (rw [hq, hap, hdr, hdr, hused]; done)
          | exact hrh2.symm
          | exact hrh3.symm
          | (rw [hp5]; rfl)
          | exact hp2
          | exact hvs.symm
          | exact hvl.symm
          | (rw [← hrh2, ← hrh3])
          | (rw [hg1, hg2]; exact ho2.symm)
          | (rw [hg1, hm, hdr]; rfl)
          | (rw [hrh2, hrh3]; done)
      · simp only [importTrace, JAM.ImportTrace.mk.injEq]
        and_intros
        all_goals first | rfl | trivial | (rw [← hashList_eq_octets32, haroot, hout]; done)
    · dsimp only
      simp only [WP.spec_ok]
      refine ⟨?_, fun st hst => by cases hst⟩
      refine ⟨_, rfl, ?_⟩
      simp only [Spec.BlockImport.afterGuarantees, hp3, hp4, hbs, hxp]
      rw [hacc]
      simp only [preimagesResult] at hr1
      dsimp only [Except.mapError, Bind.bind, Except.bind, Bridge.Acc.accResultOf]
      have hsa : (stateOf s).accounts = Bridge.Account.accountsOf s.accounts := rfl
      have hpa : (Bridge.Acc.accStateOf a1.state).pstate.accounts =
          Bridge.Account.accountsOf a1.state.pstate.accounts := rfl
      rw [hsa, hpa, ← hr1]
  · dsimp only at hr ⊢
    simp only [WP.spec_ok]
    refine ⟨?_, fun st hst => by cases hst⟩
    simp only [hd] at hr
    rw [hA'] at hr
    refine ⟨_, rfl, ?_⟩
    simp only [Spec.BlockImport.afterGuarantees, hp3, hp4, hbs]
    rw [hr]; rfl

open Refines.JamAccumulate Refines.JamAccumulate.Stf Refines.JamAccumulate.StfCap Bridge.Block Bridge.JamCollections in
/-- `after_guarantees_spec_tr` without the trace conjunct (the original statement). -/
theorem after_guarantees_spec {H K I M : Type} (hB : jam_hash.Blake2b256 H)
    (kI : jam_hash.Keccak256 K) (invI : jam_accumulate.invoke.Invoke I M) (memI : jam_pvm.mem.Mem M)
    (Rm : M → PVM.Memory → Prop) (hinv : InvokeRefinesInv invI Rm) (hok : Bridge.Pvm.MemOK memI Rm)
    (hHB : HashRefines hB.hash256) (hK : KeccakRefines kI.keccak256)
    (h64 : 2 ^ 32 < Usize.max)
    (rp : jam_work.Params) (hP : Refines.JamBlock.ParamsOK (Bridge.Work.paramsOf rp)) (inv : I)
    (s : jam_block.state.State) (b : jam_codec.Block) (hs : StateInvR s)
    (inp : import.Inputs)
    (hinp : inp.reported.val = b.extrinsic.guarantees.val.map Inputs.repOf ∧
      inp.used.val = b.extrinsic.guarantees.val.map Inputs.usedOf ∧
      inp.incoming.val = b.extrinsic.guarantees.val.map (·.report) ∧
      inp.assurers.val = b.extrinsic.assurances.val.map (·.assurer) ∧
      inp.bitfields.val = b.extrinsic.assurances.val.map (·.bitfield))
    (ticket_count : U64) (htc : ticket_count.val = b.extrinsic.tickets.val.length)
    (pre : import.Pre) (p : Spec.BlockImport.Pre)
    (hp1 : p.recentDagger = pre.recent_dagger.val.map recentBlock)
    (hp2 : p.dOut.state = disputesState pre.psi)
    (hp3 : p.saf' = Bridge.JamSafrole.state pre.saf)
    (hp4 : p.avail = pre.avail.val.map workReport)
    (hp5 : p.gOut = reportsOutput pre.g_out)
    -- postconditions of the earlier stages
    (hpsi : Bridge.StateInv pre.psi) (hro : RhoInv pre.g_out.assignments.val)
    (hrep : SetInv octets32 pre.g_out.reporters)
    (hrd : ∀ x ∈ pre.recent_dagger.val, MapInv octets32 x.reported)
    (hav : ∀ r ∈ pre.avail.val, ReportSorted r)
    (hslot : s.tau.val < b.header.slot.val)
    (htk : b.extrinsic.tickets.val.length ≤ (Bridge.Work.paramsOf rp).maxBlockTickets)
    -- component hypotheses
    (hhdr : (header b.header).encode.length ≤ Usize.max)
    (hbelt : s.belt.length < Usize.max)
    (hfit : Spec.Acc.AccFits (Bridge.Work.paramsOf rp) (Bridge.Acc.accStateOf (accPreR s pre.saf))
      b.header.slot.val (pre.avail.val.map workReport))
    (hprep : PrepCap (accPreR s pre.saf) (alloc.vec.Vec.deref pre.avail))
    (hg : AccGasBound (Bridge.Work.paramsOf rp) (Bridge.Acc.accStateOf (accPreR s pre.saf))
      b.header.slot.val (pre.avail.val.map workReport))
    (hA : Spec.AccTop.ReadyBound (Bridge.Work.paramsOf rp) (Bridge.Acc.accStateOf (accPreR s pre.saf)))
    (hR : Spec.AccTop.ReportsBound (Bridge.Work.paramsOf rp) (pre.avail.val.map workReport))
    (hfree : (Bridge.Acc.accStateOf (accPreR s pre.saf)).pstate.alwaysAcc.size < 2 ^ 32)
    (hres : let P := Bridge.Work.paramsOf rp; let A := Bridge.Acc.accStateOf (accPreR s pre.saf)
      let R := pre.avail.val.map workReport
      SeqCap.AllRes P A.entropy b.header.slot.val (Spec.Acc.accPrep P A b.header.slot.val R).2.2
        (Spec.Acc.accPrep P A b.header.slot.val R).2.1 [] (Spec.Acc.accPrep P A b.header.slot.val R).1
        A.pstate A.pstate.alwaysAcc)
    (hpc : ∀ res, JAM.accumulate (Bridge.Work.paramsOf rp) (Bridge.Acc.accStateOf (accPreR s pre.saf))
        b.header.slot.val (pre.avail.val.map workReport) = .ok res →
      ∀ k a, res.state.pstate.accounts.get? k = some a →
        a.entries.size < Usize.max ∧ a.preimages.size + 256 ≤ Usize.max)
    (hSB : Spec.BlockStats.StatsBound (Bridge.Work.paramsOf rp) (stateOf s))
    (hC : ∀ r ∈ JAM.coreStats (Bridge.Work.paramsOf rp) (b.extrinsic.guarantees.val.map (workReport ·.report))
        (pre.avail.val.map workReport) (b.extrinsic.assurances.val.map (·.bitfield.val)), CFits r)
    (hgo : JAM.orderedUniqByNat (·.report.core) (blockOf b).extrinsic.guarantees = true ∧
      ∀ g ∈ (blockOf b).extrinsic.guarantees, Spec.Reports.LoadOK (Bridge.Work.paramsOf rp) g.report ∧
        g.report.core < (Bridge.Work.paramsOf rp).coreCount ∧
        g.report.digests.length ≤ (Bridge.Work.paramsOf rp).maxPackageItems)
    (hxfit : (blockOf b).extrinsic.encode.length ≤ Usize.max) :
    import.after_guarantees hB kI invI memI rp inv (keptOf s) pre b.header
      (alloc.vec.Vec.deref b.extrinsic.preimages) ticket_count inp ⦃ x =>
      Lifts (fun (st : jam_block.state.State × jam_block.ImportTrace) => (stateOf st.1, importTrace st.2)) x.1
        (Spec.BlockImport.afterGuarantees (Bridge.Work.paramsOf rp) (stateOf s) (blockOf b) p) ∧
      ∀ st, x.1 = .Ok st → StateInvR st.1 ⦄  :=
  WP.spec_mono (after_guarantees_spec_tr hB kI invI memI Rm hinv hok hHB hK h64 rp hP inv s b hs inp hinp ticket_count htc pre p hp1 hp2 hp3 hp4 hp5 hpsi hro hrep hrd hav hslot htk hhdr hbelt hfit hprep hg hA hR hfree hres hpc hSB hC hgo hxfit) (fun _ h => ⟨h.1, fun st hst => (h.2 st hst).1⟩)

end Refines.JamBlock.StagesPost
