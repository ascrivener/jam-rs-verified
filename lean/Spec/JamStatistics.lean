import JAM.Statistics

/-! # Characterisations of jam-lean's statistics (GP v0.8.1 §13)

The refinement proofs in `Refines/JamStatistics.lean` use only the lemmas here, never jam-lean's
definitions directly. -/

namespace Spec.Statistics

/-- Membership in a set built from a list is membership in the list. -/
theorem octetSet_contains_ofList (l : List (List UInt8)) (x : List UInt8) :
    (Std.ExtTreeSet.ofList l : JAM.OctetSet).contains x = l.contains x :=
  Std.ExtTreeSet.contains_ofList

/-- $\pi_V^\dagger$'s entry for validator $v$: its assurance credited if some assurance is by $v$. -/
def daggerOne (assurers : List Nat) (v : Nat) (r : JAM.ValidatorRecord) : JAM.ValidatorRecord :=
  { r with assurances := r.assurances + if assurers.contains v then 1 else 0 }

/-- $\pi'_V[v]$ from its $\pi_V^\ddagger$ entry $r$ (GP §13.1). -/
def creditOne (i : JAM.ValidatorStatsInput) (v : Nat) (r : JAM.ValidatorRecord) :
    JAM.ValidatorRecord :=
  let a := v = i.author
  { r with
    blocks := r.blocks + if a then 1 else 0
    tickets := r.tickets + if a then i.ticketCount else 0
    preimages := r.preimages + if a then i.preimages.length else 0
    preimagesSize := r.preimagesSize + if a then (i.preimages.map (·.2.length)).sum else 0
    guarantees := r.guarantees + if i.reporters.contains (i.activeEd.getD v []) then 1 else 0 }

/-- The validator update (GP §13.1): within an epoch, $\pi'_V[v]$ credits $\pi_V^\dagger[v]$ (zero
    past its end) and $\pi'_L = \pi_L$; on an epoch change, $\pi'_V[v]$ credits a zero record and
    $\pi'_L = \pi_V^\dagger$. $|\pi'_V| = |\kappa'|$. -/
theorem validatorStats_eq (params : JAM.Params) (curr last : List JAM.ValidatorRecord)
    (i : JAM.ValidatorStatsInput) :
    JAM.validatorStats params curr last i =
      if i.priorSlot / params.epochLen = i.slot / params.epochLen then
        ((List.range i.activeEd.length).map fun v =>
            creditOne i v (((curr.mapIdx fun v r => daggerOne i.assurers v r)).getD v {}),
          last)
      else
        ((List.range i.activeEd.length).map fun v => creditOne i v {},
          curr.mapIdx fun v r => daggerOne i.assurers v r) := by
  unfold JAM.validatorStats
  split
  · rfl
  · simp only [Prod.mk.injEq]
    refine ⟨?_, rfl⟩
    apply List.map_congr_left
    intro v hv
    have hv' : v < i.activeEd.length := List.mem_range.mp hv
    simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, hv', if_true, Option.getD_some]
    rfl

/-- $\sum (\mathbf{d}_u, \mathbf{d}_i, \mathbf{d}_x, \mathbf{d}_z, \mathbf{d}_e)$ over digests, as `digestTotals` has them. -/
theorem digestTotals_eq (ds : List JAM.WorkDigest) :
    JAM.digestTotals ds =
      { n := ds.length, gasUsed := (ds.map (·.gasUsed)).sum, imports := (ds.map (·.importCount)).sum,
        xtCount := (ds.map (·.extrinsicCount)).sum, xtSize := (ds.map (·.extrinsicSize)).sum,
        exports := (ds.map (·.exportCount)).sum } := rfl

/-- $\pi'_C$ (GP §13.2), core by core. -/
theorem coreStats_eq (params : JAM.Params) (incoming available : List JAM.WorkReport)
    (bitfields : List (List Bool)) :
    JAM.coreStats params incoming available bitfields =
      (List.range params.coreCount).map fun c =>
        let ds := (incoming.filter (·.core == c)).flatMap (·.digests)
        { imports := (ds.map (·.importCount)).sum, xtCount := (ds.map (·.extrinsicCount)).sum,
          xtSize := (ds.map (·.extrinsicSize)).sum, exports := (ds.map (·.exportCount)).sum,
          gasUsed := (ds.map (·.gasUsed)).sum,
          bundleLen := ((incoming.filter (·.core == c)).map (·.spec.bundleLength)).sum,
          daLoad := ((available.filter (·.core == c)).map fun r =>
            r.spec.bundleLength + JAM.Constants.Csegmentsize * ((r.spec.segmentCount * 65 + 63) / 64)).sum,
          popularity := (bitfields.map fun f => if f.getD c false then 1 else 0).sum } := rfl

open JAM in
theorem nodup_eraseDups' : ∀ (l : List Nat), l.eraseDups.Nodup
  | [] => List.nodup_nil
  | a :: as => by
    rw [List.eraseDups_cons]
    refine List.nodup_cons.mpr ⟨?_, nodup_eraseDups' _⟩
    rw [List.mem_eraseDups]; simp
termination_by l => l.length
decreasing_by simp_wf; exact Nat.lt_succ_of_le (List.length_filter_le _ _)

open JAM in
/-- One service's record in jam-lean's `serviceStats`. -/
def servRec (incoming : List WorkReport) (preimages : List (Nat × List UInt8))
    (acc : List (Nat × AccStat)) (s : Nat) : ServiceRecord :=
  let ds := (incoming.flatMap (·.digests)).filter (·.service == s)
  let ps := preimages.filter (·.1 == s)
  { provided := (ps.length, (ps.map fun p => p.2.length).sum),
    refinement := (ds.length, (ds.map (·.gasUsed)).sum),
    imports := (ds.map (·.importCount)).sum, xtCount := (ds.map (·.extrinsicCount)).sum,
    xtSize := (ds.map (·.extrinsicSize)).sum, exports := (ds.map (·.exportCount)).sum,
    accumulation := (acc.lookup s).getD (0, 0, 0) }

open JAM in
/-- $\pi'_S$ (GP v0.8.1 §13.2) by lookup: a service has a record exactly when it is in
    $\mathbf{s}^R \cup \mathbf{s}^P \cup \mathcal{K}(\mathbf{S})$, and the record is `servRec`. -/
theorem serviceStats_getElem? (incoming : List WorkReport) (preimages : List (Nat × List UInt8))
    (acc : List (Nat × AccStat)) (s : Nat) :
    (serviceStats incoming preimages acc)[s]? =
      if s ∈ (incoming.flatMap (·.digests)).map (·.service) ++ preimages.map (·.1) ++ acc.map (·.1)
      then some (servRec incoming preimages acc s) else none := by
  unfold serviceStats
  simp only
  split
  · rename_i h
    apply Std.ExtTreeMap.getElem?_ofList_of_mem (k := s) Std.ReflCmp.compare_self
    · rw [List.pairwise_map]
      refine (nodup_eraseDups' _).imp ?_
      intro a b hab hc
      exact hab (Std.LawfulEqCmp.eq_of_compare hc)
    · exact List.mem_map.mpr ⟨s, List.mem_eraseDups.mpr h, rfl⟩
  · rename_i h
    apply Std.ExtTreeMap.getElem?_ofList_of_contains_eq_false
    rw [List.map_map]
    simp only [Function.comp_def, List.map_id', List.contains_eq_any_beq, List.any_eq_false, beq_iff_eq]
    intro x hx hxs
    subst hxs
    exact h (List.mem_eraseDups.mp hx)

/-- $\mathsf{W}_G$, the segment size. -/
theorem segmentsize_eq : JAM.Constants.Csegmentsize = 4104 := rfl

end Spec.Statistics
