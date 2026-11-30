import Spec.JamAccumulate.Fits
import Spec.JamAccumulate.Accumulation

/-! # jam-lean's accumulation STF in three parts

`JAM.accumulate` is its setup (`Spec.Acc.accPrep`), one run of $\Delta_+$ (`JAM.accSeq`), and the pure
finish `accFinish`: the statistics, the last-accumulation slots, ξ′, ω′ and θ′ (`accumulate_eq`). The
refinement proof of the Rust STF (`Refines/JamAccumulate/Stf.lean`) uses jam-lean's `accumulate` only
through this lemma. -/

namespace Spec.AccTop

open JAM

/-- $\mathbf{R}^Q$, the new reports with dependencies (the `let rQ` of `JAM.accumulate`). -/
def rQOf (pre : AccState) (reports : List WorkReport) : List ReadyEntry :=
  editQueue ((reports.filter fun r => !(r.context.prerequisites.isEmpty ∧ r.segmentRootLookup.isEmpty)).map
    deps) (pre.accumulated.foldl .union ∅)

/-- The statistics $\mathbf{S}$ of the accounted reports, transfers and gas uses. -/
def statsOf (accounted : List WorkReport) (t : List DeferredTransfer) (u : List (Nat × Nat)) :
    List (Nat × AccStat) :=
  let svcs := ((accounted.flatMap fun w => w.digests.map (·.service)) ++ t.map (·.dest) ++ u.map (·.1)).eraseDups.mergeSort
  svcs.filterMap fun s =>
    let N : Nat := (accounted.flatMap fun w => w.digests.filter (·.service == s)).length
    let T : Nat := (t.filter (·.dest == s)).length
    let G : Nat := ((u.filter (·.1 == s)).map (·.2)).sum
    if N = 0 ∧ T = 0 ∧ G = 0 then none else some (s, (N, T, G))

/-- The finish of `JAM.accumulate`, after $\Delta_+$ returned $(n, \mathbf{e}', \mathbf{b}, \mathbf{u}, \mathbf{t})$. -/
def accFinish (params : Params) (pre : AccState) (slot : Nat) (reports rStar : List WorkReport)
    (n : Nat) (e' : PartialState) (b : List (Nat × List UInt8)) (u : List (Nat × Nat))
    (t : List DeferredTransfer) : AccResult :=
  let E := params.epochLen
  let m := slot % E
  let rQ := rQOf pre reports
  let accounted := rStar.take n
  let stats := statsOf accounted t u
  let accounts := stats.foldl (fun (d : Accounts) (s, _) =>
    match d.get? s with
    | some a => d.insert s { a with lastAcc := slot }
    | none => d) e'.accounts
  let newAcc := pkgs accounted
  let accumulated := pre.accumulated.drop 1 ++ [newAcc]
  let ready := (List.range E).map fun idx =>
    let i := (m + E - idx) % E
    if i = 0 then editQueue rQ newAcc
    else if i < slot - pre.slot then []
    else editQueue (pre.ready.getD idx []) newAcc
  let theta := (Std.ExtTreeSet.ofList b : Provisions).toList
  { state := { slot, entropy := pre.entropy, ready, accumulated, pstate := { e' with accounts } },
    stats, outputs := theta }

/-- **`JAM.accumulate` is its setup, one $\Delta_+$, and the finish.** -/
theorem accumulate_eq (params : Params) (pre : AccState) (slot : Nat) (reports : List WorkReport) :
    accumulate params pre slot reports =
      (accSeq params pre.entropy slot (Spec.Acc.accPrep params pre slot reports).2.2
          (Spec.Acc.accPrep params pre slot reports).2.1 [] (Spec.Acc.accPrep params pre slot reports).1
          pre.pstate pre.pstate.alwaysAcc).bind fun x =>
        .ok (accFinish params pre slot reports (Spec.Acc.accPrep params pre slot reports).1
          x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  unfold accumulate accFinish Spec.Acc.accPrep rQOf statsOf
  simp only [bind, Except.bind]
  split <;> rfl

/-! ## The ready queue stays bounded -/

theorem editQueue_length_le (r : List ReadyEntry) (x : OctetSet) : (editQueue r x).length ≤ r.length := by
  rw [Spec.Acc.editQueue_eq, List.length_map]; exact List.length_filter_le _ _

theorem rQOf_length_le (pre : AccState) (reports : List WorkReport) : (rQOf pre reports).length ≤ reports.length := by
  unfold rQOf
  exact Nat.le_trans (editQueue_length_le _ _) (by rw [List.length_map]; exact List.length_filter_le _ _)

/-- **Each slot of ω′ holds at most `k` entries** when each slot of ω does and the block has at most `k`
    newly available reports. -/
theorem accFinish_ready_bound (params : Params) (pre : AccState) (slot : Nat) (reports rStar : List WorkReport)
    (n : Nat) (e' : PartialState) (b : List (Nat × List UInt8)) (u : List (Nat × Nat)) (t : List DeferredTransfer)
    (k : Nat) (hrep : reports.length ≤ k) (hpre : ∀ q ∈ pre.ready, q.length ≤ k) :
    ∀ q ∈ (accFinish params pre slot reports rStar n e' b u t).state.ready, q.length ≤ k := by
  intro q hq
  simp only [accFinish, List.mem_map] at hq
  obtain ⟨idx, -, rfl⟩ := hq
  split
  · exact Nat.le_trans (editQueue_length_le _ _) (Nat.le_trans (rQOf_length_le _ _) hrep)
  · split
    · simp
    · refine Nat.le_trans (editQueue_length_le _ _) ?_
      rw [List.getD_eq_getElem?_getD]
      cases h : pre.ready[idx]? with
      | none => simp
      | some q => exact hpre q (List.mem_of_getElem? h)

/-- ω′ has exactly `E` slots. -/
theorem accFinish_ready_length (params : Params) (pre : AccState) (slot : Nat) (reports rStar : List WorkReport)
    (n : Nat) (e' : PartialState) (b : List (Nat × List UInt8)) (u : List (Nat × Nat)) (t : List DeferredTransfer) :
    (accFinish params pre slot reports rStar n e' b u t).state.ready.length = params.epochLen := by
  simp [accFinish]

end Spec.AccTop
