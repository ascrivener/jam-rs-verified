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

theorem editQueue_fst_mem {r : List ReadyEntry} {x : OctetSet} {e : ReadyEntry} (he : e ∈ editQueue r x) :
    ∃ e₀ ∈ r, e₀.1 = e.1 := by
  rw [Spec.Acc.editQueue_eq, List.mem_map] at he
  obtain ⟨e₀, h₀, rfl⟩ := he
  exact ⟨e₀, (List.mem_filter.mp h₀).1, rfl⟩

/-- **Every report queued in ω′ satisfies `Q`** when every report of the block and every report queued in
    ω does. -/
theorem accFinish_ready_all (params : Params) (pre : AccState) (slot : Nat) (reports rStar : List WorkReport)
    (n : Nat) (e' : PartialState) (b : List (Nat × List UInt8)) (u : List (Nat × Nat)) (t : List DeferredTransfer)
    (Q : WorkReport → Prop) (hrep : ∀ r ∈ reports, Q r) (hpre : ∀ q ∈ pre.ready, ∀ e ∈ q, Q e.1) :
    ∀ q ∈ (accFinish params pre slot reports rStar n e' b u t).state.ready, ∀ e ∈ q, Q e.1 := by
  intro q hq e he
  simp only [accFinish, List.mem_map] at hq
  obtain ⟨idx, -, rfl⟩ := hq
  split at he
  · obtain ⟨e₁, h₁, hq₁⟩ := editQueue_fst_mem he
    obtain ⟨e₂, h₂, hq₂⟩ := editQueue_fst_mem h₁
    rw [List.mem_map] at h₂
    obtain ⟨r, hr, rfl⟩ := h₂
    rw [← hq₁, ← hq₂]
    exact hrep r ((List.mem_filter.mp hr).1)
  · split at he
    · simp at he
    · obtain ⟨e₁, h₁, hq₁⟩ := editQueue_fst_mem he
      rw [← hq₁]
      rw [List.getD_eq_getElem?_getD] at h₁
      cases h : pre.ready[idx]? with
      | none => simp [h] at h₁
      | some q => rw [h] at h₁; exact hpre q (List.mem_of_getElem? h) e₁ h₁

/-- ω′ has exactly `E` slots. -/
theorem accFinish_ready_length (params : Params) (pre : AccState) (slot : Nat) (reports rStar : List WorkReport)
    (n : Nat) (e' : PartialState) (b : List (Nat × List UInt8)) (u : List (Nat × Nat)) (t : List DeferredTransfer) :
    (accFinish params pre slot reports rStar n e' b u t).state.ready.length = params.epochLen := by
  simp [accFinish]

/-! ## The statistics' digest counts are bounded by the reports and the ready queue -/

/-- The total weight `f` of a list of reports. -/
def wsum (f : WorkReport → Nat) (l : List WorkReport) : Nat := (l.map f).sum

theorem wsum_append (f : WorkReport → Nat) (a b : List WorkReport) : wsum f (a ++ b) = wsum f a + wsum f b := by
  simp [wsum]

theorem wsum_filter_add (f : WorkReport → Nat) (p : WorkReport → Bool) (l : List WorkReport) :
    wsum f (l.filter p) + wsum f (l.filter fun x => !p x) = wsum f l := by
  induction l with
  | nil => simp [wsum]
  | cons a l ih =>
    simp only [wsum] at ih ⊢
    by_cases h : p a <;> simp [h] <;> omega

theorem wsum_sublist (f : WorkReport → Nat) {a b : List WorkReport} (h : a.Sublist b) : wsum f a ≤ wsum f b := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons x _ ih => simp only [wsum, List.map_cons, List.sum_cons] at ih ⊢; omega
  | cons_cons x _ ih => simp only [wsum, List.map_cons, List.sum_cons] at ih ⊢; omega

theorem editQueue_wsum_le (f : WorkReport → Nat) (r : List ReadyEntry) (x : OctetSet) :
    wsum f ((editQueue r x).map (·.1)) ≤ wsum f (r.map (·.1)) := by
  rw [Spec.Acc.editQueue_eq, List.map_map]
  have hm : ((fun x : ReadyEntry => x.1) ∘ fun e : ReadyEntry => (e.1, e.2.diff x)) = fun e => e.1 := rfl
  refine Nat.le_trans (Nat.le_of_eq ?_) (wsum_sublist f ((List.filter_sublist (p := fun e : ReadyEntry =>
    !x.contains e.1.pkg) (l := r)).map (·.1)))
  rfl

/-- The ready reports and what `editQueue` keeps, by a set containing every ready report's package,
    together weigh at most the queue. -/
theorem ready_edit_wsum_le (f : WorkReport → Nat) (S : OctetSet) (r : List ReadyEntry)
    (hS : ∀ e ∈ r, e.2.isEmpty = true → S.contains e.1.pkg = true) :
    wsum f (r.filterMap fun (w, d) => if d.isEmpty then some w else none) +
      wsum f ((editQueue r S).map (·.1)) ≤ wsum f (r.map (·.1)) := by
  rw [Spec.Acc.editQueue_eq, List.map_map]
  induction r with
  | nil => simp [wsum]
  | cons e r ih =>
    have ih := ih (fun e' he' => hS e' (List.mem_cons_of_mem _ he'))
    obtain ⟨w, d⟩ := e
    simp only [wsum, List.filterMap_cons, List.filter_cons, List.map_cons, List.sum_cons] at ih ⊢
    by_cases hd : d.isEmpty = true
    · have hc := hS (w, d) List.mem_cons_self hd
      simp only [hd, hc, ite_true, Bool.not_true, Bool.false_eq_true, ite_false, List.map_cons,
        List.sum_cons] at ih ⊢
      omega
    · simp only [hd, Bool.false_eq_true, ite_false] at ih ⊢
      split <;> (try simp only [List.map_cons, List.sum_cons, Function.comp_apply] at ih ⊢) <;> omega

/-- **$Q$ emits no more weight than its queue holds.** -/
theorem readyOrder_wsum_le (f : WorkReport → Nat) (r : List ReadyEntry) :
    wsum f (readyOrder r) ≤ wsum f (r.map (·.1)) := by
  induction h : r.length using Nat.strongRecOn generalizing r with
  | _ n ih =>
    rw [readyOrder]
    split
    · simp [wsum]
    · rename_i w ws hg
      have hlt := editQueue_length_lt r (w :: ws) hg (List.cons_ne_nil w ws)
      have hrec := ih _ (h ▸ hlt) (editQueue r (pkgs (w :: ws))) rfl
      have hS : ∀ e ∈ r, e.2.isEmpty = true → (pkgs (w :: ws)).contains e.1.pkg = true := by
        intro e he hd
        simp only [pkgs, Std.ExtTreeSet.contains_ofList]
        refine List.elem_iff.mpr (List.mem_map_of_mem ?_)
        rw [← hg, List.mem_filterMap]
        exact ⟨e, he, by obtain ⟨w', d'⟩ := e; simp_all⟩
      have hre := ready_edit_wsum_le f (pkgs (w :: ws)) r hS
      rw [hg] at hre
      rw [wsum_append]
      omega

theorem rStar_wsum_le (f : WorkReport → Nat) (p : WorkReport → Bool) (m : Nat) (ready : List (List ReadyEntry))
    (A : OctetSet) (reports : List WorkReport) :
    wsum f (reports.filter p ++ readyOrder (editQueue ((ready.drop m).flatten ++ (ready.take m).flatten ++
      editQueue ((reports.filter fun r => !p r).map deps) A) (pkgs (reports.filter p)))) ≤
      wsum f reports + wsum f (ready.flatten.map (·.1)) := by
  have h1 := readyOrder_wsum_le f (editQueue ((ready.drop m).flatten ++ (ready.take m).flatten ++
    editQueue ((reports.filter fun r => !p r).map deps) A) (pkgs (reports.filter p)))
  have h2 := editQueue_wsum_le f ((ready.drop m).flatten ++ (ready.take m).flatten ++
    editQueue ((reports.filter fun r => !p r).map deps) A) (pkgs (reports.filter p))
  have h3 := editQueue_wsum_le f ((reports.filter fun r => !p r).map deps) A
  have h4 := wsum_filter_add f p reports
  have h5 : wsum f ((ready.drop m).flatten.map (·.1)) + wsum f ((ready.take m).flatten.map (·.1)) =
      wsum f (ready.flatten.map (·.1)) := by
    conv => rhs; rw [← List.take_append_drop m ready]
    rw [List.flatten_append, List.map_append, wsum_append]; omega
  have hdeps : ((reports.filter fun r => !p r).map deps).map (·.1) = reports.filter fun r => !p r := by
    rw [List.map_map]; exact List.map_id'' (fun _ => rfl) _
  rw [hdeps] at h3
  simp only [List.map_append, wsum_append] at h1 h2 ⊢
  omega

/-- **$\mathbf{R}^\ast$ weighs at most the block's reports plus the prior ready queue.** -/
theorem accPrep_wsum_le (f : WorkReport → Nat) (params : Params) (pre : AccState) (slot : Nat)
    (reports : List WorkReport) :
    wsum f (Spec.Acc.accPrep params pre slot reports).1 ≤
      wsum f reports + wsum f (pre.ready.flatten.map (·.1)) :=
  rStar_wsum_le f _ _ pre.ready _ reports

/-- Each statistics entry's $N$ is at most the accounted reports' total digest count. -/
theorem statsOf_N_le (acc : List WorkReport) (t : List DeferredTransfer) (u : List (Nat × Nat)) :
    ∀ x ∈ statsOf acc t u, x.2.1 ≤ wsum (·.digests.length) acc := by
  intro x hx
  simp only [statsOf, List.mem_filterMap] at hx
  obtain ⟨s, -, hs⟩ := hx
  split at hs
  · simp at hs
  · rename_i hne
    cases hs
    clear hne
    simp only [wsum]
    induction acc with
    | nil => simp
    | cons a l ih =>
      simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
      exact Nat.add_le_add (List.length_filter_le _ _) ih

/-- **The $N$ part of `AccStatsFit`**: every statistics entry of jam-lean's accumulation has
    $N \le$ the digests of the block's reports plus those queued in ω. -/
theorem stats_N_le (params : Params) (pre : AccState) (slot : Nat) (reports : List WorkReport) (n : Nat)
    (t : List DeferredTransfer) (u : List (Nat × Nat)) :
    ∀ x ∈ statsOf ((Spec.Acc.accPrep params pre slot reports).1.take n) t u,
      x.2.1 ≤ wsum (·.digests.length) reports + wsum (·.digests.length) (pre.ready.flatten.map (·.1)) := by
  intro x hx
  refine Nat.le_trans (statsOf_N_le _ t u x hx) (Nat.le_trans ?_ (accPrep_wsum_le _ params pre slot reports))
  exact wsum_sublist _ (List.take_sublist _ _)

/-! ## `ReadyBound`: the ready queue's shape, preserved by accumulation -/

/-- **`ReadyBound`**: ω has `E` slots, each with at most `C` entries whose reports have at most `I`
    digests. -/
def ReadyBound (params : Params) (A : AccState) : Prop :=
  A.ready.length = params.epochLen ∧
    ∀ q ∈ A.ready, q.length ≤ params.coreCount ∧ ∀ e ∈ q, e.1.digests.length ≤ params.maxPackageItems

/-- The block's newly available reports: at most `C`, each with at most `I` digests. -/
def ReportsBound (params : Params) (R : List WorkReport) : Prop :=
  R.length ≤ params.coreCount ∧ ∀ r ∈ R, r.digests.length ≤ params.maxPackageItems

theorem wsum_le_length_mul (f : WorkReport → Nat) (l : List WorkReport) (k : Nat) (h : ∀ r ∈ l, f r ≤ k) :
    wsum f l ≤ l.length * k := by
  induction l with
  | nil => simp [wsum]
  | cons a l ih =>
    simp only [wsum, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    have := h a List.mem_cons_self
    have := ih (fun r hr => h r (List.mem_cons_of_mem _ hr))
    rw [Nat.succ_mul]; omega

theorem flatten_length_le {α : Type} (L : List (List α)) (k : Nat) (h : ∀ q ∈ L, q.length ≤ k) :
    L.flatten.length ≤ L.length * k := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.flatten_cons, List.length_append, List.length_cons]
    have := h a List.mem_cons_self
    have := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    rw [Nat.succ_mul]; omega

/-- **The digest total of the reports and ω is at most `I·C·(E+1)`.** -/
theorem digests_le_of_bounds (params : Params) (A : AccState) (R : List WorkReport)
    (hA : ReadyBound params A) (hR : ReportsBound params R) :
    wsum (·.digests.length) R + wsum (·.digests.length) (A.ready.flatten.map (·.1)) ≤
      params.maxPackageItems * params.coreCount * (params.epochLen + 1) := by
  obtain ⟨hlen, hq⟩ := hA
  obtain ⟨hRl, hRd⟩ := hR
  have h1 := wsum_le_length_mul (·.digests.length) R params.maxPackageItems hRd
  have h2 := wsum_le_length_mul (·.digests.length) (A.ready.flatten.map (·.1)) params.maxPackageItems (by
    intro r hr
    rw [List.mem_map] at hr
    obtain ⟨e, he, rfl⟩ := hr
    obtain ⟨q, hqm, heq⟩ := List.mem_flatten.mp he
    exact (hq q hqm).2 e heq)
  have h3 := flatten_length_le A.ready params.coreCount (fun q hqm => (hq q hqm).1)
  rw [List.length_map] at h2
  rw [hlen] at h3
  have h4 : R.length * params.maxPackageItems ≤ params.coreCount * params.maxPackageItems :=
    Nat.mul_le_mul_right _ hRl
  have h5 : A.ready.flatten.length * params.maxPackageItems ≤
      params.epochLen * params.coreCount * params.maxPackageItems := Nat.mul_le_mul_right _ h3
  have h6 : params.maxPackageItems * params.coreCount * (params.epochLen + 1) =
      params.coreCount * params.maxPackageItems + params.epochLen * params.coreCount * params.maxPackageItems := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm params.maxPackageItems params.coreCount, Nat.add_comm,
      Nat.mul_comm (params.coreCount * params.maxPackageItems), Nat.mul_assoc]
  omega

/-- **Accumulation preserves `ReadyBound`** when the block's reports satisfy `ReportsBound`. -/
theorem accumulate_readyBound (params : Params) (pre : AccState) (slot : Nat) (reports : List WorkReport)
    (res : AccResult) (h : accumulate params pre slot reports = .ok res)
    (hA : ReadyBound params pre) (hR : ReportsBound params reports) : ReadyBound params res.state := by
  rw [accumulate_eq] at h
  cases hs : accSeq params pre.entropy slot (Spec.Acc.accPrep params pre slot reports).2.2
      (Spec.Acc.accPrep params pre slot reports).2.1 [] (Spec.Acc.accPrep params pre slot reports).1
      pre.pstate pre.pstate.alwaysAcc with
  | error e => rw [hs] at h; cases h
  | ok x =>
    rw [hs] at h
    simp only [Except.bind] at h
    cases h
    refine ⟨accFinish_ready_length _ _ _ _ _ _ _ _ _ _, fun q hq => ⟨?_, fun e he => ?_⟩⟩
    · exact accFinish_ready_bound _ _ _ _ _ _ _ _ _ _ _ hR.1 (fun q hq => (hA.2 q hq).1) q hq
    · exact accFinish_ready_all _ _ _ _ _ _ _ _ _ _ (fun r => r.digests.length ≤ params.maxPackageItems)
        hR.2 (fun q hq => (hA.2 q hq).2) q hq e he

end Spec.AccTop
