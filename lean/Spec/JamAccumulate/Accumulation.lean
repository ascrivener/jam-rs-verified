import JAM.Accumulation
import Spec.JamAccumulate.Fits

/-! # Characterisation of jam-lean's accumulation functions (GP v0.8.1 §12)

The outer accumulation refinement (`Refines/JamAccumulate/Accumulation.lean`) uses jam-lean's
`editQueue`, `readyOrder`, `partitionXfers`, `accSeq` and `accumulate` only through these lemmas. -/

namespace Spec.Acc

open JAM

/-- $E(\mathbf{r}, \mathbf{x})$: keep the entries whose package is not in $\mathbf{x}$, removing
    $\mathbf{x}$ from their dependencies. -/
theorem editQueue_eq (r : List ReadyEntry) (x : OctetSet) :
    editQueue r x = (r.filter fun (w, _) => !x.contains w.pkg).map fun (w, d) => (w, d.diff x) := rfl

/-- The reports of a queue whose dependencies are all met. -/
def ready (r : List ReadyEntry) : List WorkReport :=
  r.filterMap fun (w, d) => if d.isEmpty then some w else none

/-- One round of $Q$: the ready reports, then $Q$ of the queue edited by their packages. -/
theorem readyOrder_eq (r : List ReadyEntry) :
    readyOrder r = match ready r with
      | [] => []
      | g => g ++ readyOrder (editQueue r (pkgs g)) := by
  rw [readyOrder]
  unfold ready
  split <;> rename_i h <;> simp only [h]

/-- Each round with ready reports shortens the queue (jam-lean's `editQueue_length_lt`). -/
theorem editQueue_ready_length_lt (r : List ReadyEntry) (h : ready r ≠ []) :
    (editQueue r (pkgs (ready r))).length < r.length :=
  editQueue_length_lt r (ready r) rfl h

/-- $T$'s recursion (GP v0.8.1 eq. `accseq`), one transfer at a time. -/
theorem partitionXfers_cons (s : List Nat) (d : Accounts) (t : DeferredTransfer)
    (ts : List DeferredTransfer) (i : List Nat) :
    partitionXfers s d (t :: ts) i =
      let E := effectiveSupervisor d
      let q : Bool :=
        (d.contains t.dest && (s.contains (E t.dest) || i.contains (E t.dest)) && E t.dest != t.dest) ||
          i.any fun x => x != t.dest && E x == t.dest
      let i' := if q || !d.contains t.dest then i else t.dest :: i
      let p := partitionXfers s d ts i'
      if q then (p.1, t :: p.2) else (t :: p.1, p.2) := by
  rw [partitionXfers]

theorem partitionXfers_nil (s : List Nat) (d : Accounts) (i : List Nat) :
    partitionXfers s d [] i = ([], []) := rfl

/-- `accumulate`'s setup through `accPrep` (`Fits.lean`). -/
theorem accSeq_zero (params : Params) (entropy : List UInt8) (slot : Nat) (g : Int)
    (t : List DeferredTransfer) (r : List WorkReport) (e : PartialState) (f : Std.ExtTreeMap Nat Nat) :
    accSeq params entropy slot 0 g t r e f = .error .fuelExhausted := rfl

/-- The ready reports are as many as the entries with no dependencies. -/
theorem ready_length (r : List ReadyEntry) : (ready r).length = r.countP (fun e => e.2.isEmpty) := by
  induction r with
  | nil => rfl
  | cons e r ih =>
    obtain ⟨w, d⟩ := e
    have hc : ready ((w, d) :: r) = (if d.isEmpty then [w] else []) ++ ready r := by
      unfold ready; rw [List.filterMap_cons]
      by_cases h : d.isEmpty = true <;> simp only [h, if_true, if_false, Bool.false_eq_true] <;> rfl
    rw [hc, List.length_append, ih, List.countP_cons]
    by_cases h : d.isEmpty = true
    · simp only [h, if_true, List.length_singleton]; omega
    · simp only [h, Bool.false_eq_true, if_false, List.length_nil]; omega

/-- One round of $Q$ removes at least its ready entries: the edited queue and the ready reports
    together are no longer than the queue. -/
theorem editQueue_ready_length (r : List ReadyEntry) :
    (editQueue r (pkgs (ready r))).length + (ready r).length ≤ r.length := by
  rw [editQueue_eq, List.length_map, ← List.countP_eq_length_filter, ready_length,
    List.length_eq_countP_add_countP (fun e : ReadyEntry => e.2.isEmpty) (l := r), Nat.add_comm]
  apply Nat.add_le_add_left
  apply List.countP_mono_left
  rintro ⟨w, d⟩ he hc
  cases hd : d.isEmpty
  · simp
  · exfalso
    have hw : w ∈ ready r := by
      unfold ready; rw [List.mem_filterMap]; exact ⟨(w, d), he, by simp [hd]⟩
    have : (pkgs (ready r)).contains w.pkg = true := by
      unfold pkgs; rw [Std.ExtTreeSet.contains_ofList]
      exact List.elem_iff.mpr (List.mem_map_of_mem hw)
    simp [this] at hc

/-- One service's step of $\mathbf{n}$ (GP v0.8.1 eq. `accpar`): its post-state accounts `acc`, in
    order, added to `n'` (starting from `n`) when not in $\mathcal{K}(\mathbf{d})$; a key already in
    `n` (another service's new account) is a conflict. -/
def collectStep (d n acc : Accounts) : Except AccumulationError Accounts :=
  acc.toList.foldlM (fun (n' : Accounts) (p : Nat × ServiceAccount) =>
    if d.contains p.1 then .ok n'
    else if n.contains p.1 then .error (.newServiceConflict p.1)
    else .ok (n'.insert p.1 p.2)) n

/-- $\mathbf{n}$, service by service (`collectStep`). -/
theorem collectNew_eq (d : Accounts) (outs : List Accounts) :
    collectNew d outs = outs.foldlM (fun n acc => collectStep d n acc) ∅ := by
  unfold collectNew collectStep
  congr 1
  funext n acc
  rw [Std.ExtTreeMap.foldlM_eq_foldlM_toList]

/-- $R(o, a, b)$. -/
theorem pick_eq (o a b : Nat) : pick o a b = if a = o then b else a := rfl

/-- $N$: a discarded outcome keeps only its gas use and provisions, with the input state. -/
theorem discardIfBoth_eq (e : PartialState) (s u : Nat) (os ou : AccOut) :
    discardIfBoth e s u os ou =
      if os.modified.contains s ∧ u ≠ s ∧ ou.modified.contains s then
        ⟨e, ∅, [], none, os.gasUsed, os.provisions⟩
      else os := rfl

/-- One provision $(s, \mathbf{i})$ of $I$ (GP §12.2), as `integrateProvisions` folds it. -/
def provStep (slot : Nat) (d : Accounts) (p : Nat × List UInt8) : Accounts :=
  let h := (Blake2b.hash256 ⟨p.2.toArray⟩).toList
  match d.get? p.1 with
  | some a =>
    if a.requestGet h p.2.length == some [] then
      d.insert p.1 { a.requestSet h p.2.length [slot] with preimages := a.preimages.insert h p.2 }
    else d
  | none => d

/-- $I(\mathbf{d}, \mathbf{p})$: the provisions in order (`provStep`). -/
theorem integrateProvisions_eq (slot : Nat) (d : Accounts) (p : Provisions) :
    integrateProvisions slot d p = p.toList.foldl (provStep slot) d := by
  unfold integrateProvisions provStep
  rw [Std.ExtTreeSet.foldl_eq_foldl_toList]
  rfl

/-- Setting a request that exists replaces its entry: the dictionary keeps its size. -/
theorem requestSet_entries_size (a : ServiceAccount) (h : List UInt8) (z : Nat) (t : List Nat)
    (l : List Nat) (hg : a.requestGet h z = some l) :
    (a.requestSet h z t).entries.size = a.entries.size := by
  unfold ServiceAccount.requestSet
  unfold ServiceAccount.requestGet at hg
  split at hg
  · rw [Std.ExtTreeMap.size_insert]
    have hm : ServiceAccount.requestKey h z ∈ a.entries := by
      cases hk : a.entries.get? (ServiceAccount.requestKey h z) with
      | none => rw [hk] at hg; simp at hg
      | some v =>
        rw [Std.ExtTreeMap.mem_iff_isSome_getElem?, ← Std.ExtTreeMap.get?_eq_getElem?, hk]; rfl
    simp [hm]
  · cases hg

/-- Setting a request that exists keeps $a_i$. -/
theorem requestSet_items (a : ServiceAccount) (h : List UInt8) (z : Nat) (t : List Nat)
    (l : List Nat) (hg : a.requestGet h z = some l) :
    (a.requestSet h z t).items = a.items := by
  unfold ServiceAccount.requestSet
  simp [hg]

/-- Setting a request that exists keeps $a_o$. -/
theorem requestSet_octets (a : ServiceAccount) (h : List UInt8) (z : Nat) (t : List Nat)
    (l : List Nat) (hg : a.requestGet h z = some l) :
    (a.requestSet h z t).octets = a.octets := by
  unfold ServiceAccount.requestSet
  simp [hg]

/-- Setting a request keeps the preimages. -/
theorem requestSet_preimages (a : ServiceAccount) (h : List UInt8) (z : Nat) (t : List Nat) :
    (a.requestSet h z t).preimages = a.preimages := by
  unfold ServiceAccount.requestSet
  split <;> rfl

/-- A request exists only for $z < 2^{32} - 2$. -/
theorem requestGet_some_lt (a : ServiceAccount) (h : List UInt8) (z : Nat) (l : List Nat)
    (hg : a.requestGet h z = some l) : z < 2 ^ 32 - 2 := by
  unfold ServiceAccount.requestGet at hg
  split at hg
  · rename_i hz; exact hz
  · cases hg

/-- $\Psi_A$ runs $\Psi_M$ with $\min(g, 2^{64} - 1)$ gas, so it depends on $g$ only through that
    minimum. -/
theorem psiA_min (params : Params) (entropy : List UInt8) (e : PartialState) (t s g : Nat)
    (inputs : List AccumulateInput) :
    psiA params entropy e t s (min g (2 ^ 64 - 1)) inputs = psiA params entropy e t s g inputs := by
  unfold psiA psiARun
  simp only [Nat.min_assoc, Nat.min_self]

end Spec.Acc
