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

end Spec.Acc
