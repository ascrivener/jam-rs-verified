import Spec.JamAccumulate.Fits
import Spec.JamAccumulate.Dispatch
import Spec.JamAccumulate.DispatchGas
import Spec.JamPvm.PsiMSim

/-! # Conservation of value in jam-lean's accumulation: definitions

The per-run invariant is `RunInv2` (`Conservation/RunInv.lean`).

`RunOut e j o`: what accPar's merge needs of service `j`'s Δ_1 outcome `o`: the same facts for
`o`'s state, modified set and transfers, against `e`'s accounts plus the credit `j` received. -/

namespace Spec.Acc

open JAM PVM AccHost

/-- The weight at `k` (0 if absent). -/
def wAt (d : Accounts) (k : Nat) : Nat := match d.get? k with | some a => weight a | none => 0

/-- The weights of `d` at the keys of `e`'s accounts selected by `P`. -/
def oldPart (d : Accounts) (e : PartialState) (P : Nat → Bool) : Nat :=
  ((e.accounts.keys.filter P).map (wAt d)).sum

/-- The weights of `d`'s accounts whose keys are not `e`'s (the run's new accounts). -/
def newPart (d : Accounts) (e : PartialState) : Nat :=
  ((d.toList.filter fun p => !e.accounts.contains p.1).map fun p => weight p.2).sum

/-- `P` covers the modified accounts of `e`. -/
def Covers (e : PartialState) (m : Std.ExtTreeSet Nat) (P : Nat → Bool) : Prop :=
  ∀ s, (e.accounts.get? s).isSome → m.contains s → P s = true

/-- The incoming transfers' amounts credited to `j` (none for a non-service). -/
def credit (e : PartialState) (t : List DeferredTransfer) (j : Nat) : Nat :=
  if (e.accounts.get? j).isSome then ((t.filter (·.dest == j)).map (·.amount)).sum else 0

/-- What the merge needs of service `j`'s outcome `o` in a round with input `e` and transfers `t`. -/
structure RunOut (e : PartialState) (t : List DeferredTransfer) (j : Nat) (o : AccOut) : Prop where
  owned : ∀ s, (e.accounts.get? s).isSome → o.modified.contains s →
    j = s ∨ j = effectiveSupervisor e.accounts s
  value : ∀ P, Covers e o.modified P →
    oldPart o.state.accounts e P + newPart o.state.accounts e + (o.xfers.map (·.amount)).sum ≤
      oldPart e.accounts e P + credit e t j

end Spec.Acc
