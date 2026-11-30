import Spec.JamAccumulate.Conservation.RunInv
import Spec.JamAccumulate.Privileged

/-! # Conservation: steps that change no balance or supervisor field

`write`, `solicit`, `forget` and `upgrade` put an account `j` may modify with the same balances,
supervisor fields and creation slot; `bless`, `assign`, `designate`, `yield`, `provide`, `query` and
`checkpoint` keep $x$'s id, accounts, modified set, transfers and next free id. -/

namespace Spec.Acc

open JAM PVM AccHost

/-- `a'` agrees with `a` on everything the invariant reads. -/
def SameCore (a a' : ServiceAccount) : Prop :=
  a'.balance = a.balance ∧ a'.supervisorBalance = a.supervisorBalance ∧ a'.supervisor = a.supervisor ∧
    a'.supervisorCreated = a.supervisorCreated ∧ a'.created = a.created

theorem runInv2_putCore {e : PartialState} {j : Nat} {b : Accounts} {X : Implications}
    (h : RunInv2 e j b X) (D : Nat) (a a' : ServiceAccount) (hD : X.state.accounts.get? D = some a)
    (hm : mayModify X D = true) (hc : SameCore a a') : RunInv2 e j b (putAcct X D a') := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := hc
  exact runInv2_putAcct h D a a' hD hm (by unfold weight; rw [c1, c2]) c3 c4 c5

theorem sameCore_storageWrite (a : ServiceAccount) (k v : List UInt8) : SameCore a (a.storageWrite k v) := by
  unfold SameCore ServiceAccount.storageWrite; dsimp only; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem sameCore_requestSet (a : ServiceAccount) (h : List UInt8) (z : Nat) (t : List Nat) :
    SameCore a (a.requestSet h z t) := by
  unfold SameCore ServiceAccount.requestSet; dsimp only; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem sameCore_requestErase (a : ServiceAccount) (h : List UInt8) (z : Nat) :
    SameCore a (a.requestErase h z) := by
  unfold SameCore ServiceAccount.requestErase; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem sameCore_forgetAccount (a a' : ServiceAccount) (h : List UInt8) (z slot period : Nat)
    (ha : forgetAccount a h z slot period = some a') : SameCore a a' := by
  unfold forgetAccount at ha
  dsimp only at ha
  split at ha
  · cases ha; exact sameCore_requestErase a h z
  · split at ha
    · cases ha
      obtain ⟨c1, c2, c3, c4, c5⟩ := sameCore_requestErase a h z
      exact ⟨c1, c2, c3, c4, c5⟩
    · cases ha
  · cases ha; exact sameCore_requestSet a h z _
  · split at ha
    · cases ha; exact sameCore_requestSet a h z _
    · cases ha
  · cases ha

theorem runInv2_writeStep {e : PartialState} {j : Nat} {b : Accounts} {X : Implications}
    (h : RunInv2 e j b X) (D : Nat) (k v : List UInt8) : RunInv2 e j b (writeStep X D k v).2 := by
  unfold writeStep
  cases hD : X.state.accounts.get? D with
  | none => exact h
  | some a =>
    dsimp only
    split
    · exact h
    · rename_i hm
      split
      · exact h
      · exact runInv2_putCore h D a _ hD (by simpa using hm) (sameCore_storageWrite a k v)

theorem runInv2_solicitStep {e : PartialState} {j : Nat} {b : Accounts} {X : Implications}
    (h : RunInv2 e j b X) (D : Nat) (hh : List UInt8) (z slot : Nat) :
    RunInv2 e j b (solicitStep X D hh z slot).2 := by
  unfold solicitStep
  cases hD : X.state.accounts.get? D with
  | none => exact h
  | some a =>
    dsimp only
    split
    · exact h
    · try dsimp only
      split
      · exact h
      · rename_i hm
        split
        · exact h
        · exact runInv2_putCore h D a _ hD (by simpa using hm) (sameCore_requestSet a hh z _)

theorem runInv2_forgetStep {e : PartialState} {j : Nat} {b : Accounts} {X : Implications}
    (h : RunInv2 e j b X) (D : Nat) (hh : List UInt8) (z slot period : Nat) :
    RunInv2 e j b (forgetStep X D hh z slot period).2 := by
  unfold forgetStep
  cases hD : X.state.accounts.get? D with
  | none => exact h
  | some a =>
    dsimp only
    split
    · rename_i a' ha'
      split
      · exact h
      · rename_i hm
        exact runInv2_putCore h D a a' hD (by simpa using hm) (sameCore_forgetAccount a a' hh z slot period ha')
    · exact h

theorem runInv2_upgradeStep {e : PartialState} {j : Nat} {b : Accounts} {X : Implications}
    (h : RunInv2 e j b X) (D : Nat) (hh : List UInt8) (g m : Nat) :
    RunInv2 e j b (upgradeStep X D hh g m).2 := by
  unfold upgradeStep
  cases hD : X.state.accounts.get? D with
  | none => exact h
  | some a =>
    dsimp only
    split
    · exact h
    · rename_i hm
      exact runInv2_putCore h D a _ hD (by simpa using hm) ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem runInv2_blessStep {e : PartialState} {j : Nat} {b : Accounts} {X : Implications}
    (h : RunInv2 e j b X) (C mw vw rw o n : Nat) (as : List Nat) (zs : List (Nat × Nat)) :
    RunInv2 e j b (blessStep X C mw vw rw o n as zs).2 := by
  unfold blessStep; dsimp only
  repeat' split
  all_goals first | exact h | exact runInv2_same h rfl rfl rfl rfl rfl

theorem runInv2_provideStep {e : PartialState} {j : Nat} {b : Accounts} {X : Implications}
    (h : RunInv2 e j b X) (S : Nat) (i : List UInt8) (z : Nat) : RunInv2 e j b (provideStep X S i z).2 := by
  unfold provideStep
  split
  · exact h
  · split
    · exact h
    · split
      · exact h
      · exact runInv2_same h rfl rfl rfl rfl rfl

end Spec.Acc
