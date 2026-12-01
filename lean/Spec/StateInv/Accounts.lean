import Spec.JamAccumulate.Deposit
import JAM.Preimages

/-! # StateInv S6: the account conjuncts across preimage integration

Preimage integration (GP v0.8.1 §12.4, `JAM.preimages`) keeps `DepositOK` and `FootprintInv`:
it only replaces an existing request's slots (same key, same size, same deposit counts) and adds a
preimage, which no deposit counts. Accumulation keeps them by `Spec.Acc.accumulate_dep` and, for
`FootprintInv`, the undischarged (A′) row (findings R2). jam-lean side only. -/

namespace Spec.StateInv

open JAM Spec.Acc

theorem footprint_insert {d : Accounts} (hd : FootprintInv d) (s : Nat) {a : ServiceAccount}
    (ha : a.entries.size ≤ a.items) : FootprintInv (d.insert s a) := by
  intro k b hk
  rw [Std.ExtTreeMap.get?_eq_getElem?, Std.ExtTreeMap.getElem?_insert] at hk
  split at hk
  · cases hk; exact ha
  · exact hd k b (by rw [Std.ExtTreeMap.get?_eq_getElem?]; exact hk)

theorem provStep_footprint (slot : Nat) (d : Accounts) (hd : FootprintInv d) (p : Nat × List UInt8) :
    FootprintInv (provStep slot d p) := by
  unfold provStep
  dsimp only
  cases hp : d.get? p.1 with
  | none => exact hd
  | some a =>
    dsimp only
    split
    · exact footprint_insert hd p.1 (requestSet_footprint a _ _ _ (hd p.1 a hp))
    · exact hd

theorem integrateProvisions_footprint (slot : Nat) (d : Accounts) (hd : FootprintInv d) (p : Provisions) :
    FootprintInv (integrateProvisions slot d p) := by
  rw [integrateProvisions_eq]
  have key : ∀ (L : List (Nat × List UInt8)) (m : Accounts), FootprintInv m →
      FootprintInv (L.foldl (provStep slot) m) := by
    intro L
    induction L with
    | nil => intro m hm; exact hm
    | cons q qs ih => intro m hm; rw [List.foldl_cons]; exact ih _ (provStep_footprint slot m hm q)
  exact key _ d hd

/-- An accepted preimages extrinsic integrates into the accounts after accumulation. -/
theorem preimages_ok_eq (prior postAcc : Accounts) (xs : List (Nat × List UInt8)) (slot : Nat)
    (d : Accounts) (h : preimages prior postAcc xs slot = .ok d) :
    d = integrateProvisions slot postAcc (Std.ExtTreeSet.ofList xs) := by
  unfold preimages at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  cases h; rfl

/-- **Preimage integration keeps `DepositOK`.** -/
theorem preimages_dep (prior postAcc : Accounts) (xs : List (Nat × List UInt8)) (slot : Nat)
    (d : Accounts) (h : preimages prior postAcc xs slot = .ok d) (hd : DepositOK postAcc) : DepositOK d := by
  rw [preimages_ok_eq prior postAcc xs slot d h]
  exact integrateProvisions_dep slot postAcc hd _

/-- **Preimage integration keeps `FootprintInv`.** -/
theorem preimages_footprint (prior postAcc : Accounts) (xs : List (Nat × List UInt8)) (slot : Nat)
    (d : Accounts) (h : preimages prior postAcc xs slot = .ok d) (hd : FootprintInv postAcc) :
    FootprintInv d := by
  rw [preimages_ok_eq prior postAcc xs slot d h]
  exact integrateProvisions_footprint slot postAcc hd _

end Spec.StateInv
