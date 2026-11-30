import Generated.JamPreimages.Funs
import Bridge.JamAccount
import JAM.Preimages

/-! # Preimages crate bridges (`crates/jam-preimages`)

The error constructor by constructor, and the result through jam-account's `accountsOf`
(injective under `AccountsInv`). -/

open Aeneas Aeneas.Std Result

namespace Bridge

open Bridge.Account

/-- A Rust `PreimageError` as jam-lean's. -/
def preimageError : jam_preimages.PreimageError → JAM.PreimageError
  | .NotSortedUnique => .notSortedUnique
  | .Unneeded => .unneeded
  | .TooMany => .tooMany
  | .TooMuchData => .tooMuchData

/-- The Rust result of the transition as jam-lean's. -/
def preimagesResult :
    core.result.Result (jam_collections.SortedMap Std.U32 jam_account.ServiceAccount)
      jam_preimages.PreimageError → Except JAM.PreimageError JAM.Accounts
  | .Ok d => .ok (accountsOf d)
  | .Err e => .error (preimageError e)

theorem preimageError_injective : Function.Injective preimageError := by
  intro a b h; cases a <;> cases b <;> first | rfl | (simp [preimageError] at h)

theorem preimagesResult_injective_of_inv
    {r s : core.result.Result (jam_collections.SortedMap Std.U32 jam_account.ServiceAccount)
      jam_preimages.PreimageError}
    (hr : ∀ d, r = .Ok d → AccountsInv d) (hs : ∀ d, s = .Ok d → AccountsInv d)
    (h : preimagesResult r = preimagesResult s) : r = s := by
  rcases r with d | a <;> rcases s with d' | b <;>
    simp only [preimagesResult, reduceCtorEq, Except.ok.injEq, Except.error.injEq] at h
  · rw [accountsOf_injective d d' (hr d rfl) (hs d' rfl) h]
  · rw [preimageError_injective h]

end Bridge
