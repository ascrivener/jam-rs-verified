import Generated.JamAuthorization.Funs
import Bridge.JamCodec

/-! # The authorization crate's types read as jam-lean's

jam-lean's pools and queues are lists of octet sequences; the Rust holds 32-octet hashes. Each
bridge reads a Rust value element by element through `Bridge.hashList`, computing nothing. -/

open Aeneas Aeneas.Std

namespace Bridge

/-- A sequence of hashes (a Rust `&[Hash]` or `Vec<Hash>`) as jam-lean's `List (List UInt8)`. -/
def hashes (v : List (Std.Array Std.U8 32#usize)) : List (List UInt8) := v.map hashList

/-- A sequence of pools or queues (a Rust `&[Vec<Hash>]`) as jam-lean's
    `List (List (List UInt8))`. -/
def pools (v : List (alloc.vec.Vec (Std.Array Std.U8 32#usize))) : List (List (List UInt8)) :=
  v.map fun p => hashes p.val

/-- A guarantee's core and authorizer, as jam-lean's pair $(c, a)$. -/
def usedAuth (u : jam_authorization.UsedAuth) : Nat × List UInt8 :=
  (u.core.val, hashList u.authorizer)

theorem hashes_injective : Function.Injective hashes :=
  List.map_injective_iff.mpr hashList_injective

theorem pools_injective : Function.Injective pools := by
  have hp : Function.Injective (fun p : alloc.vec.Vec (Std.Array Std.U8 32#usize) => hashes p.val) :=
    fun a b h => alloc.vec.Vec.ext a b (hashes_injective h)
  exact List.map_injective_iff.mpr hp

theorem usedAuth_injective : Function.Injective usedAuth := by
  rintro ⟨c, a⟩ ⟨c', a'⟩ h
  simp only [usedAuth, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  rw [scalar_val_injective h1, hashList_injective h2]

end Bridge
