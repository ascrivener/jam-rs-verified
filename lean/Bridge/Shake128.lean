import Bridge.Sha512
import Bridge.Hash
import Spec.RingVerify
import Generated.JamHash.Types

/-! # A model SHAKE128 instance (jam-lean's own function)

The hypothesis on a Rust SHAKE128 instance is jam-hash's `Bridge.Shake128Refines` (in
`Bridge.Hash`), met by the proved `jam_hash::Shake` (`Refines.JamHash.Shake.shake_shake128Refines`).
This file adds a second witness, jam-lean's own `JamCrypto.Ring.shake128` as an Aeneas function,
used by the ring-verify differential test so that the Rust side is compared with jam-lean's model:
* `shake128Model`, `shake128Refines_model`: the model meets `Shake128Refines`;
* `shake128Inst`: the model as a `jam_hash::Shake128` trait instance. -/

open Aeneas Aeneas.Std Result

namespace Bridge

/-- A model SHAKE128 instance: jam-lean's own SHAKE128. -/
def shake128Model (m : Slice U8) (n : Usize) : Result (alloc.vec.Vec U8) :=
  ok (alloc.vec.Vec.from (toU8s (JamCrypto.Ring.shake128 (sbytes m) n.val)) (by
    simp only [toU8s, List.length_map]
    have := Spec.RingVerify.shake128_length_le (sbytes m) n.val
    scalar_tac))

/-- The model meets `Shake128Refines`. -/
theorem shake128Refines_model : Shake128Refines shake128Model := fun m n =>
  ⟨_, rfl, by simp [bytes, alloc.vec.Vec.from_val, map_toU8s]⟩

/-- The model as a Rust trait instance. -/
def shake128Inst : jam_hash.Shake128 Unit := ⟨shake128Model⟩

end Bridge
