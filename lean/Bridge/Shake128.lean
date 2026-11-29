import Bridge.Sha512
import Spec.RingVerify
import Generated.JamRing.Types

/-! # The SHAKE128 parameter of the ring VRF

* `Shake128Refines f`: the one hypothesis on the Rust `jam_ring::verify::Shake128` trait instance:
  for every input and output length it returns, without panicking, jam-lean's
  `JamCrypto.Ring.shake128` of the input (FIPS 202 SHAKE128 on jam-lean's Keccak-f[1600]).
* `shake128Refines_model` shows it is satisfiable: `shake128Model` computes jam-lean's own SHAKE128.

The hash child proves a Rust SHAKE128 against it later (HANDOFF: "SHAKE128, inside the Ring VRF
transcript (taken as a trait while building; the hash child proves it after Keccak)"). -/

open Aeneas Aeneas.Std Result

namespace Bridge

/-- The hypothesis on a Rust SHAKE128 instance: it returns jam-lean's `Ring.shake128` of every input,
    for every output length, without panicking. -/
def Shake128Refines (f : Slice U8 → Usize → Result (alloc.vec.Vec U8)) : Prop :=
  ∀ (m : Slice U8) (n : Usize), ∃ v, f m n = ok v ∧ bytes v = JamCrypto.Ring.shake128 (sbytes m) n.val

/-- A model SHAKE128 instance: jam-lean's own SHAKE128. -/
def shake128Model (m : Slice U8) (n : Usize) : Result (alloc.vec.Vec U8) :=
  ok (alloc.vec.Vec.from (toU8s (JamCrypto.Ring.shake128 (sbytes m) n.val)) (by
    simp only [toU8s, List.length_map]
    have := Spec.RingVerify.shake128_length_le (sbytes m) n.val
    scalar_tac))

/-- `Shake128Refines` is satisfiable. -/
theorem shake128Refines_model : Shake128Refines shake128Model := fun m n =>
  ⟨_, rfl, by simp [bytes, alloc.vec.Vec.from_val, map_toU8s]⟩

/-- The model as a Rust trait instance. -/
def shake128Inst : jam_ring.verify.Shake128 Unit := ⟨shake128Model⟩

end Bridge
