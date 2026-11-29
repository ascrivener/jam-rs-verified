import Aeneas
import Spec.Blake2b
import Spec.Keccak

/-! # The hash parameter: Rust 32-octet hashers ↔ jam-lean's $\mathcal{H}$

The Rust code takes Blake2b-256 through a trait; Aeneas turns each trait's hash method into a
function `Slice U8 → Result (Array U8 32)`. `HashRefines f` is the one hypothesis the refinement
theorems make about such a function: it never panics and returns jam-lean's
$\mathcal{H}$ = `JAM.Blake2b.hash256` of its input, octet for octet.

`hashRefines_model` shows the hypothesis is consistent (not vacuous): `model`, which computes
jam-lean's own hash, satisfies it. This uses `Spec.Blake2b.hash256_size`, that $\mathcal{H}$
always yields 32 octets. -/

open Aeneas Aeneas.Std Result

namespace Bridge

/-- The octets of an Aeneas `u8` list, as a `ByteArray`. -/
def byteArr (v : List U8) : ByteArray := ⟨(v.map (fun b => UInt8.ofNat b.val)).toArray⟩

/-- `byteArr` is injective: distinct octet lists give distinct `ByteArray`s (an Aeneas `u8` is
    below 256, so `UInt8.ofNat` loses nothing). -/
theorem byteArr_injective : Function.Injective byteArr := by
  intro a b h
  have hd := congrArg (fun x : ByteArray => x.data.toList) h
  simp only [byteArr, List.toList_toArray] at hd
  refine List.map_injective_iff.mpr ?_ hd
  intro x y hxy
  have hx : (UInt8.ofNat x.val).toNat = x.val := UInt8.toNat_ofNat_of_lt' (show x.val < 256 by scalar_tac)
  have hy : (UInt8.ofNat y.val).toNat = y.val := UInt8.toNat_ofNat_of_lt' (show y.val < 256 by scalar_tac)
  simp only at hxy
  have : x.val = y.val := by rw [← hx, ← hy, hxy]
  exact UScalar.eq_of_val_eq this

/-- The hypothesis on a Rust hash parameter `f` refining a jam-lean hash function `H`: on every
    input `m` it returns, without panicking, the 32 octets of `H m`. It is satisfiable only when
    `H` always yields 32 octets (as `JAM.Blake2b.hash256` and `JAM.Keccak.keccak256` do). -/
def HashRefinesWith (H : ByteArray → ByteArray) (f : Slice U8 → Result (Std.Array U8 32#usize)) :
    Prop :=
  ∀ m : Slice U8, ∃ b, f m = ok b ∧ byteArr b.val = H (byteArr m.val)

/-- The hypothesis on a Rust hash parameter: on every input `m` it returns, without panicking,
    the 32 octets of `JAM.Blake2b.hash256 m` (`HashRefinesWith` for $\mathcal{H}$). -/
abbrev HashRefines (f : Slice U8 → Result (Std.Array U8 32#usize)) : Prop :=
  HashRefinesWith JAM.Blake2b.hash256 f

/-- The octets of a `ByteArray` as Aeneas `u8`s. -/
def u8s (b : ByteArray) : List U8 := b.data.toList.map fun x => (⟨BitVec.ofNat 8 x.toNat⟩ : U8)

theorem byteArr_u8s (b : ByteArray) : byteArr (u8s b) = b := by
  apply ByteArray.ext
  apply Array.ext'
  simp only [byteArr, u8s, List.map_map, List.toList_toArray]
  conv => rhs; rw [← List.map_id b.data.toList]
  apply List.map_congr_left
  intro x _
  show UInt8.ofNat (BitVec.ofNat 8 x.toNat).toNat = x
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.toNat_lt, UInt8.ofNat_toNat]

/-- `u8s` is injective: `byteArr` undoes it. -/
theorem u8s_injective : Function.Injective u8s := fun a b h => by
  rw [← byteArr_u8s a, ← byteArr_u8s b, h]

theorem length_u8s_hash256 (m : ByteArray) : (u8s (JAM.Blake2b.hash256 m)).length = 32 := by
  rw [u8s, List.length_map, Array.length_toList, ByteArray.size_data, Spec.Blake2b.hash256_size]

/-- A model hash parameter: jam-lean's $\mathcal{H}$ itself, as an Aeneas function. -/
def model (m : Slice U8) : Result (Std.Array U8 32#usize) :=
  ok (Std.Array.make 32#usize (u8s (JAM.Blake2b.hash256 (byteArr m.val)))
    (length_u8s_hash256 _))

/-- `HashRefines` is satisfiable: the model satisfies it. -/
theorem hashRefines_model : HashRefines model := fun m =>
  ⟨_, rfl, by simp [Std.Array.make, byteArr_u8s]⟩

theorem length_u8s_keccak256 (m : ByteArray) : (u8s (JAM.Keccak.keccak256 m)).length = 32 := by
  rw [u8s, List.length_map, Array.length_toList, ByteArray.size_data, Spec.Keccak.keccak256_size]

/-- A model Keccak parameter: jam-lean's $\mathcal{H}_K$ itself, as an Aeneas function. -/
def keccakModel (m : Slice U8) : Result (Std.Array U8 32#usize) :=
  ok (Std.Array.make 32#usize (u8s (JAM.Keccak.keccak256 (byteArr m.val)))
    (length_u8s_keccak256 _))

/-- `HashRefinesWith JAM.Keccak.keccak256` is satisfiable: the Keccak model satisfies it. -/
theorem hashRefinesWith_keccakModel : HashRefinesWith JAM.Keccak.keccak256 keccakModel := fun m =>
  ⟨_, rfl, by simp [Std.Array.make, byteArr_u8s]⟩

end Bridge
