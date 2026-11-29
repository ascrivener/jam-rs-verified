import Aeneas
import Bridge.Bytes
import Generated.JamTrie.Types
import Bridge.Hash

/-! # Bridge lemmas for `crates/jam-trie`

Octets of Aeneas `u8` lists as jam-lean's `List UInt8` (`octets`, proved injective). The hash
hypothesis is the shared `Bridge.HashRefines` (`Bridge/Hash.lean`). -/

open Aeneas Aeneas.Std Result

namespace Bridge

/-- The octets of an Aeneas `u8` list, as jam-lean's `List UInt8`. -/
def octets (l : List Std.U8) : List UInt8 := l.map (fun b => UInt8.ofNat b.val)

@[simp] theorem octets_nil : octets [] = [] := rfl
@[simp] theorem octets_cons (b : Std.U8) (l : List Std.U8) :
    octets (b :: l) = UInt8.ofNat b.val :: octets l := rfl
@[simp] theorem octets_append (a b : List Std.U8) : octets (a ++ b) = octets a ++ octets b := by
  simp [octets]
@[simp] theorem length_octets (l : List Std.U8) : (octets l).length = l.length := by simp [octets]

/-- `byteArr` (the shared hash bridge's octets, as a `ByteArray`) is `octets` as an array. -/
theorem octets_eq_byteArr (l : List Std.U8) : octets l = (byteArr l).data.toList := by
  simp [octets, byteArr]

/-- `octets` is injective: distinct `u8` lists have distinct octet lists (it loses nothing). -/
theorem octets_injective : Function.Injective octets := by
  intro a b h
  apply List.map_injective_iff.mpr _ h
  intro x y hxy
  have hx := x.hBounds; have hy := y.hBounds
  apply UScalar.eq_of_val_eq
  have := congrArg UInt8.toNat hxy
  simp only [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (show x.val < 256 by simpa using hx),
    Nat.mod_eq_of_lt (show y.val < 256 by simpa using hy)] at this
  exact this

end Bridge
