import Generated.JamBlock.Funs
import Bridge.Bytes
import Bridge.JamAccount

/-! # State serialization's Rust types read as jam-lean's

`key31` reads a 31-octet state key (`jam_block::serialize::Key31`) as its octets, element by element;
it is injective. -/

open Aeneas Aeneas.Std

namespace Bridge

/-- A state key's octets. -/
def key31 (k : jam_block.serialize.Key31) : List UInt8 :=
  (show Std.Array Std.U8 31#usize from k).val.map (fun b => UInt8.ofNat b.val)

theorem key31_injective : Function.Injective key31 := by
  intro a b h
  exact Std.Array.ext _ _ ((map_ofNat_inj _ _).mp h)

end Bridge
