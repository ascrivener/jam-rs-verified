import Aeneas

/-! # Octet strings: Aeneas `Vec U8` ↔ jam-lean `List UInt8`

jam-lean's codec produces `List UInt8`; the Rust writes into a `Vec<u8>`, which Aeneas models as
`alloc.vec.Vec Std.U8` (a `List U8` whose length fits a `usize`). `bytes` reads the latter as the
former, octet by octet. -/

open Aeneas Aeneas.Std

namespace Bridge

/-- The octets of an Aeneas `u8` vector, as jam-lean's `List UInt8`. -/
def bytes (v : alloc.vec.Vec Std.U8) : List UInt8 := v.val.map (fun b => UInt8.ofNat b.val)

@[simp] theorem bytes_def (v : alloc.vec.Vec Std.U8) :
    bytes v = v.val.map (fun b => UInt8.ofNat b.val) := rfl

end Bridge
