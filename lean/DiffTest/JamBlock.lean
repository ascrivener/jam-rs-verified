import DiffTest.JamCodec
import Generated.JamBlock.Funs
import Bridge.JamCodec
import JAM.BlockImport

/-! Differential cases for `crates/jam-block` (written by `crates/jam-difftest/src/block.rs`). -/

open Aeneas Aeneas.Std

namespace DiffTest.JamBlock

open DiffTest

/-- The case tags this module checks. -/
def tags : List String :=
  ["header_hash"]

/-- The octets of an `ok` array result. -/
def okArr {n : Usize} (r : Result (Array U8 n)) : Option (List Nat) :=
  match r.match with
  | .ok v => some (v.val.map (·.val))
  | _ => none

/-- Run one case (its words); `none` if it does not parse, else whether Lean agrees with Rust:
    the generated `header_hash` (with the generated `jam_hash::Blake2b`) and jam-lean's
    `JAM.Header.hash` of the bridged header must both give the Rust hash. -/
def runCase (ws : List String) : Option Bool :=
  match ws with
  | ["header_hash", p, r, x, slot, e, wm, o, a, v, sl, out] => do
    let h ← DiffTest.JamCodec.headerOf [p, r, x, slot, e, wm, o, a, v, sl]
    let out ← parseHex out
    let res := jam_block.encode.header_hash jam_hash.blake2b.Blake2b.Insts.Jam_hashBlake2b256 h
    let spec := (JAM.Header.hash (Bridge.header h)).map (·.toNat)
    pure (okArr res == some out && spec == out)
  | _ => none

end DiffTest.JamBlock
