import DiffTest.Common
import Generated.JamBandersnatch.Funs
import Bridge.Sha512

/-! Differential cases for `crates/jam-bandersnatch` (written by
`crates/jam-difftest/src/bandersnatch.rs`), run with jam-lean's SHA-512 as the hash
(`Bridge.sha512Inst`). Empty octet strings are written `-`. -/

open Aeneas Aeneas.Std

namespace DiffTest.JamBandersnatch

open DiffTest jam_bandersnatch

/-- The case tags this module checks. -/
def tags : List String := ["bs_h2c", "bs_verify", "bs_output"]

/-- The octets of an `ok` array result. -/
def okArr {n : Usize} (r : Result (Std.Array U8 n)) : Option (List Nat) :=
  match r.match with
  | .ok v => some (v.val.map (·.val))
  | _ => none

/-- Run one case (its words); `none` if it does not parse, else whether Lean agrees with Rust. -/
def runCase (ws : List String) : Option Bool :=
  match ws with
  | ["bs_h2c", d, p] => do
    let ds ← sliceOf (← parseHex d)
    match (h2c.hash_to_curve Bridge.sha512Inst ds).match with
    | .ok none => pure (p == "-")
    | .ok (some pt) => pure (okArr (codec.encode pt) == parseHex p)
    | _ => some false
  | ["bs_verify", k, c, m, s, b] => do
    let ks ← sliceOf (← parseHex k)
    let cs ← sliceOf (← parseHex c)
    let ms ← sliceOf (← parseHex m)
    let ss ← sliceOf (← parseHex s)
    match (thin.verify Bridge.sha512Inst ks cs ms ss).match with
    | .ok r => pure ((if r then "1" else "0") == b)
    | _ => some false
  | ["bs_output", s, o] => do
    let ss ← sliceOf (← parseHex s)
    pure (okArr (thin.output Bridge.sha512Inst ss) == parseHex o)
  | _ => none

end DiffTest.JamBandersnatch
