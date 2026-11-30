import DiffTest.Common
import Generated.JamEd25519.Funs
import Bridge.Sha512

/-! Differential cases for `crates/jam-ed25519` (written by `crates/jam-difftest/src/ed25519.rs`).
SHA-512 is jam-lean's own (`Bridge.sha512Inst`); the Rust side uses the tests' implementation. -/

open Aeneas Aeneas.Std

namespace DiffTest.JamEd25519

open DiffTest

/-- The case tags this module checks. -/
def tags : List String := ["ed_verify"]

/-- Run one case (its words); `none` if it does not parse, else whether Lean agrees with Rust. -/
def runCase (ws : List String) : Option Bool :=
  match ws with
  | ["ed_verify", k, m, s, out] => do
    let r := jam_ed25519.verify Bridge.sha512Inst (← sliceOf (← parseHex k)) (← sliceOf (← parseHex m))
      (← sliceOf (← parseHex s))
    match r.match with
    | .ok b => pure (b == (out == "1"))
    | _ => pure false
  | _ => none

end DiffTest.JamEd25519
