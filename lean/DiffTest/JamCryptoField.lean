import DiffTest.Common
import Generated.JamCryptoField.Funs

/-! Differential cases for `crates/jam-crypto-field` (written by
`crates/jam-difftest/src/crypto_field.rs`). -/

open Aeneas Aeneas.Std

namespace DiffTest.JamCryptoField

open DiffTest jam_crypto_field

/-- The case tags this module checks. -/
def tags : List String :=
  ["fr_ops", "fr_ops_reject", "fq_ops", "fq_ops_reject", "fr_sqrt"]

/-- The octets of an `ok` array result. -/
def okArr {n : Usize} (r : Result (Std.Array U8 n)) : Option (List Nat) :=
  match r.match with
  | .ok v => some (v.val.map (·.val))
  | _ => none

/-- Decode with `from_le_checked`: `some (some x)` for canonical octets, `some none` if rejected. -/
def decFr (bs : List Nat) : Option (Option fr.Fr) := do
  match (fr.from_le_checked (← sliceOf bs) 0#usize).match with
  | .ok o => some o
  | _ => none

def decFq (bs : List Nat) : Option (Option fq.Fq) := do
  match (fq.from_le_checked (← sliceOf bs) 0#usize).match with
  | .ok o => some o
  | _ => none

/-- The six results of a canonical pair, as octets. -/
def frOps (x y : fr.Fr) : Option (List (List Nat)) := do
  pure [← okArr (fr.add x y >>= fr.to_le), ← okArr (fr.sub x y >>= fr.to_le),
    ← okArr (fr.mul x y >>= fr.to_le), ← okArr (fr.inv x >>= fr.to_le),
    ← okArr (fr.sq x >>= fr.to_le), ← okArr (fr.neg x >>= fr.to_le)]

def fqOps (x y : fq.Fq) : Option (List (List Nat)) := do
  pure [← okArr (fq.add x y >>= fq.to_le), ← okArr (fq.sub x y >>= fq.to_le),
    ← okArr (fq.mul x y >>= fq.to_le), ← okArr (fq.inv x >>= fq.to_le),
    ← okArr (fq.sq x >>= fq.to_le), ← okArr (fq.neg x >>= fq.to_le)]

/-- Run one case (its words); `none` if it does not parse, else whether Lean agrees with Rust. -/
def runCase (ws : List String) : Option Bool :=
  match ws with
  | ["fr_ops", a, b, s, d, m, i, q, n] => do
    let some x ← decFr (← parseHex a) | some false
    let some y ← decFr (← parseHex b) | some false
    let exp ← [s, d, m, i, q, n].mapM parseHex
    pure ((← frOps x y) == exp)
  | ["fr_ops_reject", a, b] => do
    let x ← decFr (← parseHex a)
    let y ← decFr (← parseHex b)
    pure (x.isNone || y.isNone)
  | ["fq_ops", a, b, s, d, m, i, q, n] => do
    let some x ← decFq (← parseHex a) | some false
    let some y ← decFq (← parseHex b) | some false
    let exp ← [s, d, m, i, q, n].mapM parseHex
    pure ((← fqOps x y) == exp)
  | ["fq_ops_reject", a, b] => do
    let x ← decFq (← parseHex a)
    let y ← decFq (← parseHex b)
    pure (x.isNone || y.isNone)
  | ["fr_sqrt", a, r] => do
    let some x ← decFr (← parseHex a) | some false
    match (fr.sqrt x).match with
    | .ok none => pure (r == "-")
    | .ok (some y) => pure (some (← okArr (fr.to_le y)) == parseHex r)
    | _ => some false
  | _ => none

end DiffTest.JamCryptoField
