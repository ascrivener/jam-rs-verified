import DiffTest.Common
import Generated.JamShuffle.Funs

/-! Differential cases for `crates/jam-shuffle` (written by `crates/jam-difftest/src/shuffle.rs`). -/

open Aeneas Aeneas.Std

namespace DiffTest.JamShuffle

open DiffTest

/-- The case tags this module checks. -/
def tags : List String := ["shuffle"]

/-- `u32` values as Aeneas scalars; `none` if one is out of range. -/
def u32s (xs : List Nat) : Option (List U32) :=
  xs.mapM fun x => if x < 2 ^ 32 then some ⟨BitVec.ofNat 32 x⟩ else none

/-- An Aeneas `u32` vector holding `xs`. -/
def vecU32 (xs : List Nat) : Option (alloc.vec.Vec U32) := do
  let l ← u32s xs
  if h : l.length ≤ Usize.max then some (alloc.vec.Vec.from l h) else none

/-- An Aeneas `u32` slice holding `xs`. -/
def sliceU32 (xs : List Nat) : Option (Slice U32) := do
  let l ← u32s xs
  if h : l.length ≤ Usize.max then some (Slice.from l h) else none

/-- The values of an `ok` `u32` vector; `none` for a panic or divergence. -/
def okU32s (r : Result (alloc.vec.Vec U32)) : Option (List Nat) :=
  match r.match with
  | .ok v => some (v.val.map (·.val))
  | _ => none

/-- Run one case (its words); `none` if it does not parse, else whether Lean agrees with Rust. -/
def runCase (ws : List String) : Option Bool :=
  match ws with
  | ["shuffle", sv, rv, out] => do
    let out ← parseNums out
    let r := jam_shuffle.shuffle core.marker.CopyU32 (← vecU32 (← parseNums sv))
      (← sliceU32 (← parseNums rv))
    pure (okU32s r == some out)
  | _ => none

end DiffTest.JamShuffle
