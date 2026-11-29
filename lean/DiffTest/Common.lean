import Aeneas

/-! Shared helpers of the differential tests (`lean/DiffTest.lean`): parsing the case lines that
`crates/jam-difftest` writes, and reading results of the generated Lean. -/

open Aeneas Aeneas.Std

namespace DiffTest

/-- Octets from hex; `-` is the empty string. -/
def parseHex (s : String) : Option (List Nat) :=
  if s == "-" then some [] else
  let cs := s.toList
  if cs.length % 2 != 0 then none else
  let digit (c : Char) : Option Nat :=
    if c.isDigit then some (c.toNat - '0'.toNat)
    else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10) else none
  let rec go : List Char → Option (List Nat)
    | a :: b :: rest => do pure (((← digit a) * 16 + (← digit b)) :: (← go rest))
    | _ => some []
  go cs

/-- An Aeneas `u8` vector holding `bs`; `none` if it would be longer than `usize::MAX`. -/
def vecOf (bs : List Nat) : Option (alloc.vec.Vec U8) :=
  let l := bs.map (fun b => (⟨BitVec.ofNat 8 b⟩ : U8))
  if h : l.length ≤ Usize.max then some (alloc.vec.Vec.from l h) else none

/-- An Aeneas `u8` slice holding `bs`; `none` if it would be longer than `usize::MAX`. -/
def sliceOf (bs : List Nat) : Option (Slice U8) :=
  let l := bs.map (fun b => (⟨BitVec.ofNat 8 b⟩ : U8))
  if h : l.length ≤ Usize.max then some (Slice.from l h) else none

/-- A comma-separated list (`-` if empty) parsed element-wise into an Aeneas vector. -/
def vecOfList {α : Type} (s : String) (f : String → Option α) : Option (alloc.vec.Vec α) := do
  let xs ← if s == "-" then some [] else (s.splitOn ",").mapM f
  if h : xs.length ≤ Usize.max then some (alloc.vec.Vec.from xs h) else none

/-- A list's last element and the rest. -/
def splitLast (xs : List String) : Option (List String × String) := do
  pure (xs.dropLast, ← xs.getLast?)

/-- The octets of an `ok` result; `none` for a panic or divergence. -/
def okBytes (r : Result (alloc.vec.Vec U8)) : Option (List Nat) :=
  match r.match with
  | .ok v => some (v.val.map (·.val))
  | _ => none

/-- Comma-separated decimals; `-` is the empty list. -/
def parseNums (s : String) : Option (List Nat) :=
  if s == "-" then some [] else (s.splitOn ",").mapM String.toNat?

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

end DiffTest
