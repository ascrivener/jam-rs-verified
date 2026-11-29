import DiffTest.Common
import Generated.JamErasure.Funs

/-! Differential cases for `crates/jam-erasure` (written by `crates/jam-difftest/src/erasure.rs`).

Formats as there: decimal numbers; lists comma-separated (`-` if empty); lists of lists
`;`-separated (`-` if none, `.` for an empty inner list); octets in hex (`-` if empty); `none`. -/

open Aeneas Aeneas.Std

namespace DiffTest.JamErasure

open DiffTest

/-- The case tags this module checks. -/
def tags : List String :=
  ["gf_add", "gf_mul", "gf_inv", "to_field", "of_field", "original_shards", "padded_shards",
   "code_index", "lagrange", "interpolate", "encode", "recover"]

def u16 (s : String) : Option U16 := do
  let x ← s.toNat?
  if x < 2 ^ 16 then some ⟨BitVec.ofNat 16 x⟩ else none

def usize (s : String) : Option Usize := do
  let x ← s.toNat?
  if x ≤ Usize.max then some ⟨BitVec.ofNat _ x⟩ else none

def listOf {α : Type} (s : String) (f : String → Option α) : Option (List α) :=
  if s == "-" then some [] else (s.splitOn ",").mapM f

def sliceOfList {α : Type} (xs : List α) : Option (Slice α) :=
  if h : xs.length ≤ Usize.max then some (Slice.from xs h) else none

def vecOfList' {α : Type} (xs : List α) : Option (alloc.vec.Vec α) :=
  if h : xs.length ≤ Usize.max then some (alloc.vec.Vec.from xs h) else none

/-- A `;`-separated list of items (`-` if none). -/
def items (s : String) : List String := if s == "-" then [] else s.splitOn ";"

/-- Rows of words: `.` is an empty row. -/
def parseRows (s : String) : Option (List (List Nat)) :=
  (items s).mapM fun r => if r == "." then some [] else listOf r String.toNat?

def rowsSlice (s : String) : Option (Slice (alloc.vec.Vec U16)) := do
  let rs ← (items s).mapM fun r => do
    vecOfList' (← if r == "." then some [] else listOf r u16)
  sliceOfList rs

/-- Octets in hex, `.` for empty. -/
def hexItem (s : String) : Option (List Nat) := if s == "." then some [] else parseHex s

def chunksIn (s : String) : Option (Slice (alloc.vec.Vec U8 × Usize)) := do
  let cs ← (items s).mapM fun it => do
    let [x, j] := it.splitOn ":" | none
    pure ((← vecOf (← hexItem x)), (← usize j))
  sliceOfList cs

def okNat {α : Type} (val : α → Nat) (r : Result α) : Option Nat :=
  match r.match with
  | .ok v => some (val v)
  | _ => none

def okWords (r : Result (alloc.vec.Vec U16)) : Option (List Nat) :=
  match r.match with
  | .ok v => some (v.val.map (·.val))
  | _ => none

def okRows (r : Result (alloc.vec.Vec (alloc.vec.Vec U16))) : Option (List (List Nat)) :=
  match r.match with
  | .ok m => some (m.val.map fun row => row.val.map (·.val))
  | _ => none

/-- `none` as `some none`; a panic or divergence as `none`. -/
def okChunks (r : Result (Option (alloc.vec.Vec (alloc.vec.Vec U8)))) :
    Option (Option (List (List Nat))) :=
  match r.match with
  | .ok o => some (o.map fun cs => cs.val.map fun c => c.val.map (·.val))
  | _ => none

def okBlob (r : Result (Option (alloc.vec.Vec U8))) : Option (Option (List Nat)) :=
  match r.match with
  | .ok o => some (o.map fun c => c.val.map (·.val))
  | _ => none

/-- Run one case (its words); `none` if it does not parse, else whether Lean agrees with Rust. -/
def runCase (ws : List String) : Option Bool :=
  match ws with
  | ["gf_add", a, b, out] => do
    pure (okNat (·.val) (jam_erasure.gf_add (← u16 a) (← u16 b)) == some (← out.toNat?))
  | ["gf_mul", a, b, out] => do
    pure (okNat (·.val) (jam_erasure.gf_mul (← u16 a) (← u16 b)) == some (← out.toNat?))
  | ["gf_inv", a, out] => do
    pure (okNat (·.val) (jam_erasure.gf_inv (← u16 a)) == some (← out.toNat?))
  | ["to_field", a, out] => do
    pure (okNat (·.val) (jam_erasure.to_field (← u16 a)) == some (← out.toNat?))
  | ["of_field", a, out] => do
    pure (okNat (·.val) (jam_erasure.of_field (← u16 a)) == some (← out.toNat?))
  | ["original_shards", v, out] => do
    pure (okNat (·.val) (jam_erasure.original_shards (← usize v)) == some (← out.toNat?))
  | ["padded_shards", d, out] => do
    pure (okNat (·.val) (jam_erasure.padded_shards (← usize d)) == some (← out.toNat?))
  | ["code_index", d, j, out] => do
    pure (okNat (·.val) (jam_erasure.code_index (← usize d) (← usize j)) == some (← out.toNat?))
  | ["lagrange", src, tgt, out] => do
    let r := jam_erasure.lagrange (← sliceOfList (← listOf src usize))
      (← sliceOfList (← listOf tgt usize))
    pure (okRows r == some (← parseRows out))
  | ["interpolate", m, w, out] => do
    let r := jam_erasure.interpolate (← rowsSlice m) (← sliceOfList (← listOf w u16))
    pure (okWords r == some (← listOf out String.toNat?))
  | ["encode", v, data, out] => do
    let want ← if out == "none" then some none else some <$> (items out).mapM hexItem
    pure (okChunks (jam_erasure.encode (← usize v) (← sliceOf (← parseHex data))) == some want)
  | ["recover", v, c, out] => do
    let want ← if out == "none" then some none else some <$> hexItem out
    pure (okBlob (jam_erasure.recover (← usize v) (← chunksIn c)) == some want)
  | _ => none

end DiffTest.JamErasure
