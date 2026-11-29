import DiffTest.Common
import Generated.JamPvm.Funs

/-! Differential cases for `crates/jam-pvm` (written by `crates/jam-difftest/src/pvm.rs`). -/

open Aeneas Aeneas.Std

namespace DiffTest.JamPvm

open DiffTest

/-- The case tags this module checks. -/
def tags : List String :=
  ["sext", "zeta", "mask_ext", "skip", "read_le", "imm_at"]

/-- An Aeneas slice holding `xs`; `none` if longer than `usize::MAX`. -/
def pvmSliceOf {α} (xs : List α) : Option (Slice α) :=
  if h : xs.length ≤ Usize.max then some (Slice.from xs h) else none

/-- A `u8` slice from hex. -/
def codeOf (s : String) : Option (Slice U8) := do
  pvmSliceOf ((← parseHex s).map (fun b => (⟨BitVec.ofNat 8 b⟩ : U8)))

/-- A `bool` slice from a string of `0`/`1`; `-` is empty. -/
def maskOf (s : String) : Option (Slice Bool) :=
  if s == "-" then pvmSliceOf [] else pvmSliceOf (s.toList.map (· == '1'))

def usize (s : String) : Option Usize := do pure ⟨BitVec.ofNat _ (← s.toNat?)⟩

/-- The value of an `ok` result; `none` for a panic or divergence. -/
def okVal {α} (r : Result α) : Option α :=
  match r.match with
  | .ok v => some v
  | _ => none

/-- Run one case (its words); `none` if it does not parse, else whether Lean agrees with Rust. -/
def runCase (ws : List String) : Option Bool :=
  match ws with
  | ["sext", n, x, out] => do
    let r := jam_pvm.sext (← usize n) ⟨BitVec.ofNat _ (← x.toNat?)⟩
    pure ((okVal r).map (·.val) == out.toNat?)
  | ["zeta", c, i, off, out] => do
    let r := jam_pvm.zeta (← codeOf c) (← usize i) (← usize off)
    pure ((okVal r).map (·.val) == out.toNat?)
  | ["mask_ext", k, i, off, out] => do
    let r := jam_pvm.mask_ext (← maskOf k) (← usize i) (← usize off)
    pure (okVal r == some (out == "1"))
  | ["skip", k, i, out] => do
    let r := jam_pvm.skip (← maskOf k) (← usize i)
    pure ((okVal r).map (·.val) == out.toNat?)
  | ["read_le", c, i, off, n, out] => do
    let r := jam_pvm.read_le (← codeOf c) (← usize i) (← usize off) (← usize n)
    pure ((okVal r).map (·.val) == out.toNat?)
  | ["imm_at", c, i, off, n, out] => do
    let r := jam_pvm.imm_at (← codeOf c) (← usize i) (← usize off) (← usize n)
    pure ((okVal r).map (·.val) == out.toNat?)
  | _ => none

end DiffTest.JamPvm
