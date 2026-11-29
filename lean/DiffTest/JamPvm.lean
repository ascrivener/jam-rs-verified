import DiffTest.Common
import Generated.JamPvm.Funs

/-! Differential cases for `crates/jam-pvm` (written by `crates/jam-difftest/src/pvm.rs`). -/

open Aeneas Aeneas.Std

namespace DiffTest.JamPvm

open DiffTest

/-- The case tags this module checks. -/
def tags : List String :=
  ["sext", "zeta", "mask_ext", "skip", "read_le", "imm_at", "offset_at", "decode"]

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

/-- An opcode enumeration's discriminant (its opcode). -/
def disc {α} [Aeneas.Std.Discriminant α Isize] (o : α) : String := toString (read_discriminant o : Isize).val

/-- A register as its index, via the generated `Reg::index`. -/
def rg (r : jam_pvm.instr.Reg) : String :=
  match okVal (jam_pvm.instr.Reg.index r) with
  | some k => toString k.val
  | none => "?"

/-- A decoded instruction as `crates/jam-difftest/src/pvm.rs` renders it. -/
def renderInstr : Option jam_pvm.instr.Instr → String
  | none => "-"
  | some ins =>
    let fs : List String := match ins with
      | .NoArgs o => [disc o]
      | .OneImm o x => [disc o, toString x.val]
      | .RegExtImm o a x => [disc o, rg a, toString x.val]
      | .TwoImm o x y => [disc o, toString x.val, toString y.val]
      | .OneOffset o x => [disc o, toString x.val]
      | .RegImm o a x => [disc o, rg a, toString x.val]
      | .RegTwoImm o a x y => [disc o, rg a, toString x.val, toString y.val]
      | .RegImmOffset o a x y => [disc o, rg a, toString x.val, toString y.val]
      | .TwoReg o d a => [disc o, rg d, rg a]
      | .TwoRegImm o a b x => [disc o, rg a, rg b, toString x.val]
      | .TwoRegOffset o a b x => [disc o, rg a, rg b, toString x.val]
      | .TwoRegTwoImm o a b x y =>
        [disc o, rg a, rg b, toString x.val, toString y.val]
      | .ThreeReg o a b d => [disc o, rg a, rg b, rg d]
    ",".intercalate fs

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
  | ["offset_at", c, i, off, n, out] => do
    let r := jam_pvm.instr.offset_at (← codeOf c) (← usize i) (← usize off) (← usize n)
    pure ((okVal r).map (·.val) == out.toInt?)
  | ["decode", c, k, i, out] => do
    let r := jam_pvm.instr.decode (← codeOf c) (← maskOf k) (← usize i)
    pure ((okVal r).map renderInstr == some out)
  | _ => none

end DiffTest.JamPvm
