import DiffTest.JamPvm

/-! Differential cases for `jam_pvm::gas` (written by `crates/jam-difftest/src/pvm_gas.rs`). -/

open Aeneas Aeneas.Std

namespace DiffTest.JamPvmGas

open DiffTest DiffTest.JamPvm

/-- The case tags this module checks. -/
def tags : List String := ["cost_row", "instr_cost", "block_cost", "charge_gas", "charge_gas_cached"]

/-- A cost-table cell as `pvm_gas.rs` renders it. -/
def cell : jam_pvm.gas.CostExpr → String
  | .Const n => s!"C{n.val}"
  | .Overlap a b => s!"O{a.val}:{b.val}"
  | .OverlapShift a b => s!"S{a.val}:{b.val}"
  | .Memory => "M"
  | .Branch => "B"

def renderRow : Option jam_pvm.gas.CostRow → String
  | none => "-"
  | some r => ",".intercalate ([r.cycles, r.decode_slots, r.alu, r.load, r.store, r.mul, r.div].map cell)

def renderCost : Option (jam_pvm.instr.Instr × jam_pvm.gas.InstrCost) → String
  | none => "-"
  | some (_, c) =>
    ",".intercalate ([c.cycles, c.decode_slots, c.units.alu, c.units.load, c.units.store,
      c.units.mul, c.units.div].map (fun x => toString x.val))

/-- Run one case (its words); `none` if it does not parse, else whether Lean agrees with Rust. -/
def runCase (ws : List String) : Option Bool :=
  match ws with
  | ["cost_row", op, out] => do
    let r := jam_pvm.gas.cost_row ⟨BitVec.ofNat 8 (← op.toNat?)⟩
    pure ((okVal r).map renderRow == some out)
  | ["instr_cost", c, k, i, out] => do
    let jt ← pvmSliceOf ([] : List U32)
    let prog : jam_pvm.program.Program := ⟨← codeOf c, ← maskOf k, jt⟩
    let r := jam_pvm.gas.instr_cost prog (← usize i)
    pure ((okVal r).map renderCost == some out)
  | ["block_cost", c, k, i, out] => do
    let jt ← pvmSliceOf ([] : List U32)
    let prog : jam_pvm.program.Program := ⟨← codeOf c, ← maskOf k, jt⟩
    let o ← okVal (jam_pvm.gas.block_cost_opt prog (← usize i))
    let b ← okVal (jam_pvm.gas.block_cost prog (← usize i))
    let os := match o with
      | none => "-"
      | some v => toString v.val
    pure (s!"{os},{b.val}" == out)
  | ["charge_gas", c, k, i, g, ch, out] => do
    let jt ← pvmSliceOf ([] : List U32)
    let prog : jam_pvm.program.Program := ⟨← codeOf c, ← maskOf k, jt⟩
    let gv : U64 := ⟨BitVec.ofNat _ (← g.toNat?)⟩
    let (st, g2, ch2) ← okVal (jam_pvm.gas_charge.charge_gas prog (← usize i) gv (ch == "1"))
    let sts := match st with
      | .Cont => "cont"
      | .Oog => "oog"
      | _ => "other"
    pure (s!"{sts},{g2.val},{if ch2 then 1 else 0}" == out)
  | ["charge_gas_cached", c, k, i, g, ch, pre, out] => do
    let jt ← pvmSliceOf ([] : List U32)
    let prog : jam_pvm.program.Program := ⟨← codeOf c, ← maskOf k, jt⟩
    let gv : U64 := ⟨BitVec.ofNat _ (← g.toNat?)⟩
    let cache ← vecOfList pre (fun x => do pure (⟨BitVec.ofNat 64 (← x.toNat?)⟩ : U64))
    let ((st, g2, ch2), post) ←
      okVal (jam_pvm.gas_charge.charge_gas_cached prog cache (← usize i) gv (ch == "1"))
    let sts := match st with
      | .Cont => "cont"
      | .Oog => "oog"
      | _ => "other"
    let posts := if post.val.isEmpty then "-" else ",".intercalate (post.val.map (fun x => toString x.val))
    pure (s!"{sts},{g2.val},{if ch2 then 1 else 0};{posts}" == out)
  | _ => none

end DiffTest.JamPvmGas
