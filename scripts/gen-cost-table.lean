import PVM.Tables

/-! Writes jam-lean's gas cost table `PVM.costRow?` (GP v0.8.1 §A.10) for every octet, one line per
opcode: `op cells`, `cells` being `-` for an opcode outside U, else the seven cells comma-separated
(`C<n>`, `O<a>:<b>`, `S<a>:<b>`, `M`, `B`), as `crates/jam-pvm/src/gas.rs`'s tests render
`cost_row`. Regenerate the test data with

    cd lean && lake env lean --run ../scripts/gen-cost-table.lean > ../crates/jam-pvm/tests/data/cost_table.txt
-/

open PVM

def cell : CostExpr → String
  | .const n => s!"C{n}"
  | .overlap a b => s!"O{a}:{b}"
  | .overlapShift a b => s!"S{a}:{b}"
  | .memory => "M"
  | .branch => "B"

def main : IO Unit := do
  for op in List.range 256 do
    let s := match costRow? op with
      | none => "-"
      | some r => ",".intercalate
          ([r.cycles, r.decodeSlots, r.alu, r.load, r.store, r.mul, r.div].map cell)
    IO.println s!"{op} {s}"
