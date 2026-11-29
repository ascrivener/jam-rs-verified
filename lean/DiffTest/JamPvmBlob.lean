import DiffTest.JamPvm
import DiffTest.JamPvmMemory

/-! Differential cases for `crates/jam-pvm/src/blob.rs` (written by `crates/jam-difftest/src/pvm_blob.rs`). -/

open Aeneas Aeneas.Std

namespace DiffTest.JamPvmBlob

open DiffTest jam_pvm

def tags : List String := ["pvm_parse", "pvm_vinst", "pvm_vblob", "pvm_deblob", "pvm_std"]

def bitsOf (m : List Bool) : String :=
  if m.isEmpty then "-" else String.mk (m.map fun b => if b then '1' else '0')

def numsOf (v : List Nat) : String :=
  if v.isEmpty then "-" else ",".intercalate (v.map toString)

def runCase (ws : List String) : Option Bool :=
  match ws with
  | ["pvm_parse", p, res] => do
    let r ← DiffTest.JamPvm.okVal (blob.parse (← DiffTest.JamPvm.codeOf p))
    let s := match r with
      | none => "-"
      | some b => s!"{DiffTest.JamPvmMemory.hexOf (b.code.val.map (·.val))}:{bitsOf b.mask.val}:{numsOf (b.jump_table.val.map (·.val))}"
    pure (s == res)
  | ["pvm_vinst", c, k, i, res] => do
    let r ← DiffTest.JamPvm.okVal
      (blob.v_inst (← DiffTest.JamPvm.codeOf c) (← DiffTest.JamPvm.maskOf k) (← DiffTest.JamPvm.usize i))
    pure ((if r then "1" else "0") == res)
  | ["pvm_vblob", c, k, res] => do
    let r ← DiffTest.JamPvm.okVal (blob.v_blob (← DiffTest.JamPvm.codeOf c) (← DiffTest.JamPvm.maskOf k))
    pure ((if r then "1" else "0") == res)
  | ["pvm_deblob", p, i, res] => do
    let r ← DiffTest.JamPvm.okVal (blob.deblob (← DiffTest.JamPvm.codeOf p) (← DiffTest.JamPvm.usize i))
    let s := match r with
      | none => "-"
      | some b => s!"{DiffTest.JamPvmMemory.hexOf (b.code.val.map (·.val))}:{bitsOf b.mask.val}:{numsOf (b.jump_table.val.map (·.val))}"
    pure (s == res)
  | ["pvm_std", b, a, probes, res] => do
    let r ← DiffTest.JamPvm.okVal
      (blob.standard_init (← DiffTest.JamPvm.codeOf b) (← DiffTest.JamPvm.codeOf a))
    match r with
    | none => pure (res == "-")
    | some (code, regs, m) =>
      let ps ← (probes.splitOn ",").mapM fun p => do DiffTest.JamPvmMemory.u32of (← p.toNat?)
      let cells ← ps.mapM fun p => do
        let v ← DiffTest.JamPvmMemory.okv (memory.Memory.read m p)
        let w ← DiffTest.JamPvmMemory.okv (memory.Memory.writable m p)
        let rd ← DiffTest.JamPvmMemory.okv (memory.Memory.readable m p)
        pure s!"{v.val}:{if w then "w" else if rd then "r" else "-"}"
      let s := s!"{DiffTest.JamPvmMemory.hexOf (code.val.map (·.val))}|{",".intercalate (regs.val.map (toString ·.val))}|{",".intercalate cells}"
      pure (s == res)
  | _ => none

end DiffTest.JamPvmBlob
