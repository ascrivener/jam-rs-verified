import DiffTest.JamPvm
import DiffTest.JamPvmMemory

/-! Differential cases for `crates/jam-pvm/src/exec_mem.rs` (written by
`crates/jam-difftest/src/pvm_exec_mem.rs`): the generated `exec_mem` on a memory, a register file and
an instruction built with the generated opcode tables. -/

open Aeneas Aeneas.Std

namespace DiffTest.JamPvmExecMem

open DiffTest jam_pvm DiffTest.JamPvmMemory

def tags : List String := ["pvm_xmem"]

def u8of (n : Nat) : Option U8 := if n < 2 ^ 8 then some ⟨BitVec.ofNat 8 n⟩ else none

def regsOf (s : String) : Option (Std.Array U64 13#usize) := do
  let l ← (items s).mapM fun v => do u64of (← v.toNat?)
  if h : l.length = 13 then some (Std.Array.from l (by simp [h])) else none

def regsStr (r : Std.Array U64 13#usize) : String :=
  ",".intercalate (r.val.map fun x => toString x.val)

def statusStr : exec.Status → String
  | .Cont => "cont"
  | .Halt => "halt"
  | .Panic => "panic"
  | .Oog => "oog"
  | .Fault a => s!"fault:{a.val}"
  | .Host h => s!"host:{h.val}"

/-- The instruction, built with the generated opcode tables and `reg_idx`. -/
def instrOf (kind op ra rb : Nat) (x y : U64) : Option instr.Instr := do
  let o ← u8of op
  let a ← okv (instr.reg_idx (← u8of ra))
  let b ← okv (instr.reg_idx (← u8of rb))
  match kind with
  | 0 => pure (.TwoImm (← (← okv (instr.two_imm_op_of o))) x y)
  | 1 => pure (.RegImm (← (← okv (instr.reg_imm_op_of o))) a x)
  | 2 => pure (.RegTwoImm (← (← okv (instr.reg_two_imm_op_of o))) a x y)
  | _ => pure (.TwoRegImm (← (← okv (instr.two_reg_imm_op_of o))) a b x)

def runCase (ws : List String) : Option Bool :=
  match ws with
  | ["pvm_xmem", pages, writes, regs, kind, op, ra, rb, x, y, mask, i, win, st, pc, regs', h] => do
    let m ← build pages writes
    let r ← regsOf regs
    let ins ← instrOf (← kind.toNat?) (← op.toNat?) (← ra.toNat?) (← rb.toNat?)
      (← u64of (← x.toNat?)) (← u64of (← y.toNat?))
    let code ← JamPvm.pvmSliceOf (List.replicate 8 (0#u8))
    let prog : program.Program :=
      { code := code, mask := ← JamPvm.maskOf mask, jump_table := ← JamPvm.pvmSliceOf [] }
    let ((s, pc'), r', m') ← okv (exec_mem.exec_mem prog (← JamPvm.usize i) ins r m)
    let hx ← readN m' (← u32of (← win.toNat?)) 12#usize
    pure (statusStr s == st && toString pc'.val == pc && regsStr r' == regs' && hx == h)
  | _ => none

end DiffTest.JamPvmExecMem
