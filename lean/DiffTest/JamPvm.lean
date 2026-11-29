import DiffTest.Common
import Generated.JamPvm.Funs

/-! Differential cases for `crates/jam-pvm` (written by `crates/jam-difftest/src/pvm.rs`). -/

open Aeneas Aeneas.Std

namespace DiffTest.JamPvm

open DiffTest

/-- The case tags this module checks. -/
def tags : List String :=
  ["sext", "zeta", "mask_ext", "skip", "read_le", "imm_at", "offset_at", "decode", "term", "alu", "alu3", "alu2i", "alu2",
    "ctl", "exec", "psi", "psim"]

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

/-- The functions of `jam_pvm::alu` by name. -/
def aluApply (op : String) (a b d : U64) : Option (Result U64) :=
  match op with
  | "add_64" => some (jam_pvm.alu.add_64 a b)
  | "sub_64" => some (jam_pvm.alu.sub_64 a b)
  | "mul_64" => some (jam_pvm.alu.mul_64 a b)
  | "div_u_64" => some (jam_pvm.alu.div_u_64 a b)
  | "div_s_64" => some (jam_pvm.alu.div_s_64 a b)
  | "rem_u_64" => some (jam_pvm.alu.rem_u_64 a b)
  | "rem_s_64" => some (jam_pvm.alu.rem_s_64 a b)
  | "shlo_l_64" => some (jam_pvm.alu.shlo_l_64 a b)
  | "shlo_r_64" => some (jam_pvm.alu.shlo_r_64 a b)
  | "shar_r_64" => some (jam_pvm.alu.shar_r_64 a b)
  | "and" => some (jam_pvm.alu.and a b)
  | "xor" => some (jam_pvm.alu.xor a b)
  | "or" => some (jam_pvm.alu.or a b)
  | "and_inv" => some (jam_pvm.alu.and_inv a b)
  | "or_inv" => some (jam_pvm.alu.or_inv a b)
  | "xnor" => some (jam_pvm.alu.xnor a b)
  | "mul_upper_s_s" => some (jam_pvm.alu.mul_upper_s_s a b)
  | "mul_upper_u_u" => some (jam_pvm.alu.mul_upper_u_u a b)
  | "mul_upper_s_u" => some (jam_pvm.alu.mul_upper_s_u a b)
  | "set_lt_u" => some (jam_pvm.alu.set_lt_u a b)
  | "set_lt_s" => some (jam_pvm.alu.set_lt_s a b)
  | "rot_l_64" => some (jam_pvm.alu.rot_l_64 a b)
  | "rot_r_64" => some (jam_pvm.alu.rot_r_64 a b)
  | "max" => some (jam_pvm.alu.max a b)
  | "max_u" => some (jam_pvm.alu.max_u a b)
  | "min" => some (jam_pvm.alu.min a b)
  | "min_u" => some (jam_pvm.alu.min_u a b)
  | "cmov_iz" => some (jam_pvm.alu.cmov_iz a b d)
  | "cmov_nz" => some (jam_pvm.alu.cmov_nz a b d)
  | "add_32" => some (jam_pvm.alu.add_32 a b)
  | "sub_32" => some (jam_pvm.alu.sub_32 a b)
  | "mul_32" => some (jam_pvm.alu.mul_32 a b)
  | "div_u_32" => some (jam_pvm.alu.div_u_32 a b)
  | "div_s_32" => some (jam_pvm.alu.div_s_32 a b)
  | "rem_u_32" => some (jam_pvm.alu.rem_u_32 a b)
  | "rem_s_32" => some (jam_pvm.alu.rem_s_32 a b)
  | "shlo_l_32" => some (jam_pvm.alu.shlo_l_32 a b)
  | "shlo_r_32" => some (jam_pvm.alu.shlo_r_32 a b)
  | "shar_r_32" => some (jam_pvm.alu.shar_r_32 a b)
  | "rot_l_32" => some (jam_pvm.alu.rot_l_32 a b)
  | "rot_r_32" => some (jam_pvm.alu.rot_r_32 a b)
  | _ => none

/-- Run one case (its words); `none` if it does not parse, else whether Lean agrees with Rust. -/
def runCase (ws : List String) : Option Bool :=
  match ws with
  | ["sext", n, x, out] => do
    let r := jam_pvm.operands.sext (← usize n) ⟨BitVec.ofNat _ (← x.toNat?)⟩
    pure ((okVal r).map (·.val) == out.toNat?)
  | ["zeta", c, i, off, out] => do
    let r := jam_pvm.operands.zeta (← codeOf c) (← usize i) (← usize off)
    pure ((okVal r).map (·.val) == out.toNat?)
  | ["mask_ext", k, i, off, out] => do
    let r := jam_pvm.operands.mask_ext (← maskOf k) (← usize i) (← usize off)
    pure (okVal r == some (out == "1"))
  | ["skip", k, i, out] => do
    let r := jam_pvm.operands.skip (← maskOf k) (← usize i)
    pure ((okVal r).map (·.val) == out.toNat?)
  | ["read_le", c, i, off, n, out] => do
    let r := jam_pvm.operands.read_le (← codeOf c) (← usize i) (← usize off) (← usize n)
    pure ((okVal r).map (·.val) == out.toNat?)
  | ["imm_at", c, i, off, n, out] => do
    let r := jam_pvm.operands.imm_at (← codeOf c) (← usize i) (← usize off) (← usize n)
    pure ((okVal r).map (·.val) == out.toNat?)
  | ["offset_at", c, i, off, n, out] => do
    let r := jam_pvm.decode.offset_at (← codeOf c) (← usize i) (← usize off) (← usize n)
    pure ((okVal r).map (·.val) == out.toInt?)
  | ["alu", op, a, b, d, out] => do
    let u (t : String) : Option U64 := do pure ⟨BitVec.ofNat _ (← t.toNat?)⟩
    let r ← aluApply op (← u a) (← u b) (← u d)
    pure ((okVal r).map (·.val) == out.toNat?)
  | ["alu2", op, a, out] => do
    let o ← (okVal (jam_pvm.instr.two_reg_op_of ⟨BitVec.ofNat 8 (← op.toNat?)⟩)).join
    let r := jam_pvm.alu.two_reg_alu o ⟨BitVec.ofNat _ (← a.toNat?)⟩
    pure ((okVal r).map (·.val) == out.toNat?)
  | ["alu2i", op, a, b, x, out] => do
    let u (t : String) : Option U64 := do pure ⟨BitVec.ofNat _ (← t.toNat?)⟩
    let o ← (okVal (jam_pvm.instr.two_reg_imm_op_of ⟨BitVec.ofNat 8 (← op.toNat?)⟩)).join
    let r := jam_pvm.alu.two_reg_imm_alu o (← u a) (← u b) (← u x)
    let expect : Option Nat := if out == "-" then none else out.toNat?
    pure ((okVal r).map (·.map (·.val)) == some expect)
  | ["alu3", op, a, b, d, out] => do
    let u (t : String) : Option U64 := do pure ⟨BitVec.ofNat _ (← t.toNat?)⟩
    let o ← (okVal (jam_pvm.instr.three_reg_op_of ⟨BitVec.ofNat 8 (← op.toNat?)⟩)).join
    let r := jam_pvm.alu.three_reg_alu o (← u a) (← u b) (← u d)
    pure ((okVal r).map (·.val) == out.toNat?)
  | ["term", op, out] => do
    let r := jam_pvm.terminator.is_terminator ⟨BitVec.ofNat 8 (← op.toNat?)⟩
    pure (okVal r == some (out == "1"))
  | ["decode", c, k, i, out] => do
    let r := jam_pvm.decode.decode (← codeOf c) (← maskOf k) (← usize i)
    pure ((okVal r).map renderInstr == some out)
  | ["ctl", c, k, j, i, b, cnd, a, out] => do
    let jt ← if j == "-" then pure [] else
      (j.splitOn ",").mapM (fun t => do pure (⟨BitVec.ofNat 32 (← t.toNat?)⟩ : U32))
    let p : jam_pvm.program.Program :=
      { code := ← codeOf c, mask := ← maskOf k, jump_table := ← pvmSliceOf jt }
    let i ← usize i
    let b : I128 := ⟨BitVec.ofInt 128 (← b.toInt?)⟩
    let a : U64 := ⟨BitVec.ofNat 64 (← a.toNat?)⟩
    let bit (r : Result Bool) : Option String := (okVal r).map (fun x => if x then "1" else "0")
    let num (r : Result Usize) : Option String := (okVal r).map (fun x => toString x.val)
    let jump (r : Result (jam_pvm.exec.Status × Usize)) : Option String :=
      (okVal r).map fun (s, pc) =>
        (match s with | .Cont => "C" | .Halt => "H" | .Panic => "P" | _ => "?") ++ ":" ++
          toString pc.val
    let fs := [bit (jam_pvm.control.is_instr_start p i), bit (jam_pvm.control.follows_terminator p i),
      bit (jam_pvm.control.is_block_start p i), bit (jam_pvm.control.is_block_start_int p b),
      num (jam_pvm.control.block_start_of p i), num (jam_pvm.control.next p i),
      jump (jam_pvm.control.sjump p i b), jump (jam_pvm.control.branch p i b (cnd == "1")),
      jump (jam_pvm.control.djump p i a)]
    pure (fs.mapM id == some (out.splitOn ","))
  | ["exec", c, k, j, i, rs, out] => do
    let jt ← if j == "-" then pure [] else
      (j.splitOn ",").mapM (fun t => do pure (⟨BitVec.ofNat 32 (← t.toNat?)⟩ : U32))
    let code ← codeOf c
    let mask ← maskOf k
    let p : jam_pvm.program.Program := { code := code, mask := mask, jump_table := ← pvmSliceOf jt }
    let i ← usize i
    let rl ← (rs.splitOn ",").mapM (fun t => do pure (⟨BitVec.ofNat 64 (← t.toNat?)⟩ : U64))
    let regs : Std.Array U64 13#usize ← if h : rl.length = (13#usize).val then pure (Array.make 13#usize rl h) else none
    let ins ← (okVal (jam_pvm.decode.decode code mask i)).join
    let (s, pc, r) ← okVal (jam_pvm.exec.exec_reg p i ins regs)
    let st := match s with
      | .Cont => "C" | .Halt => "H" | .Panic => "P" | .Host h => "h" ++ toString h.val | _ => "?"
    let rr := ",".intercalate (r.val.map (fun x => toString x.val))
    pure (st ++ ":" ++ toString pc.val ++ ":" ++ rr == out)
  | ["psi", ph, i, gas, ch, rs, pages, out] => do
    let p ← codeOf ph
    let i ← usize i
    let gas : U64 := ⟨BitVec.ofNat 64 (← gas.toNat?)⟩
    let rl ← (rs.splitOn ",").mapM (fun t => do pure (⟨BitVec.ofNat 64 (← t.toNat?)⟩ : U64))
    let regs : Std.Array U64 13#usize ←
      if h : rl.length = (13#usize).val then pure (Array.make 13#usize rl h) else none
    let ps : List (Nat × jam_pvm.memory.Perm) ← if pages == "-" then pure [] else
      (pages.splitOn ",").mapM fun t => do
        match t.splitOn ":" with
        | [pg, "r"] => pure ((← pg.toNat?), .Read)
        | [pg, "w"] => pure ((← pg.toNat?), .Write)
        | _ => none
    let mem ← ps.foldlM (fun m (pg, acc) =>
      okVal (jam_pvm.memory.Memory.set_page m ⟨BitVec.ofNat 32 (pg * 4096)⟩ acc)) (← okVal jam_pvm.memory.Memory.empty)
    let ((s, pc, g, c), r, m) ← okVal (jam_pvm.exec.psi p i gas (ch == "1") regs mem)
    let st := match s with
      | .Cont => "C" | .Halt => "H" | .Panic => "P" | .Oog => "O"
      | .Fault a => "F" ++ toString a.val | .Host h => "h" ++ toString h.val
    let probes ← [0xFFFF, 0x1FFFF, 0x20000, 0x20001, 0x21000, 0x21FFF].mapM fun a =>
      (okVal (jam_pvm.memory.Memory.read m ⟨BitVec.ofNat 32 a⟩)).map (fun b => toString b.val)
    let rr := ",".intercalate (r.val.map (fun x => toString x.val))
    pure (st ++ ":" ++ toString pc.val ++ ":" ++ toString g.val ++ ":" ++ (if c then "1" else "0") ++
      ":" ++ rr ++ ":" ++ ",".intercalate probes == out)
  | ["psim", bh, i, gas, ah, out] => do
    let b ← codeOf bh
    let a ← codeOf ah
    let i ← usize i
    let gas : U64 := ⟨BitVec.ofNat 64 (← gas.toNat?)⟩
    let ((u, o), _) ← okVal (jam_pvm.psi_m.psi_m (jam_pvm.psi_h.NullHost.Insts.Jam_pvmPsi_hHost jam_pvm.memory.Memory.Insts.Jam_pvmMemMem) b i gas a ())
    let os := match o with
      | .Oog => "O" | .Panic => "P"
      | .Ok v => "K" ++ (if v.val.isEmpty then "-" else String.join (v.val.map fun x =>
          let s := (Nat.toDigits 16 x.val).asString; if s.length < 2 then "0" ++ s else s))
    pure (toString u.val ++ ":" ++ os == out)
  | _ => none

end DiffTest.JamPvm
