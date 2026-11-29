import RecompArm64.Insts

/-!
# The instructions of the charge sequence and the stubs (group 2d), and one LNSym step of each

Kernel-only. Builders give LNSym's decoded form (what `lnsymOf` maps the Rust instructions to).
-/

namespace Recomp.Arm64.Misc

open Recomp.Arm64

/-- 64-bit `LDR`/`STR Xt, [Xn, #8·imm12]` (unsigned offset). `opc` 0 = store, 1 = load. -/
def ldstX (opc : BitVec 2) (t n : BitVec 5) (imm12 : BitVec 12) : ArmInst :=
  .LDST (.Reg_unsigned_imm { size := 3#2, V := 0#1, opc := opc, imm12 := imm12, Rn := n, Rt := t })

/-- The byte offset of an unsigned-offset 64-bit access. -/
def off8 (imm12 : BitVec 12) : BitVec 64 := (BitVec.zeroExtend 64 imm12) <<< 3

theorem exec_ldrX (s : ArmState) (t n : BitVec 5) (imm12 : BitVec 12) (ht : t ≠ 31#5)
    (hn : n ≠ 31#5) :
    exec_inst (ldstX 1#2 t n imm12) s =
      write_pc (read_pc s + 4#64)
        (write_gpr 64 t (read_mem_bytes 8 (read_gpr 64 n s + off8 imm12) s) s) := by
  simp only [ldstX, exec_inst, LDST.exec_reg_imm_unsigned_offset, LDST.exec_reg_imm_common]
  simp [LDST.supported_reg_imm, LDST.reg_imm_constrain_unpredictable, LDST.reg_imm_operation,
    write_gpr_zr, ht, hn, off8]
  have h1 : (1#2 : BitVec 2).lsb 1 = 0#1 := by decide
  simp [h1]

theorem exec_strX (s : ArmState) (t n : BitVec 5) (imm12 : BitVec 12) (ht : t ≠ 31#5)
    (hn : n ≠ 31#5) :
    exec_inst (ldstX 0#2 t n imm12) s =
      write_pc (read_pc s + 4#64)
        (write_mem_bytes 8 (read_gpr 64 n s + off8 imm12) (read_gpr 64 t s) s) := by
  simp only [ldstX, exec_inst, LDST.exec_reg_imm_unsigned_offset, LDST.exec_reg_imm_common]
  simp [LDST.supported_reg_imm, LDST.reg_imm_constrain_unpredictable, LDST.reg_imm_operation,
    read_gpr_zr, ht, hn, off8, ldst_read]
  rfl

end Recomp.Arm64.Misc
