import RecompArm64.Step
import Spec.JamPvm.ExecMem

/-! Probe: cost of kernel-only memory reasoning in LNSym (scratch, not for the repo). -/




namespace Recomp.Arm64.Probe

open RecompilerCore

/-! ### 1. Byte-level frame of `write_mem_bytes` (replaces `Memory.read_write_bytes_different`) -/

theorem read_mem_write_mem (x a : BitVec 64) (v : BitVec 8) (s : ArmState) :
    read_mem x (write_mem a v s) = if x = a then v else read_mem x s := by
  simp only [read_mem, write_mem, read_store, write_store]

theorem toNat_sub_succ (x a : BitVec 64) :
    (x - (a + 1#64)).toNat = ((x - a).toNat + (2 ^ 64 - 1)) % 2 ^ 64 := by
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  have := x.isLt; have := a.isLt
  omega

theorem read_mem_write_mem_bytes_ne (n : Nat) (x a : BitVec 64) (v : BitVec (n * 8))
    (s : ArmState) (h : n ≤ (x - a).toNat) :
    read_mem x (write_mem_bytes n a v s) = read_mem x s := by
  induction n generalizing a s with
  | zero => rfl
  | succ n ih =>
    simp only [write_mem_bytes]
    rw [ih _ _ _ ?_, read_mem_write_mem, if_neg]
    · intro e; subst e; simp at h
    · rw [toNat_sub_succ]; have := (x - a).isLt; omega

/-- Byte `k` of a write of `n` bytes. -/
theorem read_mem_write_mem_bytes_eq (n k : Nat) (a : BitVec 64) (v : BitVec (n * 8))
    (s : ArmState) (hk : k < n) (hn : n ≤ 2 ^ 64) :
    read_mem (a + BitVec.ofNat 64 k) (write_mem_bytes n a v s) = v.extractLsb' (8 * k) 8 := by
  induction n generalizing a s k with
  | zero => omega
  | succ n ih =>
    simp only [write_mem_bytes]
    cases k with
    | zero =>
      rw [read_mem_write_mem_bytes_ne, read_mem_write_mem, if_pos (by simp)]
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; have := a.isLt; omega
    | succ k =>
      have e : a + BitVec.ofNat 64 (k + 1) = (a + 1#64) + BitVec.ofNat 64 k := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
      rw [e, ih k (a + 1#64) _ _ (by omega) (by omega)]
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      simp [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
      rw [show 8 + (8 * k + j) = 8 * (k + 1) + j by omega]
      simp [show 8 * k + j < n * 8 by omega, show 8 * (k + 1) + j < (n + 1) * 8 by omega]


/-! ### 2. MemRel: a load of `n` bytes inside the region, a store of `n` bytes -/

theorem read_mem_bytes_succ (n : Nat) (a : BitVec 64) (s : ArmState) :
    (read_mem_bytes (n + 1) a s).toNat = (read_mem a s).toNat + 256 * (read_mem_bytes n (a + 1#64) s).toNat := by
  simp only [read_mem_bytes, BitVec.toNat_cast, BitVec.toNat_append]
  rw [← Nat.shiftLeft_add_eq_or_of_lt (read_mem a s).isLt, Nat.shiftLeft_eq]
  omega

theorem memRel_load (L : Layout) (s : ArmState) (μ : PVM.Memory)
    (hm : MemRel target L s μ) (n a : Nat) (ha : a + n ≤ 2 ^ 32) :
    (read_mem_bytes n (L.memBase + BitVec.ofNat 64 a) s).toNat = PVM.Num.decodeLE (μ.readN a n) := by
  induction n generalizing a with
  | zero => simp [read_mem_bytes, Spec.Pvm.readN_zero, Spec.Pvm.decodeLE_nil]
  | succ n ih =>
    rw [read_mem_bytes_succ, Spec.Pvm.readN_succ, Spec.Pvm.decodeLE_cons,
      show L.memBase + BitVec.ofNat 64 a + 1#64 = L.memBase + BitVec.ofNat 64 (a + 1) by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp <;> omega,
      ih (a + 1) (by omega)]
    have := hm.1 a (by omega)
    simp only [target, isa] at this
    rw [this]; rfl

theorem pages_write (μ : PVM.Memory) (i : Nat) (v : UInt8) : (μ.write i v).pages = μ.pages := by
  rw [Spec.Pvm.write_eq]

/-- One byte stored in the region keeps `MemRel` with jam-lean's write. -/
theorem memRel_write (L : Layout) (hd : LayoutDisjoint L) (s : ArmState) (μ : PVM.Memory)
    (hm : MemRel target L s μ) (a : Nat) (ha : a < 2 ^ 32) (b : BitVec 8) :
    MemRel target L (write_mem (L.memBase + BitVec.ofNat 64 a) b s) (μ.write a (UInt8.ofBitVec b)) := by
  obtain ⟨hB, hT, -, -, -, hp⟩ := hd
  simp only [numPages] at hT
  have hBT := List.rel_of_pairwise_cons hp (List.mem_cons_self ..)
  simp only at hBT
  refine ⟨fun a' ha' => ?_, fun k hk => ?_⟩
  · show read_mem _ (write_mem _ _ _) = _
    rw [read_mem_write_mem, PVM.Memory.read_write]
    by_cases e : a' = a
    · subst e; simp
    · have : ¬ L.memBase + BitVec.ofNat 64 a' = L.memBase + BitVec.ofNat 64 a := by
        intro h; apply e; have := congrArg BitVec.toNat ((BitVec.add_right_inj _).mp h)
        simp at this; omega
      rw [if_neg this, if_neg (by simp [PVM.two32]; omega)]; exact hm.1 a' ha'
  · show read_mem _ (write_mem _ _ _) = _
    rw [read_mem_write_mem, pages_write, if_neg]; exact hm.2 k hk
    intro h; have := congrArg BitVec.toNat h
    simp [BitVec.toNat_add, numPages] at this hk
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    rcases hBT with h1 | h1 <;> simp [numPages] at h1 <;> omega

/-- `n` bytes stored in the region (no wrap) keep `MemRel` with jam-lean's `writeN`. -/
theorem memRel_store (L : Layout) (hd : LayoutDisjoint L) (n : Nat) :
    ∀ (s : ArmState) (μ : PVM.Memory) (a : Nat) (v : BitVec (n * 8)),
    MemRel target L s μ → a + n ≤ 2 ^ 32 →
    MemRel target L (write_mem_bytes n (L.memBase + BitVec.ofNat 64 a) v s)
      (μ.writeN a (PVM.Num.encodeLE n v.toNat)) := by
  induction n with
  | zero => intro s μ a v hm _; exact hm
  | succ n ih =>
    intro s μ a v hm ha
    simp only [write_mem_bytes, Spec.Pvm.encodeLE_succ, Spec.Pvm.writeN_cons]
    rw [show L.memBase + BitVec.ofNat 64 a + 1#64 = L.memBase + BitVec.ofNat 64 (a + 1) by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp <;> omega]
    have h1 := memRel_write L hd s μ hm a (by omega) (BitVec.extractLsb' 0 8 v)
    have e1 : UInt8.ofBitVec (BitVec.extractLsb' 0 8 v) = UInt8.ofNat (v.toNat % 256) := by
      apply UInt8.toNat_inj.mp; simp
    have e2 : (BitVec.setWidth (n * 8) (v >>> 8)).toNat = v.toNat / 256 := by
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      apply Nat.mod_eq_of_lt
      have := v.isLt
      rw [Nat.div_lt_iff_lt_mul (by decide)]
      calc v.toNat < 2 ^ ((n + 1) * 8) := this
        _ = 2 ^ (n * 8) * 2 ^ 8 := by rw [← Nat.pow_add]; ring_nf
    rw [e1] at h1
    have := ih _ _ (a + 1) (BitVec.setWidth (n * 8) (v >>> 8)) h1 (by omega)
    rwa [e2] at this


/-! ### 3. One instruction: `LDR Wt, [Xn]`, `STR Wt, [Xn]` (unsigned offset 0) -/

def ldstImm (size opc : BitVec 2) (t n : BitVec 5) : ArmInst :=
  .LDST (.Reg_unsigned_imm { size := size, V := 0#1, opc := opc, imm12 := 0#12, Rn := n, Rt := t })

theorem exec_ldrW (s : ArmState) (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) :
    exec_inst (ldstImm 0b10#2 0b01#2 t n) s =
      write_pc (read_pc s + 4#64)
        (write_gpr 64 t ((read_mem_bytes 4 (read_gpr 64 n s) s).setWidth 64) s) := by
  simp only [ldstImm, exec_inst, LDST.exec_reg_imm_unsigned_offset, LDST.exec_reg_imm_common]
  simp [LDST.supported_reg_imm, LDST.reg_imm_operation, read_gpr_zr, write_gpr_zr, ht, hn,
    LDST.reg_imm_constrain_unpredictable]
  simp only [write_gpr, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)]
  rfl

theorem exec_strW (s : ArmState) (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) :
    exec_inst (ldstImm 0b10#2 0b00#2 t n) s =
      write_pc (read_pc s + 4#64)
        (write_mem_bytes 4 (read_gpr 64 n s) ((read_gpr 64 t s).setWidth 32) s) := by
  simp only [ldstImm, exec_inst, LDST.exec_reg_imm_unsigned_offset, LDST.exec_reg_imm_common]
  simp [LDST.supported_reg_imm, LDST.reg_imm_operation, read_gpr_zr, write_gpr_zr, ht, hn,
    LDST.reg_imm_constrain_unpredictable, ldst_read]
  congr 2


/-! ### 4. Register offset (fork): `LDR Wt, [Xn, Xm]`, `STRH Wt, [Xn, Xm]`, `LDRSH Xt, [Xn, Xm]` -/

def ldstReg (size opc : BitVec 2) (t n m : BitVec 5) : ArmInst :=
  .LDST (.Reg_reg_offset (Reg_reg_offset_cls.mk size 0b111#3 0#1 0#2 opc 1#1 m 0b011#3 0#1 0b10#2 n t))

theorem exec_ldrW_reg (s : ArmState) (t n m : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5)
    (hm : m ≠ 31#5) :
    exec_inst (ldstReg 0b10#2 0b01#2 t n m) s =
      write_pc (read_pc s + 4#64)
        (write_gpr 64 t ((read_mem_bytes 4 (read_gpr 64 n s + read_gpr 64 m s) s).setWidth 64) s) := by
  simp only [ldstReg, exec_inst, LDST.exec_reg_reg_offset]
  simp [LDST.supported_reg_imm, LDST.reg_imm_operation, read_gpr_zr, write_gpr_zr, ht, hn, hm]
  simp only [write_gpr, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)]
  rfl

theorem exec_strh_reg (s : ArmState) (t n m : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5)
    (hm : m ≠ 31#5) :
    exec_inst (ldstReg 0b01#2 0b00#2 t n m) s =
      write_pc (read_pc s + 4#64)
        (write_mem_bytes 2 (read_gpr 64 n s + read_gpr 64 m s) ((read_gpr 64 t s).setWidth 16) s) := by
  simp only [ldstReg, exec_inst, LDST.exec_reg_reg_offset]
  simp [LDST.supported_reg_imm, LDST.reg_imm_operation, read_gpr_zr, write_gpr_zr, ht, hn, hm,
    ldst_read]
  congr 2

theorem exec_ldrsh_reg (s : ArmState) (t n m : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5)
    (hm : m ≠ 31#5) :
    exec_inst (ldstReg 0b01#2 0b10#2 t n m) s =
      write_pc (read_pc s + 4#64)
        (write_gpr 64 t ((read_mem_bytes 2 (read_gpr 64 n s + read_gpr 64 m s) s).signExtend 64) s) := by
  simp only [ldstReg, exec_inst, LDST.exec_reg_reg_offset]
  have h1 : (2#2 : BitVec 2).lsb 1 = 1#1 := by decide
  have h0 : (2#2 : BitVec 2).lsb 0 = 0#1 := by decide
  simp [LDST.supported_reg_imm, LDST.reg_imm_signed_load, read_gpr_zr, write_gpr_zr, ht, hn, hm, h1, h0]
  generalize hw : (if (2#2 : BitVec 2).lsb 0 = 0#1 then 64 else 32) = w
  obtain rfl : w = 64 := by rw [← hw, if_pos h0]
  rfl

end Recomp.Arm64.Probe

open Recomp.Arm64.Probe in
#print axioms memRel_store
open Recomp.Arm64.Probe in
#print axioms memRel_load
open Recomp.Arm64.Probe in
#print axioms read_mem_write_mem_bytes_eq
open Recomp.Arm64.Probe in
#print axioms exec_ldrsh_reg
open Recomp.Arm64.Probe in
#print axioms exec_strh_reg
