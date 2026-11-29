import RecompArm64.Templates.ControlRows
import Mathlib.Tactic.IntervalCases

/-!
# The djump sequence (group 2c): `jump_ind` and `load_imm_jump_ind`

`djTail_ok`: from the address in X13, the tail reaches jam-lean's `djump` result: ∎ through the
exit stub, ☇ through the panic stub, or the table entry. Kernel-only.
-/

namespace Recomp.Arm64.Control

open RecompilerCore

/-! ## Helpers -/

theorem _root_.Recomp.Arm64.AsmAt.drop {s : ArmState} {a : BitVec 64} {xs : List ArmInst} (h : AsmAt s a xs) (k : Nat) :
    AsmAt s (a + BitVec.ofNat 64 (4 * k)) (xs.drop k) := by
  intro j hj
  simp only [List.length_drop] at hj
  obtain ⟨w, hw, hd⟩ := h (k + j) (by omega)
  refine ⟨w, ?_, by simpa using hd⟩
  rw [← hw]; congr 1
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq; simp; omega

/-- LNSym's 8-byte load is the core's little-endian `readWord`. -/
theorem readWord_eq (s : ArmState) (a : BitVec 64) :
    target.isa.readWord s a = read_mem_bytes 8 a s := by
  have e : ∀ k : Nat, a + BitVec.ofNat 64 k = a + BitVec.ofNat 64 k := fun _ => rfl
  simp only [Isa.readWord, List.range, List.range.loop, List.foldr, read_mem_bytes,
    BitVec.add_assoc]
  simp only [show (1#64 : BitVec 64) + 1#64 = 2#64 by decide, show (1#64 : BitVec 64) + 2#64 = 3#64 by decide,
    show (1#64 : BitVec 64) + 3#64 = 4#64 by decide, show (1#64 : BitVec 64) + 4#64 = 5#64 by decide,
    show (1#64 : BitVec 64) + 5#64 = 6#64 by decide, show (1#64 : BitVec 64) + 6#64 = 7#64 by decide]
  rw [show a + 0#64 = a by simp]
  generalize read_mem (a + 7#64) s = b7
  generalize read_mem (a + 6#64) s = b6
  generalize read_mem (a + 5#64) s = b5
  generalize read_mem (a + 4#64) s = b4
  generalize read_mem (a + 3#64) s = b3
  generalize read_mem (a + 2#64) s = b2
  generalize read_mem (a + 1#64) s = b1
  generalize read_mem a s = b0
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_zero]
  interval_cases i <;> simp

/-! ## Arithmetic of the checks -/

theorem dj_half (a : Nat) (ha : a < 2 ^ 32) :
    (BitVec.ofNat 64 a >>> 1).toNat = a / 2 := by
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  omega

theorem dj_even (a : Nat) (ha : a < 2 ^ 32) :
    (BitVec.ofNat 64 a == BitVec.ofNat 64 a >>> 1 + BitVec.ofNat 64 a >>> 1) = decide (a % 2 = 0) := by
  have h := dj_half a ha
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj, BitVec.toNat_add, h,
    BitVec.toNat_ofNat]
  omega

theorem dj_k (a len : Nat) (ha : a < 2 ^ 32) (hl : len < 2 ^ 61) :
    ((BitVec.ofNat 64 a >>> 1) - (1#12).setWidth 64).ult (BitVec.ofNat 64 len) =
      decide (1 ≤ a / 2 ∧ a / 2 - 1 < len) := by
  have h := dj_half a ha
  rw [Bool.eq_iff_iff]
  simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_sub, h, BitVec.toNat_ofNat,
    BitVec.toNat_setWidth]
  simp
  omega

theorem dj_k8 (a : Nat) (ha : a < 2 ^ 32) (h1 : 1 ≤ a / 2) :
    ((BitVec.ofNat 64 a >>> 1) - (1#12).setWidth 64) <<< (3#6).toNat =
      BitVec.ofNat 64 (8 * (a / 2 - 1)) := by
  have h := dj_half a ha
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_sub, h, BitVec.toNat_ofNat, BitVec.toNat_setWidth,
    Nat.shiftLeft_eq]
  simp
  omega

/-! ## Pieces of the tail -/

theorem regWrite_wpc {s : ArmState} {d : BitVec 5} {v : BitVec 64} :
    RegWrite s (write_pc (read_pc s + 4#64) (write_gpr 64 d v s)) d v := by
  have := regWrite_gpr_pc s d v
  rwa [read_pc_write_gpr] at this

theorem keptNe {r : BitVec 5} (hk : Kept r) (n : Nat) (h1 : 13 ≤ n) (h2 : n ≤ 17) : r ≠ X n := by
  rintro rfl; rcases hk with hk | hk <;> simp [X] at hk <;> omega

theorem jumpTo_len (near : Bool) (x y : BitVec 64) :
    (jumpTo near x y).length = (jumpTo near 0 0).length := by
  cases near <;> simp [jumpTo, jumpFar, movConst]

theorem jumpTo_len_cases (near : Bool) :
    (jumpTo near 0 0).length = 1 ∨ (jumpTo near 0 0).length = 7 := by
  cases near <;> simp [jumpTo, jumpFar, movConst]

theorem sext19 (n : Nat) (h : n < 2 ^ 18) :
    BitVec.signExtend 64 (BitVec.ofNat 19 n ++ 0b00#2) = BitVec.ofNat 64 (4 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_signExtend, BitVec.msb_eq_decide, BitVec.toNat_setWidth, BitVec.toNat_append]
  simp [Nat.shiftLeft_eq]
  split <;> omega

/-- Indices 0–2: `MOVZ X14, #0xFFFF, LSL 16 ; CMP X13, X14 ; B.EQ halt`. -/
theorem piece_halt_check {s : ArmState} {d A : BitVec 64} {xs : List ArmInst}
    (hasm : AsmAt s d (movz (X 14) 1 0xFFFF#16 :: cmpReg (X 13) (X 14) ::
      bCond 0b0000#4 (BitVec.ofNat 19 15) :: xs))
    (hpc : read_pc s = d) (herr : read_err s = StateError.None)
    (h13 : read_gpr 64 (X 13) s = A) :
    Straight s d 3 (target.isa.run 3 s) ∧
      (∀ r, r ≠ X 14 → read_gpr 64 r (target.isa.run 3 s) = read_gpr 64 r s) ∧
      read_pc (target.isa.run 3 s) = if A = 0xFFFF0000#64 then d + 68#64 else d + 12#64 := by
  have herr' : ∀ {s'}, Frame s s' → read_err s' = StateError.None := fun hF => hF.2.2.trans herr
  obtain ⟨S1, p1, g1⟩ := regWrite_run hasm hpc herr
    (by rw [exec_movz _ _ (by decide)]; exact regWrite_wpc)
  have hA2 := AsmAt.of_frame S1.frame hasm.tail
  obtain ⟨S2, p2, g2, fn, fz, fc, fv⟩ := flagWrite_run hA2 p1 (herr' S1.frame)
    (exec_cmpReg _ _ _ (by decide) (by decide))
  have hA3 := AsmAt.of_frame S2.frame hA2.tail
  have F2 := S1.frame.trans S2.frame
  obtain ⟨S3, e3⟩ := pcWrite_run hA3 p2 (herr' F2) (exec_bCond _ _ _)
  have hcf : CmpFlags (target.isa.run 1 (target.isa.run 1 s)) A 0xFFFF0000#64 := by
    refine cmpFlags_of ?_ fn fz fc fv
    rw [g1, if_neg (by decide), h13, g1, if_pos rfl]; rfl
  have hc := (cond_of_cmp hcf).1
  have e : target.isa.run 3 s = target.isa.run 1 (target.isa.run 1 (target.isa.run 1 s)) := by
    rw [← run_add, ← run_add]
  rw [e]
  refine ⟨Straight.append (Straight.append S1 (Straight.cast S2 (by addr_eq)))
    (Straight.cast S3 (by addr_eq)), fun r hr => ?_, ?_⟩
  · rw [e3, read_gpr_write_pc, g2, g1, if_neg hr]
  · rw [e3, read_pc_write_pc, hc, p2]
    by_cases h : A = 0xFFFF0000#64
    · simp only [h, beq_self_eq_true, ite_true]
      rw [show BitVec.signExtend 64 (BitVec.ofNat 19 15 ++ 0b00#2) = 60#64 by decide]
      addr_eq
    · simp only [h, ite_false, show (A == 0xFFFF0000#64) = false by simpa using h, Bool.false_eq_true]
      addr_eq

theorem shift_lsr (v : BitVec 64) (k : BitVec 6) : shift_reg v (decode_shift 1#2) k = v >>> k.toNat := by
  simp [shift_reg, decode_shift]

theorem shift_lsl (v : BitVec 64) (k : BitVec 6) : shift_reg v (decode_shift 0#2) k = v <<< k.toNat := by
  simp [shift_reg, decode_shift]

theorem read_mem_bytes_frame {s s' : ArmState} (h : Frame s s') (n : Nat) (a : BitVec 64) :
    read_mem_bytes n a s' = read_mem_bytes n a s := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp only [read_mem_bytes, ih, h.2.1]

/-- Indices 3–6: `ORR X14, XZR, X13, LSR #1 ; ADD X15, X14, X14 ; CMP X13, X15 ; B.NE panic`. -/
theorem piece_odd {s : ArmState} {b A : BitVec 64} {m : Nat} {xs : List ArmInst}
    (hm : m < 2 ^ 18)
    (hasm : AsmAt s b (orrShift 1#2 (X 14) (X 13) 1#6 :: addReg (X 15) (X 14) (X 14) ::
      cmpReg (X 13) (X 15) :: bCond 0b0001#4 (BitVec.ofNat 19 m) :: xs))
    (hpc : read_pc s = b) (herr : read_err s = StateError.None)
    (h13 : read_gpr 64 (X 13) s = A) :
    Straight s b 4 (target.isa.run 4 s) ∧
      (∀ r, r ≠ X 14 → r ≠ X 15 → read_gpr 64 r (target.isa.run 4 s) = read_gpr 64 r s) ∧
      read_gpr 64 (X 14) (target.isa.run 4 s) = A >>> 1 ∧
      read_pc (target.isa.run 4 s) =
        if A = A >>> 1 + A >>> 1 then b + 16#64 else b + 12#64 + BitVec.ofNat 64 (4 * m) := by
  have herr' : ∀ {s'}, Frame s s' → read_err s' = StateError.None := fun hF => hF.2.2.trans herr
  obtain ⟨S1, p1, g1⟩ := regWrite_run hasm hpc herr
    (by rw [exec_orrShift _ _ _ _ _ (by decide) (by decide)]; exact regWrite_regStep _ _ _)
  have hA2 := AsmAt.of_frame S1.frame hasm.tail
  obtain ⟨S2, p2, g2⟩ := regWrite_run hA2 p1 (herr' S1.frame)
    (by rw [exec_addReg _ _ _ _ (by decide) (by decide) (by decide)]; exact regWrite_regStep _ _ _)
  have F2 := S1.frame.trans S2.frame
  have hA3 := AsmAt.of_frame S2.frame hA2.tail
  obtain ⟨S3, p3, g3, fn, fz, fc, fv⟩ := flagWrite_run hA3 p2 (herr' F2)
    (exec_cmpReg _ _ _ (by decide) (by decide))
  have F3 := F2.trans S3.frame
  have hA4 := AsmAt.of_frame S3.frame hA3.tail
  obtain ⟨S4, e4⟩ := pcWrite_run hA4 p3 (herr' F3) (exec_bCond _ _ _)
  have v14 : read_gpr 64 (X 14) (target.isa.run 1 s) = A >>> 1 := by
    rw [g1, if_pos rfl, shift_lsr, h13]; rfl
  have v13 : read_gpr 64 (X 13) (target.isa.run 1 (target.isa.run 1 s)) = A := by
    rw [g2, if_neg (by decide), g1, if_neg (by decide), h13]
  have v15 : read_gpr 64 (X 15) (target.isa.run 1 (target.isa.run 1 s)) = A >>> 1 + A >>> 1 := by
    rw [g2, if_pos rfl, v14]
  have hcf : CmpFlags (target.isa.run 1 (target.isa.run 1 (target.isa.run 1 s))) A (A >>> 1 + A >>> 1) :=
    cmpFlags_of (by rw [v13, v15]) fn fz fc fv
  have hc := (cond_of_cmp hcf).2.1
  have e : target.isa.run 4 s =
      target.isa.run 1 (target.isa.run 1 (target.isa.run 1 (target.isa.run 1 s))) := by
    rw [← run_add, ← run_add, ← run_add]
  rw [e]
  refine ⟨Straight.append (Straight.append (Straight.append S1 (Straight.cast S2 (by addr_eq)))
    (Straight.cast S3 (by addr_eq))) (Straight.cast S4 (by addr_eq)), fun r h14 h15 => ?_, ?_, ?_⟩
  · rw [e4, read_gpr_write_pc, g3, g2, if_neg h15, g1, if_neg h14]
  · rw [e4, read_gpr_write_pc, g3, g2, if_neg (by decide), v14]
  · rw [e4, read_pc_write_pc, hc, p3]
    by_cases h : A = A >>> 1 + A >>> 1
    · have hb : (A == A >>> 1 + A >>> 1) = true := by rw [beq_iff_eq]; exact h
      rw [hb, if_pos h]
      simp only [Bool.not_true, Bool.false_eq_true, ite_false]
      addr_eq
    · simp only [h, ite_false, show (A == A >>> 1 + A >>> 1) = false by simpa using h,
        Bool.not_false, ite_true]
      rw [sext19 m hm]; addr_eq

/-- Indices 7–13: `SUB X14, X14, #1 ; movConst X15, |𝐣| ; CMP X14, X15 ; B.HS panic`. -/
theorem piece_range {s : ArmState} {b K : BitVec 64} {len m : Nat} {xs : List ArmInst}
    (hm : m < 2 ^ 18)
    (hasm : AsmAt s b (subImm (X 14) (X 14) 1#12 :: (movConst (X 15) (BitVec.ofNat 64 len) ++
      (cmpReg (X 14) (X 15) :: bCond 0b0010#4 (BitVec.ofNat 19 m) :: xs))))
    (hpc : read_pc s = b) (herr : read_err s = StateError.None)
    (h14 : read_gpr 64 (X 14) s = K) :
    Straight s b 7 (target.isa.run 7 s) ∧
      (∀ r, r ≠ X 14 → r ≠ X 15 → read_gpr 64 r (target.isa.run 7 s) = read_gpr 64 r s) ∧
      read_gpr 64 (X 14) (target.isa.run 7 s) = K - (1#12).setWidth 64 ∧
      read_pc (target.isa.run 7 s) =
        if (K - (1#12).setWidth 64).ult (BitVec.ofNat 64 len) then b + 28#64
        else b + 24#64 + BitVec.ofNat 64 (4 * m) := by
  have herr' : ∀ {s'}, Frame s s' → read_err s' = StateError.None := fun hF => hF.2.2.trans herr
  obtain ⟨S1, p1, g1⟩ := regWrite_run hasm hpc herr
    (by rw [exec_subImm _ _ _ _ (by decide)]; exact regWrite_regStep _ _ _)
  have hA2 := AsmAt.of_frame S1.frame hasm.tail
  obtain ⟨S2, p2, g2, k2⟩ := movConst_run (by decide) hA2 p1 (herr' S1.frame)
  have F2 := S1.frame.trans S2.frame
  have hA3 := AsmAt.of_frame S2.frame hA2.append_right
  rw [show b + 4#64 + BitVec.ofNat 64 (4 * (movConst (X 15) (BitVec.ofNat 64 len)).length) =
    b + 4#64 + BitVec.ofNat 64 16 by simp [movConst]] at hA3
  obtain ⟨S3, p3, g3, fn, fz, fc, fv⟩ := flagWrite_run hA3 p2 (herr' F2)
    (exec_cmpReg _ _ _ (by decide) (by decide))
  have F3 := F2.trans S3.frame
  have hA4 := AsmAt.of_frame S3.frame hA3.tail
  obtain ⟨S4, e4⟩ := pcWrite_run hA4 p3 (herr' F3) (exec_bCond _ _ _)
  have v14 : read_gpr 64 (X 14) (target.isa.run 4 (target.isa.run 1 s)) = K - (1#12).setWidth 64 := by
    rw [k2 _ (by decide), g1, if_pos rfl, h14]
  have hcf : CmpFlags (target.isa.run 1 (target.isa.run 4 (target.isa.run 1 s)))
      (K - (1#12).setWidth 64) (BitVec.ofNat 64 len) :=
    cmpFlags_of (by rw [v14, g2]) fn fz fc fv
  have hc := (cond_of_cmp hcf).2.2.2.1
  have e : target.isa.run 7 s =
      target.isa.run 1 (target.isa.run 1 (target.isa.run 4 (target.isa.run 1 s))) := by
    rw [← run_add, ← run_add, ← run_add]
  rw [e]
  refine ⟨Straight.append (Straight.append (Straight.append S1 (Straight.cast S2 (by addr_eq)))
    (Straight.cast S3 (by addr_eq))) (Straight.cast S4 (by addr_eq)), fun r h14 h15 => ?_, ?_, ?_⟩
  · rw [e4, read_gpr_write_pc, g3, k2 r h15, g1, if_neg h14]
  · rw [e4, read_gpr_write_pc, g3, v14]
  · rw [e4, read_pc_write_pc, hc, p3]
    by_cases h : (K - (1#12).setWidth 64).ult (BitVec.ofNat 64 len) = true
    · simp only [h, Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
      addr_eq
    · simp only [Bool.not_eq_true] at h
      simp only [h, Bool.not_false, ite_true, Bool.false_eq_true, ite_false]
      rw [sext19 m hm]; addr_eq

/-- Indices 14–16: `ORR X14, XZR, X14, LSL #3 ; LDR X16, [X22, X14] ; BR X16`. -/
theorem piece_load {s : ArmState} {b K : BitVec 64} {xs : List ArmInst}
    (hasm : AsmAt s b (orrShift 0#2 (X 14) (X 14) 3#6 :: ldrXReg (X 16) djumpBaseReg (X 14) ::
      brReg (X 16) :: xs))
    (hpc : read_pc s = b) (herr : read_err s = StateError.None)
    (h14 : read_gpr 64 (X 14) s = K) :
    Straight s b 3 (target.isa.run 3 s) ∧
      (∀ r, r ≠ X 14 → r ≠ X 16 → read_gpr 64 r (target.isa.run 3 s) = read_gpr 64 r s) ∧
      read_pc (target.isa.run 3 s) =
        read_mem_bytes 8 (read_gpr 64 djumpBaseReg s + K <<< (3#6).toNat) s := by
  have herr' : ∀ {s'}, Frame s s' → read_err s' = StateError.None := fun hF => hF.2.2.trans herr
  obtain ⟨S1, p1, g1⟩ := regWrite_run hasm hpc herr
    (by rw [exec_orrShift _ _ _ _ _ (by decide) (by decide)]; exact regWrite_regStep _ _ _)
  have hA2 := AsmAt.of_frame S1.frame hasm.tail
  obtain ⟨S2, p2, g2⟩ := regWrite_run hA2 p1 (herr' S1.frame)
    (by rw [exec_ldrXReg _ _ _ _ (by decide) (by decide) (by decide)]; exact regWrite_wpc)
  have F2 := S1.frame.trans S2.frame
  have hA3 := AsmAt.of_frame S2.frame hA2.tail
  obtain ⟨S3, e3⟩ := pcWrite_run hA3 p2 (herr' F2) (exec_brReg _ _)
  have e : target.isa.run 3 s = target.isa.run 1 (target.isa.run 1 (target.isa.run 1 s)) := by
    rw [← run_add, ← run_add]
  rw [e]
  refine ⟨Straight.append (Straight.append S1 (Straight.cast S2 (by addr_eq)))
    (Straight.cast S3 (by addr_eq)), fun r h14 h16 => ?_, ?_⟩
  · rw [e3, read_gpr_write_pc, g2, if_neg h16, g1, if_neg h14]
  · rw [e3, read_pc_write_pc, g2, if_pos rfl, g1, if_neg (by decide), g1, if_pos rfl,
      shift_lsl, h14, read_mem_bytes_frame S1.frame]

end Recomp.Arm64.Control
