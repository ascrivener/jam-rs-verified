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

theorem dj_k (a len : Nat) (ha : a < 2 ^ 32) (hl : len ≤ 2 ^ 61) :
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

theorem jumpTo_length_ite (near : Bool) (x y : BitVec 64) :
    (jumpTo near x y).length = if near then 1 else 7 := by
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

/-! ## The tail -/

/-- jam-lean's `djump i a`, as the machine must represent it after the tail. -/
def DjPost (L : Layout) (s' : ArmState) (P : PVM.Program) (i a : Nat) (gas : UInt64)
    (φ : PVM.Regs) (μ : PVM.Memory) : Prop :=
  ((P.djump i a).1 = .cont → AtPvm target L s' (P.djump i a).2 gas false φ μ) ∧
  ((P.djump i a).1 = .halt → AtExit target L s' ⟨.halt, 0, gas, false, φ, μ⟩) ∧
  ((P.djump i a).1 = .panic → AtExit target L s' ⟨.panic, 0, gas, false, φ, μ⟩)

theorem djPost_panic {L : Layout} {s' : ArmState} {P : PVM.Program} {i a : Nat} {gas : UInt64}
    {φ : PVM.Regs} {μ : PVM.Memory} (hd : P.djump i a = (.panic, i))
    (h : AtExit target L s' ⟨.panic, 0, gas, false, φ, μ⟩) : DjPost L s' P i a gas φ μ := by
  refine ⟨fun hc => ?_, fun hc => ?_, fun _ => h⟩ <;> rw [hd] at hc <;> cases hc

/-- The jump to the panic stub at the end of the tail, from its label. -/
theorem tail_panic {L : Layout} {near : Bool} {p e d : BitVec 64} {s s' : ArmState} {len : Nat}
    {gas : UInt64} {φ : PVM.Regs} {μ : PVM.Memory}
    (hasm : AsmAt s d (djTail near p e d len)) (hF : Frame s s')
    (hpc : read_pc s' = d + BitVec.ofNat 64 (4 * (20 + (jumpTo near 0 0).length)))
    (herr : read_err s = StateError.None) (hi : Inv L s' gas φ μ)
    (hnear : near = true →
      NearOK L.codeBase (d + BitVec.ofNat 64 (4 * (20 + (jumpTo near 0 0).length))) p)
    (hx : ∀ k, k < (djTail near p e d len).length → d + BitVec.ofNat 64 (4 * k) ≠ L.exitAddr)
    (hP : PanicOK L p) :
    ∃ n, 0 < n ∧ Segment target L s' n ∧
      AtExit target L (target.isa.run n s') ⟨.panic, 0, gas, false, φ, μ⟩ := by
  have h20 := hasm.drop 20
  simp only [djTail, movConst, List.cons_append, List.nil_append,
    List.drop_succ_cons, List.drop_zero, jumpTo_length_ite] at h20 hx
  simp only [jumpTo_length_ite] at hpc hnear
  have h2 := (AsmAt.of_frame hF h20).append_right
  rw [jumpTo_length_ite, show d + BitVec.ofNat 64 (4 * 20) +
    BitVec.ofNat 64 (4 * (if near = true then 1 else 7)) =
    d + BitVec.ofNat 64 (4 * (20 + if near = true then 1 else 7)) by addr_eq] at h2
  obtain ⟨hn, hseg, hp, hF2, hg⟩ := reach_jump (xs := []) (by simpa using h2) hpc (hF.2.2.trans herr)
    hnear (fun k hk => by
      rw [jumpTo_length_ite] at hk
      have := hx (20 + (if near = true then 1 else 7) + k) (by
        simp only [List.length_append, List.length_cons, List.length_nil, jumpTo_length_ite]
        omega)
      rwa [show d + BitVec.ofNat 64 (4 * (20 + (if near = true then 1 else 7) + k)) =
        d + BitVec.ofNat 64 (4 * (20 + if near = true then 1 else 7)) + BitVec.ofNat 64 (4 * k) by
        addr_eq] at this)
  exact panic_of hP hn hseg hp (inv_frame hi hF2 (fun r hk => hg r (keep16 hk) (keep17 hk)))

theorem djumpLen_lt {L : Layout} (hdis : LayoutDisjoint L) : L.djumpTable.length ≤ 2 ^ 61 := by
  have := hdis.2.2.2.1; have := L.djumpBase.isLt; omega

/-- **The djump tail.** From its start `d`, with the address `a < 2^32` in X13 and the
    invariant for (ϱ, φ, μ), it reaches jam-lean's `djump i a`: ∎ through the exit stub, ☇
    through the panic stub, or the charging entry of the target. -/
theorem djTail_ok {L : Layout} {near : Bool} {p e d : BitVec 64} {s : ArmState} {gas : UInt64}
    {φ : PVM.Regs} {μ : PVM.Memory} {P : PVM.Program} {i a : Nat}
    (hasm : AsmAt s d (djTail near p e d L.djumpTable.length))
    (hpc : read_pc s = d) (hi : Inv L s gas φ μ) (ha : a < 2 ^ 32)
    (h13 : read_gpr 64 (X 13) s = BitVec.ofNat 64 a)
    (htab : DjumpTableFor L p P) (hdis : LayoutDisjoint L)
    (hnear : near = true → NearOK L.codeBase (d + 80#64) e ∧
      NearOK L.codeBase (d + BitVec.ofNat 64 (4 * (20 + (jumpTo near 0 0).length))) p)
    (hx : ∀ k, k < (djTail near p e d L.djumpTable.length).length →
      d + BitVec.ofNat 64 (4 * k) ≠ L.exitAddr)
    (hP : PanicOK L p) (hE : ExitOK L e) :
    ∃ n, 0 < n ∧ Segment target L s n ∧ DjPost L (target.isa.run n s) P i a gas φ μ := by
  have herr : read_err s = StateError.None := hi.1.2.2.2.2.2.2.2
  have herr' : ∀ {s'}, Frame s s' → read_err s' = StateError.None := fun hF => hF.2.2.trans herr
  set len := L.djumpTable.length
  have hlen61 : len ≤ 2 ^ 61 := djumpLen_lt hdis
  have hJ := jumpTo_len_cases near
  have hxlen : ∀ k, k < 20 → k < (djTail near p e d len).length := by
    intro k hk; simp only [djTail, movConst, List.length_append, List.length_cons,
      List.length_nil]; omega
  have hx' : ∀ k, k < 20 → d + BitVec.ofNat 64 (4 * k) ≠ L.exitAddr := fun k hk => hx k (hxlen k hk)
  -- indices 0–2
  have hA0 := hasm
  simp only [djTail, List.cons_append] at hA0
  obtain ⟨SA, kA, pA⟩ := piece_halt_check hA0 hpc herr h13
  set sA := target.isa.run 3 s
  have hiA : Inv L sA gas φ μ := inv_frame hi SA.frame (fun r hk => kA r (keptNe hk 14 (by omega) (by omega)))
  have segA := seg_of_straight SA (fun k hk => hx' k (by omega))
  by_cases hh : a = 2 ^ 32 - 2 ^ 16
  · -- ∎: through the exit stub
    have hd : P.djump i a = (.halt, i) := by rw [Spec.Pvm.djump_eq, if_pos hh]
    have hpA : read_pc sA = d + 68#64 := by
      rw [pA, if_pos (by subst hh; decide)]
    have h17 := hasm.drop 17
    simp only [djTail, movConst, List.cons_append, List.nil_append, List.append_assoc,
      List.drop_succ_cons, List.drop_zero] at h17
    rw [show d + BitVec.ofNat 64 (4 * 17) = d + 68#64 by addr_eq] at h17
    have hB := AsmAt.of_frame SA.frame h17
    obtain ⟨S1, p1, g1⟩ := regWrite_run hB hpA (herr' SA.frame) (exec_movz0 _ (X 13) (by decide) 1#16)
    have hB2 := AsmAt.of_frame S1.frame hB.tail
    have F1 := SA.frame.trans S1.frame
    obtain ⟨S2, p2, g2⟩ := regWrite_run hB2 p1 (herr' F1) (exec_movz0 _ (X 14) (by decide) 0#16)
    have hB3 := AsmAt.of_frame S2.frame hB2.tail
    have F2 := F1.trans S2.frame
    obtain ⟨S3, p3, g3⟩ := regWrite_run hB3 p2 (herr' F2) (exec_movz0 _ (X 15) (by decide) 0#16)
    have hB4 := AsmAt.of_frame S3.frame hB3.tail
    have F3 := F2.trans S3.frame
    rw [show d + 68#64 + 4#64 + 4#64 + 4#64 = d + 80#64 by addr_eq] at hB4
    have e3 : target.isa.run 3 sA = target.isa.run 1 (target.isa.run 1 (target.isa.run 1 sA)) := rfl
    have SH : Straight sA (d + 68#64) 3 (target.isa.run 3 sA) := by
      rw [e3]; exact Straight.append (Straight.append S1 (Straight.cast S2 (by addr_eq)))
        (Straight.cast S3 (by addr_eq))
    rw [← e3] at hB4 p3 g3 F3
    have hR := reach_jump hB4 (by rw [p3]; addr_eq) (herr' F3) (fun hn => (hnear hn).1)
      (fun k hk => by
        rw [jumpTo_length_ite] at hk
        have := hx (20 + k) (by
          simp only [djTail, movConst, List.length_append, List.length_cons, List.length_nil,
            jumpTo_length_ite]; omega)
        rwa [show d + BitVec.ofNat 64 (4 * (20 + k)) = d + 80#64 + BitVec.ofNat 64 (4 * k) by
          addr_eq] at this)
    have hxH : ∀ k, k < 3 → d + 68#64 + BitVec.ofNat 64 (4 * k) ≠ L.exitAddr := fun k hk => by
      have := hx' (17 + k) (by omega)
      rwa [show d + BitVec.ofNat 64 (4 * (17 + k)) = d + 68#64 + BitVec.ofNat 64 (4 * k) by
        addr_eq] at this
    obtain ⟨hn, hseg, hp, hF, hg⟩ := reach_prefix SH hxH hR
    have hk3 : ∀ r, Kept r → read_gpr 64 r (target.isa.run 3 sA) = read_gpr 64 r sA := by
      intro r hk
      rw [g3, if_neg (keptNe hk 15 (by omega) (by omega)), g2,
        if_neg (keptNe hk 14 (by omega) (by omega)), g1, if_neg (keptNe hk 13 (by omega) (by omega))]
    have hiE : Inv L (target.isa.run (3 + _) sA) gas φ μ :=
      inv_frame hiA (by rw [run_add]; exact SH.frame.trans hR.2.2.2.1)
        (fun r hk => (hg r (keep16 hk) (keep17 hk)).trans (hk3 r hk))
    have v13 : read_gpr 64 (X 13) (target.isa.run 3 sA) = 1#64 := by
      rw [g3, if_neg (by decide), g2, if_neg (by decide), g1, if_pos rfl]; decide
    have v14 : read_gpr 64 (X 14) (target.isa.run 3 sA) = 0#64 := by
      rw [g3, if_neg (by decide), g2, if_pos rfl]; decide
    have v15 : read_gpr 64 (X 15) (target.isa.run 3 sA) = 0#64 := by
      rw [g3, if_pos rfl]; decide
    obtain ⟨n', hn', hseg', hat⟩ := exit_of (r := ⟨.halt, 0, gas, false, φ, μ⟩) hE hn hseg hp hiE
      (by rw [hg _ (by decide) (by decide), v13]; rfl)
      (by rw [hg _ (by decide) (by decide), v14]; rfl)
      (by rw [hg _ (by decide) (by decide), v15]) rfl
    refine ⟨3 + n', by omega, seg_append segA hseg', ?_⟩
    rw [run_add]
    refine ⟨fun hc => ?_, fun _ => hat, fun hc => ?_⟩ <;> rw [hd] at hc <;> cases hc
  · set A := BitVec.ofNat 64 a
    have hJ' : (jumpTo near 0 0).length ≤ 7 := by rcases hJ with h | h <;> omega
    set pa := 20 + (jumpTo near 0 0).length
    have hpA : read_pc sA = d + 12#64 := by
      rw [pA, if_neg]
      intro hA
      apply hh
      have := congrArg BitVec.toNat hA
      simp [A] at this; omega
    have h13A : read_gpr 64 (X 13) sA = A := (kA _ (by decide)).trans h13
    have h3 := hasm.drop 3
    simp only [djTail, movConst, List.cons_append, List.nil_append, List.append_assoc,
      List.drop_succ_cons, List.drop_zero] at h3
    rw [show d + BitVec.ofNat 64 (4 * 3) = d + 12#64 by addr_eq] at h3
    obtain ⟨SB, kB, vB, pB⟩ := piece_odd (by omega) (AsmAt.of_frame SA.frame h3) hpA
      (herr' SA.frame) h13A
    set sB := target.isa.run 4 sA
    have FB := SA.frame.trans SB.frame
    have hiB : Inv L sB gas φ μ := inv_frame hiA SB.frame
      (fun r hk => kB r (keptNe hk 14 (by omega) (by omega)) (keptNe hk 15 (by omega) (by omega)))
    have segB := seg_of_straight SB (fun k hk => by
      have := hx' (3 + k) (by omega)
      rwa [show d + BitVec.ofNat 64 (4 * (3 + k)) = d + 12#64 + BitVec.ofNat 64 (4 * k) by
        addr_eq] at this)
    have hpanicNear : near = true → NearOK L.codeBase (d + BitVec.ofNat 64 (4 * pa)) p :=
      fun hn => (hnear hn).2
    by_cases hodd : a % 2 = 0
    · have hev : A = A >>> 1 + A >>> 1 := by
        have := dj_even a ha
        rw [decide_eq_true hodd] at this
        simpa using this
      have hpB : read_pc sB = d + 28#64 := by rw [pB, if_pos hev]; addr_eq
      have h14B : read_gpr 64 (X 14) sB = A >>> 1 := vB
      have h7 := hasm.drop 7
      simp only [djTail, List.cons_append, List.nil_append, List.append_assoc,
        List.drop_succ_cons, List.drop_zero] at h7
      rw [show d + BitVec.ofNat 64 (4 * 7) = d + 28#64 by addr_eq] at h7
      obtain ⟨SR, kR, vR, pR⟩ := piece_range (by omega) (AsmAt.of_frame FB h7) hpB (herr' FB) h14B
      set sR := target.isa.run 7 sB
      have FR := FB.trans SR.frame
      have hiR : Inv L sR gas φ μ := inv_frame hiB SR.frame
        (fun r hk => kR r (keptNe hk 14 (by omega) (by omega)) (keptNe hk 15 (by omega) (by omega)))
      have segR := seg_of_straight SR (fun k hk => by
        have := hx' (7 + k) (by omega)
        rwa [show d + BitVec.ofNat 64 (4 * (7 + k)) = d + 28#64 + BitVec.ofNat 64 (4 * k) by
          addr_eq] at this)
      have hk := dj_k a len ha hlen61
      by_cases hin : 1 ≤ a / 2 ∧ a / 2 - 1 < len
      · -- in range: the table entry
        have hpR : read_pc sR = d + 56#64 := by
          rw [pR, hk, decide_eq_true hin, if_pos rfl]; addr_eq
        have h14 := hasm.drop 14
        simp only [djTail, movConst, List.cons_append, List.nil_append, List.append_assoc,
          List.drop_succ_cons, List.drop_zero] at h14
        rw [show d + BitVec.ofNat 64 (4 * 14) = d + 56#64 by addr_eq] at h14
        obtain ⟨SL, kL, pL⟩ := piece_load (AsmAt.of_frame FR h14) hpR (herr' FR) vR
        set sL := target.isa.run 3 sR
        have FL := FR.trans SL.frame
        have hiL : Inv L sL gas φ μ := inv_frame hiR SL.frame
          (fun r hk => kL r (keptNe hk 14 (by omega) (by omega)) (keptNe hk 16 (by omega) (by omega)))
        have segL := seg_of_straight SL (fun k hk => by
          have := hx' (14 + k) (by omega)
          rwa [show d + BitVec.ofNat 64 (4 * (14 + k)) = d + 56#64 + BitVec.ofNat 64 (4 * k) by
            addr_eq] at this)
        have hkl : a / 2 - 1 < L.djumpTable.length := hin.2
        have hentry : read_pc sL = L.djumpTable[a / 2 - 1] := by
          have hdb : read_gpr 64 djumpBaseReg sR = L.djumpBase := hiR.1.2.2.2.2.1
          rw [pL, dj_k8 a ha hin.1, hdb, ← readWord_eq, readWord_frame FR]
          exact hi.1.2.1 _ hkl
        have hdj : P.djump i a = if P.isBlockStart (P.jumpTable.getD (a / 2 - 1) 0) then
            (.cont, P.jumpTable.getD (a / 2 - 1) 0) else (.panic, i) := by
          rw [Spec.Pvm.djump_eq, if_neg hh, if_neg (by
            have := htab.1; omega)]
        rw [htab.2 _ hkl] at hentry
        have seg3 := seg_append (seg_append segA segB) segR
        have seg4 := seg_append seg3 segL
        have erun : target.isa.run (3 + 4 + 7 + 3) s = sL := by
          show _ = target.isa.run 3 (target.isa.run 7 (target.isa.run 4 (target.isa.run 3 s)))
          rw [run_add, run_add, run_add]
        by_cases hbs : P.isBlockStart (P.jumpTable.getD (a / 2 - 1) 0)
        · rw [if_pos hbs] at hentry hdj
          refine ⟨3 + 4 + 7 + 3, by omega, seg4, ?_⟩
          rw [erun]
          refine ⟨fun _ => ?_, fun hc => ?_, fun hc => ?_⟩
          · rw [hdj]; exact atPvm_of hiL hentry
          all_goals (rw [hdj] at hc; cases hc)
        · rw [if_neg hbs] at hentry hdj
          obtain ⟨n', hn', hseg', hat⟩ := panic_of hP (by omega) seg4 (by rw [erun]; exact hentry)
            (by rw [erun]; exact hiL)
          exact ⟨n', hn', hseg', djPost_panic hdj hat⟩
      · -- out of range: a = 0 or a > 2|𝐣|
        have hpR : read_pc sR = d + BitVec.ofNat 64 (4 * pa) := by
          rw [pR, hk, decide_eq_false hin, if_neg (by decide)]; addr_eq
        have hdj : P.djump i a = (.panic, i) := by
          rw [Spec.Pvm.djump_eq, if_neg hh, if_pos (by have := htab.1; omega)]
        obtain ⟨n', hn', hseg', hat⟩ := tail_panic hasm FR hpR herr hiR hpanicNear hx hP
        refine ⟨3 + 4 + 7 + n', by omega, ?_, djPost_panic hdj ?_⟩
        · exact seg_append (seg_append (seg_append segA segB) segR) hseg'
        · have e : target.isa.run (3 + 4 + 7 + n') s = target.isa.run n' sR := by
            show _ = target.isa.run n' (target.isa.run 7 (target.isa.run 4 (target.isa.run 3 s)))
            rw [run_add, run_add, run_add]
          rw [e]; exact hat
    · -- odd
      have hne : ¬ A = A >>> 1 + A >>> 1 := by
        intro e
        have := dj_even a ha
        rw [show (A == A >>> 1 + A >>> 1) = true by simpa using e, decide_eq_false hodd] at this
        cases this
      have hpB : read_pc sB = d + BitVec.ofNat 64 (4 * pa) := by
        rw [pB, if_neg hne]; addr_eq
      have hdj : P.djump i a = (.panic, i) := by
        rw [Spec.Pvm.djump_eq, if_neg hh, if_pos (by omega)]
      obtain ⟨n', hn', hseg', hat⟩ := tail_panic hasm FB hpB herr hiB hpanicNear hx hP
      refine ⟨3 + 4 + n', by omega, ?_, djPost_panic hdj ?_⟩
      · exact seg_append (seg_append segA segB) hseg'
      · have e : target.isa.run (3 + 4 + n') s = target.isa.run n' sB := by
          show _ = target.isa.run n' (target.isa.run 4 (target.isa.run 3 s))
          rw [run_add, run_add]
        rw [e]; exact hat

/-! ## The head: the address -/

theorem low32 (y : BitVec 64) :
    (BitVec.partInstall ((1 : BitVec 2) ++ 0b0000#4).toNat 16 (y.extractLsb' 16 16)
      (BitVec.partInstall ((0 : BitVec 2) ++ 0b0000#4).toNat 16 (y.extractLsb' 0 16) 0#64)).setWidth 32 =
      y.setWidth 32 := by
  have e1 : ((1 : BitVec 2) ++ 0b0000#4).toNat = 16 := by decide
  have e0 : ((0 : BitVec 2) ++ 0b0000#4).toNat = 0 := by decide
  rw [e1, e0]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.partInstall, BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_allOnes, BitVec.getLsbD_zero]
  by_cases h : i < 16
  · simp [hi, h, show i < 64 by omega]
  · simp [hi, h, show i < 64 by omega, show i - 16 < 16 by omega, show 16 + (i - 16) = i by omega,
      show i - 16 < 64 by omega]

theorem dj_head {s : ArmState} {here y : BitVec 64} {r : BitVec 5} (hr : r.toNat < 13)
    {xs : List ArmInst}
    (hasm : AsmAt s here (movz (X 14) 0 (y.extractLsb' 0 16) :: movk (X 14) 1 (y.extractLsb' 16 16) ::
      addRegW (X 13) r (X 14) :: xs))
    (hpc : read_pc s = here) (herr : read_err s = StateError.None) :
    Straight s here 3 (target.isa.run 3 s) ∧
      (∀ q, q ≠ X 13 → q ≠ X 14 → read_gpr 64 q (target.isa.run 3 s) = read_gpr 64 q s) ∧
      read_pc (target.isa.run 3 s) = here + 12#64 ∧
      read_gpr 64 (X 13) (target.isa.run 3 s) =
        BitVec.ofNat 64 (((read_gpr 64 r s).toNat + y.toNat) % 2 ^ 32) := by
  have herr' : ∀ {s'}, Frame s s' → read_err s' = StateError.None := fun hF => hF.2.2.trans herr
  have hr31 : r ≠ 31#5 := by intro e; rw [e] at hr; simp at hr
  have hr14 : r ≠ X 14 := by intro e; rw [e] at hr; simp [X] at hr
  obtain ⟨S1, p1, g1⟩ := regWrite_run hasm hpc herr
    (by rw [exec_movz _ _ (by decide)]; exact regWrite_wpc)
  have hA2 := AsmAt.of_frame S1.frame hasm.tail
  obtain ⟨S2, p2, g2⟩ := regWrite_run hA2 p1 (herr' S1.frame)
    (by rw [exec_movk _ _ (by decide)]; exact regWrite_wpc)
  have F2 := S1.frame.trans S2.frame
  have hA3 := AsmAt.of_frame S2.frame hA2.tail
  obtain ⟨S3, p3, g3⟩ := regWrite_run hA3 p2 (herr' F2)
    (by rw [exec_addRegW _ _ _ _ (by decide) hr31 (by decide)]; exact regWrite_regStep _ _ _)
  have e : target.isa.run 3 s = target.isa.run 1 (target.isa.run 1 (target.isa.run 1 s)) := rfl
  rw [e]
  refine ⟨Straight.append (Straight.append S1 (Straight.cast S2 (by addr_eq)))
    (Straight.cast S3 (by addr_eq)), fun q h13 h14 => ?_, by rw [p3]; addr_eq, ?_⟩
  · rw [g3, if_neg h13, g2, if_neg h14, g1, if_neg h14]
  · rw [g3, if_pos rfl, read_gpr32, read_gpr32, g2, if_neg hr14, g1, if_neg hr14, g2, if_pos rfl,
      g1, if_pos rfl, low32]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth, BitVec.toNat_add]

/-! ## The two djump rows -/

variable {B : Backend} {exitStub : Layout → BitVec 64} {L : Layout} {P : PVM.Program} {i : Nat}
  {c : Ctx} {s : ArmState} {gas : UInt64} {φ : PVM.Regs} {μ : PVM.Memory}

theorem djTail_length (near : Bool) (p e d : BitVec 64) (len : Nat) :
    (djTail near p e d len).length = 20 + 2 * (if near then 1 else 7) := by
  simp only [djTail, movConst, List.length_append, List.length_cons, List.length_nil,
    jumpTo_length_ite]; omega

/-- After a straight prefix of `m` steps that leaves the address in X13 and the invariant for
    φ', the tail finishes the row. -/
theorem djump_finish (h : Hyps B exitStub L P i c s gas φ μ) {m a : Nat} {φ' : PVM.Regs}
    (S : Straight s (L.entryL i) m (target.isa.run m s))
    (hm : (emitControl B.panicStub exitStub c).length =
      m + (djTail (decide (L.code.length ≤ 2 ^ 20)) (B.panicStub L) (exitStub L)
        (L.entryL i + BitVec.ofNat 64 (4 * m)) L.djumpTable.length).length)
    (hasmT : AsmAt (target.isa.run m s) (L.entryL i + BitVec.ofNat 64 (4 * m))
      (djTail (decide (L.code.length ≤ 2 ^ 20)) (B.panicStub L) (exitStub L)
        (L.entryL i + BitVec.ofNat 64 (4 * m)) L.djumpTable.length))
    (hpc1 : read_pc (target.isa.run m s) = L.entryL i + BitVec.ofNat 64 (4 * m))
    (hi1 : Inv L (target.isa.run m s) gas φ' μ) (ha : a < 2 ^ 32)
    (h13 : read_gpr 64 (X 13) (target.isa.run m s) = BitVec.ofNat 64 a)
    (hfree : P.freeStep i φ μ = ((P.djump i a).1, (P.djump i a).2, φ', μ))
    (hterm : PVM.isTerminator (P.zeta i) = true) :
    ∃ n, 0 < n ∧ Segment target L s n ∧ InstrPost target L P i gas φ μ (target.isa.run n s) := by
  set near := decide (L.code.length ≤ 2 ^ 20)
  have hlenT := djTail_length near (B.panicStub L) (exitStub L)
    (L.entryL i + BitVec.ofNat 64 (4 * m)) L.djumpTable.length
  obtain ⟨n, hn, hseg, hpost⟩ := djTail_ok (P := P) (i := i) hasmT hpc1 hi1 ha h13
    h.ctx.2.2.2.2.2.2.2.2 h.disj
    (fun hn => by
      have hl : near = true := hn
      refine ⟨?_, ?_⟩
      · rw [show L.entryL i + BitVec.ofNat 64 (4 * m) + 80#64 =
          L.entryL i + BitVec.ofNat 64 (4 * (m + 20)) by addr_eq]
        exact h.near_ok (by rw [hm, hlenT, hl]; simp) h.cc.2 hn
      · rw [show L.entryL i + BitVec.ofNat 64 (4 * m) +
            BitVec.ofNat 64 (4 * (20 + (jumpTo near 0 0).length)) =
          L.entryL i + BitVec.ofNat 64 (4 * (m + 20 + (jumpTo near 0 0).length)) by addr_eq]
        exact h.near_ok (by rw [hm, hlenT, jumpTo_length_ite, hl]; simp) h.cc.1 hn)
    (fun k hk => by
      have := h.exit (m + k) (by rw [hm]; omega)
      rwa [show L.entryL i + BitVec.ofNat 64 (4 * (m + k)) =
        L.entryL i + BitVec.ofNat 64 (4 * m) + BitVec.ofNat 64 (4 * k) by addr_eq] at this)
    h.panic h.exitOK
  have hseg' := seg_append (seg_of_straight S (fun k hk => h.exit k (by rw [hm]; omega))) hseg
  refine ⟨m + n, by omega, hseg', ?_⟩
  rw [run_add]
  obtain ⟨hc, hh, hp⟩ := hpost
  rcases Spec.Pvm.djump_status P i a with e | e | e
  · simp only [InstrPost, hfree, e, hterm, Bool.not_true]; exact hc e
  · simp only [InstrPost, hfree, e]; exact hp e
  · simp only [InstrPost, hfree, e]; exact hh e

theorem jumpInd_ok (h : Hyps B exitStub L P i c s gas φ μ) (a : PVM.RegIdx) (y : UInt64)
    (hins : c.ins = .regImm .jumpInd a y) :
    ∃ n, 0 < n ∧ Segment target L s n ∧ InstrPost target L P i gas φ μ (target.isa.run n s) := by
  have hemit : emitControl B.panicStub exitStub c =
      [movz (X 14) 0 (y.toBitVec.extractLsb' 0 16), movk (X 14) 1 (y.toBitVec.extractLsb' 16 16),
        addRegW (X 13) (regMap a) (X 14)] ++
      djTail (decide (L.code.length ≤ 2 ^ 20)) (B.panicStub L) (exitStub L) (L.entryL i + BitVec.ofNat 64 (4 * 3))
        L.djumpTable.length := by
    simp only [emitControl, hins, h.layout, h.ci, djumpCode, List.append_nil]; rfl
  have hasm := h.asm
  rw [hemit] at hasm
  obtain ⟨SH, kH, pH, vH⟩ := dj_head (regMap_lt a) (by simpa using hasm) h.pc h.err
  have hiH : Inv L (target.isa.run 3 s) gas φ μ := inv_frame h.inv SH.frame (fun r hk =>
    kH r (keptNe hk 13 (by omega) (by omega)) (keptNe hk 14 (by omega) (by omega)))
  have hregA : (read_gpr 64 (regMap a) s).toNat = (φ.get a).toNat := by
    rw [show read_gpr 64 (regMap a) s = (φ.get a).toBitVec from h.inv.2.2.1 a]; rfl
  rw [hregA] at vH
  have hT := AsmAt.of_frame SH.frame hasm.append_right
  simp only [List.length_cons, List.length_nil] at hT
  refine djump_finish h SH (by
      rw [hemit]; simp only [List.length_append, List.length_cons, List.length_nil]; all_goals omega)
    hT (by rw [pH]; all_goals addr_eq) hiH
    (Nat.mod_lt _ (by decide)) (by rw [vH]) ?_ (by rw [h.term, hins]; rfl)
  rw [h.free, hins, Spec.Pvm.exec_jumpInd]
  all_goals rfl

theorem loadImmJumpInd_ok (h : Hyps B exitStub L P i c s gas φ μ) (a b : PVM.RegIdx)
    (x y : UInt64) (hins : c.ins = .twoRegTwoImm .loadImmJumpInd a b x y) :
    ∃ n, 0 < n ∧ Segment target L s n ∧ InstrPost target L P i gas φ μ (target.isa.run n s) := by
  have hemit : emitControl B.panicStub exitStub c =
      [movz (X 14) 0 (y.toBitVec.extractLsb' 0 16), movk (X 14) 1 (y.toBitVec.extractLsb' 16 16),
        addRegW (X 13) (regMap b) (X 14)] ++ (movConst (regMap a) x.toBitVec ++
      djTail (decide (L.code.length ≤ 2 ^ 20)) (B.panicStub L) (exitStub L) (L.entryL i + BitVec.ofNat 64 (4 * 7))
        L.djumpTable.length) := by
    simp only [emitControl, hins, h.layout, h.ci, djumpCode, List.append_assoc]
    simp [movConst]
  have hasm := h.asm
  rw [hemit] at hasm
  obtain ⟨SH, kH, pH, vH⟩ := dj_head (regMap_lt b) (by simpa using hasm) h.pc h.err
  have hregB : (read_gpr 64 (regMap b) s).toNat = (φ.get b).toNat := by
    rw [show read_gpr 64 (regMap b) s = (φ.get b).toBitVec from h.inv.2.2.1 b]; rfl
  rw [hregB] at vH
  have hiH : Inv L (target.isa.run 3 s) gas φ μ := inv_frame h.inv SH.frame (fun r hk =>
    kH r (keptNe hk 13 (by omega) (by omega)) (keptNe hk 14 (by omega) (by omega)))
  -- φ_a := x, after the address is read
  have hP := AsmAt.of_frame SH.frame hasm.append_right
  simp only [List.length_cons, List.length_nil] at hP
  rw [show L.entryL i + BitVec.ofNat 64 (4 * (0 + 1 + 1 + 1)) = L.entryL i + 12#64 by addr_eq] at hP
  obtain ⟨SP, pP, gP, kP⟩ := movConst_run (regMap_ne_31 a) hP (by rw [pH]) (SH.frame.2.2.trans h.err)
  have hiP : Inv L (target.isa.run 4 (target.isa.run 3 s)) gas (φ.set a x) μ :=
    inv_set hiH SP.frame a x gP (fun r _ hr => kP r hr)
  have h13P : read_gpr 64 (X 13) (target.isa.run 4 (target.isa.run 3 s)) =
      BitVec.ofNat 64 (((φ.get b).toNat + y.toNat) % 2 ^ 32) := by
    rw [kP _ (fun e => by have := regMap_lt a; rw [← e] at this; simp [X] at this), vH]
    rfl
  have hT := AsmAt.of_frame SP.frame hP.append_right
  rw [show L.entryL i + 12#64 + BitVec.ofNat 64 (4 * (movConst (regMap a) x.toBitVec).length) =
    L.entryL i + BitVec.ofNat 64 (4 * 7) by simp [movConst]; addr_eq] at hT
  have e7 : target.isa.run 7 s = target.isa.run 4 (target.isa.run 3 s) := by rw [← run_add]
  have S7 : Straight s (L.entryL i) 7 (target.isa.run 7 s) := by
    rw [e7]; exact Straight.append SH (Straight.cast SP (by rw [show L.entryL i + 12#64 =
      L.entryL i + BitVec.ofNat 64 (4 * 3) by addr_eq]))
  rw [← e7] at hT hiP h13P pP
  refine djump_finish h S7 (by
      rw [hemit]; simp only [movConst, List.length_append, List.length_cons, List.length_nil]; omega)
    hT (by rw [pP]; all_goals addr_eq) hiP
    (Nat.mod_lt _ (by decide)) h13P ?_ (by rw [h.term, hins]; rfl)
  rw [h.free, hins, Spec.Pvm.exec_loadImmJumpInd]; simp

end Recomp.Arm64.Control
