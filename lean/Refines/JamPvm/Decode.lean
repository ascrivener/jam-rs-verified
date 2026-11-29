import Refines.JamPvm.Operands
import Bridge.JamPvm.Instr
import Spec.JamPvm.Decode

/-! # Rust decoding refines jam-lean's `PVM.Program.decode` (GP v0.8.1 §A.5)

The proofs use jam-lean only through `Spec/JamPvm/`. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamPvm

open jam_pvm jam_pvm.operands Bridge.Pvm

/-! ## Opcode tables -/

/-- `format_of` is `PVM.formatOf?`. -/
theorem format_of_spec (b : U8) :
    instr.format_of b ⦃ r => r.map ArgFormat.toLean = PVM.formatOf? b.val ⦄ := by
  have key : ∀ n : Fin 256, okIs (instr.format_of ⟨BitVec.ofNat 8 n⟩)
      (fun r => decide (r.map ArgFormat.toLean = (Spec.Pvm.formatTable.find? (·.1 == n.val)).map (·.2))) = true := by
    decide +kernel
  rw [Spec.Pvm.formatOf?_eq _ b.hBounds, ← u8_ofNat_val b]
  have := okIs_spec (key ⟨b.val, b.hBounds⟩)
  simpa using this

/-- `no_args_op_of` is `PVM.NoArgsOp.ofOpcode?`. -/
theorem no_args_op_of_spec (b : U8) :
    instr.no_args_op_of b ⦃ r => r.map NoArgsOp.toLean = PVM.NoArgsOp.ofOpcode? b.val ⦄ := by
  have key : ∀ n : Fin 256, okIs (instr.no_args_op_of ⟨BitVec.ofNat 8 n⟩)
      (fun r => decide (r.map NoArgsOp.toLean = (Spec.Pvm.noArgsTable.find? (·.1 == n.val)).map (·.2))) = true := by
    decide +kernel
  rw [Spec.Pvm.NoArgsOp.ofOpcode?_eq _ b.hBounds, ← u8_ofNat_val b]
  have := okIs_spec (key ⟨b.val, b.hBounds⟩)
  simpa using this

/-- `one_imm_op_of` is `PVM.OneImmOp.ofOpcode?`. -/
theorem one_imm_op_of_spec (b : U8) :
    instr.one_imm_op_of b ⦃ r => r.map OneImmOp.toLean = PVM.OneImmOp.ofOpcode? b.val ⦄ := by
  have key : ∀ n : Fin 256, okIs (instr.one_imm_op_of ⟨BitVec.ofNat 8 n⟩)
      (fun r => decide (r.map OneImmOp.toLean = (Spec.Pvm.oneImmTable.find? (·.1 == n.val)).map (·.2))) = true := by
    decide +kernel
  rw [Spec.Pvm.OneImmOp.ofOpcode?_eq _ b.hBounds, ← u8_ofNat_val b]
  have := okIs_spec (key ⟨b.val, b.hBounds⟩)
  simpa using this

/-- `reg_ext_imm_op_of` is `PVM.RegExtImmOp.ofOpcode?`. -/
theorem reg_ext_imm_op_of_spec (b : U8) :
    instr.reg_ext_imm_op_of b ⦃ r => r.map RegExtImmOp.toLean = PVM.RegExtImmOp.ofOpcode? b.val ⦄ := by
  have key : ∀ n : Fin 256, okIs (instr.reg_ext_imm_op_of ⟨BitVec.ofNat 8 n⟩)
      (fun r => decide (r.map RegExtImmOp.toLean = (Spec.Pvm.regExtImmTable.find? (·.1 == n.val)).map (·.2))) = true := by
    decide +kernel
  rw [Spec.Pvm.RegExtImmOp.ofOpcode?_eq _ b.hBounds, ← u8_ofNat_val b]
  have := okIs_spec (key ⟨b.val, b.hBounds⟩)
  simpa using this

/-- `two_imm_op_of` is `PVM.TwoImmOp.ofOpcode?`. -/
theorem two_imm_op_of_spec (b : U8) :
    instr.two_imm_op_of b ⦃ r => r.map TwoImmOp.toLean = PVM.TwoImmOp.ofOpcode? b.val ⦄ := by
  have key : ∀ n : Fin 256, okIs (instr.two_imm_op_of ⟨BitVec.ofNat 8 n⟩)
      (fun r => decide (r.map TwoImmOp.toLean = (Spec.Pvm.twoImmTable.find? (·.1 == n.val)).map (·.2))) = true := by
    decide +kernel
  rw [Spec.Pvm.TwoImmOp.ofOpcode?_eq _ b.hBounds, ← u8_ofNat_val b]
  have := okIs_spec (key ⟨b.val, b.hBounds⟩)
  simpa using this

/-- `one_offset_op_of` is `PVM.OneOffsetOp.ofOpcode?`. -/
theorem one_offset_op_of_spec (b : U8) :
    instr.one_offset_op_of b ⦃ r => r.map OneOffsetOp.toLean = PVM.OneOffsetOp.ofOpcode? b.val ⦄ := by
  have key : ∀ n : Fin 256, okIs (instr.one_offset_op_of ⟨BitVec.ofNat 8 n⟩)
      (fun r => decide (r.map OneOffsetOp.toLean = (Spec.Pvm.oneOffsetTable.find? (·.1 == n.val)).map (·.2))) = true := by
    decide +kernel
  rw [Spec.Pvm.OneOffsetOp.ofOpcode?_eq _ b.hBounds, ← u8_ofNat_val b]
  have := okIs_spec (key ⟨b.val, b.hBounds⟩)
  simpa using this

/-- `reg_imm_op_of` is `PVM.RegImmOp.ofOpcode?`. -/
theorem reg_imm_op_of_spec (b : U8) :
    instr.reg_imm_op_of b ⦃ r => r.map RegImmOp.toLean = PVM.RegImmOp.ofOpcode? b.val ⦄ := by
  have key : ∀ n : Fin 256, okIs (instr.reg_imm_op_of ⟨BitVec.ofNat 8 n⟩)
      (fun r => decide (r.map RegImmOp.toLean = (Spec.Pvm.regImmTable.find? (·.1 == n.val)).map (·.2))) = true := by
    decide +kernel
  rw [Spec.Pvm.RegImmOp.ofOpcode?_eq _ b.hBounds, ← u8_ofNat_val b]
  have := okIs_spec (key ⟨b.val, b.hBounds⟩)
  simpa using this

/-- `reg_two_imm_op_of` is `PVM.RegTwoImmOp.ofOpcode?`. -/
theorem reg_two_imm_op_of_spec (b : U8) :
    instr.reg_two_imm_op_of b ⦃ r => r.map RegTwoImmOp.toLean = PVM.RegTwoImmOp.ofOpcode? b.val ⦄ := by
  have key : ∀ n : Fin 256, okIs (instr.reg_two_imm_op_of ⟨BitVec.ofNat 8 n⟩)
      (fun r => decide (r.map RegTwoImmOp.toLean = (Spec.Pvm.regTwoImmTable.find? (·.1 == n.val)).map (·.2))) = true := by
    decide +kernel
  rw [Spec.Pvm.RegTwoImmOp.ofOpcode?_eq _ b.hBounds, ← u8_ofNat_val b]
  have := okIs_spec (key ⟨b.val, b.hBounds⟩)
  simpa using this

/-- `reg_imm_offset_op_of` is `PVM.RegImmOffsetOp.ofOpcode?`. -/
theorem reg_imm_offset_op_of_spec (b : U8) :
    instr.reg_imm_offset_op_of b ⦃ r => r.map RegImmOffsetOp.toLean = PVM.RegImmOffsetOp.ofOpcode? b.val ⦄ := by
  have key : ∀ n : Fin 256, okIs (instr.reg_imm_offset_op_of ⟨BitVec.ofNat 8 n⟩)
      (fun r => decide (r.map RegImmOffsetOp.toLean = (Spec.Pvm.regImmOffsetTable.find? (·.1 == n.val)).map (·.2))) = true := by
    decide +kernel
  rw [Spec.Pvm.RegImmOffsetOp.ofOpcode?_eq _ b.hBounds, ← u8_ofNat_val b]
  have := okIs_spec (key ⟨b.val, b.hBounds⟩)
  simpa using this

/-- `two_reg_op_of` is `PVM.TwoRegOp.ofOpcode?`. -/
theorem two_reg_op_of_spec (b : U8) :
    instr.two_reg_op_of b ⦃ r => r.map TwoRegOp.toLean = PVM.TwoRegOp.ofOpcode? b.val ⦄ := by
  have key : ∀ n : Fin 256, okIs (instr.two_reg_op_of ⟨BitVec.ofNat 8 n⟩)
      (fun r => decide (r.map TwoRegOp.toLean = (Spec.Pvm.twoRegTable.find? (·.1 == n.val)).map (·.2))) = true := by
    decide +kernel
  rw [Spec.Pvm.TwoRegOp.ofOpcode?_eq _ b.hBounds, ← u8_ofNat_val b]
  have := okIs_spec (key ⟨b.val, b.hBounds⟩)
  simpa using this

/-- `two_reg_imm_op_of` is `PVM.TwoRegImmOp.ofOpcode?`. -/
theorem two_reg_imm_op_of_spec (b : U8) :
    instr.two_reg_imm_op_of b ⦃ r => r.map TwoRegImmOp.toLean = PVM.TwoRegImmOp.ofOpcode? b.val ⦄ := by
  have key : ∀ n : Fin 256, okIs (instr.two_reg_imm_op_of ⟨BitVec.ofNat 8 n⟩)
      (fun r => decide (r.map TwoRegImmOp.toLean = (Spec.Pvm.twoRegImmTable.find? (·.1 == n.val)).map (·.2))) = true := by
    decide +kernel
  rw [Spec.Pvm.TwoRegImmOp.ofOpcode?_eq _ b.hBounds, ← u8_ofNat_val b]
  have := okIs_spec (key ⟨b.val, b.hBounds⟩)
  simpa using this

/-- `two_reg_offset_op_of` is `PVM.TwoRegOffsetOp.ofOpcode?`. -/
theorem two_reg_offset_op_of_spec (b : U8) :
    instr.two_reg_offset_op_of b ⦃ r => r.map TwoRegOffsetOp.toLean = PVM.TwoRegOffsetOp.ofOpcode? b.val ⦄ := by
  have key : ∀ n : Fin 256, okIs (instr.two_reg_offset_op_of ⟨BitVec.ofNat 8 n⟩)
      (fun r => decide (r.map TwoRegOffsetOp.toLean = (Spec.Pvm.twoRegOffsetTable.find? (·.1 == n.val)).map (·.2))) = true := by
    decide +kernel
  rw [Spec.Pvm.TwoRegOffsetOp.ofOpcode?_eq _ b.hBounds, ← u8_ofNat_val b]
  have := okIs_spec (key ⟨b.val, b.hBounds⟩)
  simpa using this

/-- `two_reg_two_imm_op_of` is `PVM.TwoRegTwoImmOp.ofOpcode?`. -/
theorem two_reg_two_imm_op_of_spec (b : U8) :
    instr.two_reg_two_imm_op_of b ⦃ r => r.map TwoRegTwoImmOp.toLean = PVM.TwoRegTwoImmOp.ofOpcode? b.val ⦄ := by
  have key : ∀ n : Fin 256, okIs (instr.two_reg_two_imm_op_of ⟨BitVec.ofNat 8 n⟩)
      (fun r => decide (r.map TwoRegTwoImmOp.toLean = (Spec.Pvm.twoRegTwoImmTable.find? (·.1 == n.val)).map (·.2))) = true := by
    decide +kernel
  rw [Spec.Pvm.TwoRegTwoImmOp.ofOpcode?_eq _ b.hBounds, ← u8_ofNat_val b]
  have := okIs_spec (key ⟨b.val, b.hBounds⟩)
  simpa using this

/-- `three_reg_op_of` is `PVM.ThreeRegOp.ofOpcode?`. -/
theorem three_reg_op_of_spec (b : U8) :
    instr.three_reg_op_of b ⦃ r => r.map ThreeRegOp.toLean = PVM.ThreeRegOp.ofOpcode? b.val ⦄ := by
  have key : ∀ n : Fin 256, okIs (instr.three_reg_op_of ⟨BitVec.ofNat 8 n⟩)
      (fun r => decide (r.map ThreeRegOp.toLean = (Spec.Pvm.threeRegTable.find? (·.1 == n.val)).map (·.2))) = true := by
    decide +kernel
  rw [Spec.Pvm.ThreeRegOp.ofOpcode?_eq _ b.hBounds, ← u8_ofNat_val b]
  have := okIs_spec (key ⟨b.val, b.hBounds⟩)
  simpa using this

/-! ## Decoding -/

theorem zetaLE_lt (P : PVM.Program) (s n : Nat) : P.zetaLE s n < 2 ^ (8 * n) := by
  induction n generalizing s with
  | zero => simp [Spec.Pvm.zetaLE_zero]
  | succ n ih =>
    rw [Spec.Pvm.zetaLE_succ]
    have hz : P.zeta s < 256 := by
      rw [Spec.Pvm.zeta_eq]; split
      · exact UInt8.toNat_lt _
      · decide
    have := ih (s + 1)
    rw [show 8 * (n + 1) = 8 * n + 8 by omega, Nat.pow_add]
    omega

/-- $\min(12, x)$: `reg_idx x` is `min 12 x`. -/
theorem reg_idx_spec (x : U8) : instr.reg_idx x ⦃ r => reg r = PVM.regIdx x.val ⦄ := by
  have key : ∀ n : Fin 256, okIs (instr.reg_idx ⟨BitVec.ofNat 8 n⟩)
      (fun r => decide ((reg r).val = min 12 n.val)) = true := by
    decide +kernel
  have := okIs_spec (key ⟨x.val, x.hBounds⟩)
  rw [u8_ofNat_val] at this
  apply WP.spec_mono this
  intro r hr
  apply Fin.ext; rw [Spec.Pvm.regIdx_val]; simpa using hr

/-- `Reg::index` is the register's index in $\mathbb{N}_{13}$ (so it is `< 13`). -/
theorem reg_index_spec (r : instr.Reg) : instr.Reg.index r ⦃ k => k.val = (reg r).val ⦄ := by
  cases r <;> simp [instr.Reg.index, reg]

/-- The register of operand octet `x`, read back as an index: $\min(12, x)$. -/
theorem reg_idx_index (x : U8) :
    (do let r ← instr.reg_idx x; instr.Reg.index r : Result Usize) ⦃ k => k.val = min 12 x.val ⦄ := by
  step with reg_idx_spec as ⟨r, hr⟩
  step with reg_index_spec as ⟨k, hk⟩
  rw [hk, hr, Spec.Pvm.regIdx_val]

theorem sub_sat_spec (a b : Usize) : decode.sub_sat a b ⦃ r => r.val = a.val - b.val ⦄ := by
  unfold decode.sub_sat
  split
  · step*
  · simp only [WP.spec_ok]; scalar_tac

theorem min4_spec (x : Usize) : decode.min4 x ⦃ r => r.val = min 4 x.val ⦄ := by
  unfold decode.min4
  split
  · simp only [WP.spec_ok]; scalar_tac
  · simp only [WP.spec_ok]; scalar_tac

/-- An offset: `offset_at code i off n` is `P.offsetAt i (i + off) n`, for `n ≤ 8`. -/
theorem offset_at_spec (P : PVM.Program) (code : Slice U8) (hc : P.code = byteArray code)
    (i off n : Usize) (hn : n.val ≤ 8) (hoff : off.val + n.val ≤ Usize.max) :
    decode.offset_at code i off n ⦃ r => r.val = P.offsetAt i.val (i.val + off.val) n.val ⦄ := by
  unfold decode.offset_at
  rw [Spec.Pvm.offsetAt_eq, Spec.Pvm.signed_eq]
  step with read_le_spec P code hc i off n hn hoff as ⟨a, ha⟩
  have hlt := zetaLE_lt P (i.val + off.val) n.val
  have hI : ∀ x : Nat, x < 2 ^ 64 → (x : Int) ≤ IScalar.max .I128 := by
    intro x hx; simp only [IScalar.max_IScalarTy_I128_eq, I128.max_eq]; omega
  have hi64 : i.val < 2 ^ 64 := Nat.lt_of_le_of_lt (by scalar_tac : i.val ≤ Usize.max) usize_max_lt
  step with UScalar.hcast_inBounds_spec .I128 i (hI _ hi64) as ⟨base, hbase⟩
  split
  · rename_i h0
    have : n.val = 0 := by scalar_tac
    simp only [WP.spec_ok]
    rw [this] at ha hlt ⊢
    have : a.val = 0 := by simp at hlt; omega
    simp [hbase, ← ha, this]
  · have hn0 : 0 < n.val := by scalar_tac
    have hh : 2 ^ (8 * n.val - 1) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
    have h2 : 2 ^ (8 * n.val) = 2 * 2 ^ (8 * n.val - 1) := by
      rw [← Nat.pow_succ']; congr 1; omega
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨half, hhalf2, hhalf⟩
    have hhalf' : half.val = 2 ^ (8 * n.val - 1) := by
      rw [hhalf2, hi2, hi1, Nat.one_shiftLeft]; exact Nat.mod_eq_of_lt (by simpa [U64.size, U64.numBits] using hh)
    split
    · rename_i h
      have h' : P.zetaLE (i.val + off.val) n.val < 2 ^ (8 * n.val - 1) := by scalar_tac
      step with UScalar.hcast_inBounds_spec .I128 a (hI _ (by scalar_tac)) as ⟨a', ha'⟩
      step as ⟨r, hr⟩
      simp only [h', ite_true]
      rw [hr, hbase, ha', ha]
    · rename_i h
      have h' : ¬ P.zetaLE (i.val + off.val) n.val < 2 ^ (8 * n.val - 1) := by scalar_tac
      step with UScalar.hcast_inBounds_spec .I128 a (hI _ (by scalar_tac)) as ⟨a', ha'⟩
      step as ⟨i4, hi4⟩
      step with UScalar.hcast_inBounds_spec .I128 half (hI _ (by scalar_tac)) as ⟨h5, hh5⟩
      step as ⟨i6, hi6⟩
      step as ⟨r, hr⟩
      simp only [h', ite_false]
      rw [hr, hi4, hi6, hbase, ha', hh5, hhalf', ha]
      have : ((2 ^ (8 * n.val) : Nat) : Int) = 2 * ((2 ^ (8 * n.val - 1) : Nat) : Int) := by
        rw [h2]; push_cast; ring
      push_cast at this ⊢; rw [this]; ring

attribute [local step] reg_idx_spec sub_sat_spec min4_spec no_args_op_of_spec one_imm_op_of_spec
  reg_ext_imm_op_of_spec two_imm_op_of_spec one_offset_op_of_spec reg_imm_op_of_spec
  reg_two_imm_op_of_spec reg_imm_offset_op_of_spec two_reg_op_of_spec two_reg_imm_op_of_spec
  two_reg_offset_op_of_spec two_reg_two_imm_op_of_spec three_reg_op_of_spec

/-- Decoding (GP §A.5): `decode code mask i` is `P.decode i`, read through `Instr.toLean`. -/
theorem decode_spec (P : PVM.Program) (code : Slice U8) (mask : Slice Bool)
    (hc : P.code = byteArray code) (hk : P.mask = mask.val.toArray) (i : Usize) :
    decode.decode code mask i ⦃ r => r.map Instr.toLean = P.decode i.val ⦄ := by
  unfold decode.decode
  step with zeta_spec P code hc as ⟨op, hop⟩
  step with skip_spec P mask hk as ⟨l, hl⟩
  step with zeta_spec P code hc as ⟨b1, hb1⟩
  step as ⟨i1, hi1⟩
  step with reg_idx_spec as ⟨lo, hlo⟩
  step as ⟨i2, hi2⟩
  step with reg_idx_spec as ⟨hi, hhi⟩
  step with format_of_spec as ⟨o, ho⟩
  simp only [Nat.add_zero] at hop
  have hlo' : reg lo = PVM.regIdx (P.zeta (i.val + 1) % 16) := by rw [hlo, hi1, hb1]
  have hhi' : reg hi = PVM.regIdx (P.zeta (i.val + 1) / 16) := by rw [hhi, hi2, hb1]
  rw [hop] at ho
  rcases o with _ | af
  · simp only [WP.spec_ok]; rw [Spec.Pvm.decode_none P _ ho.symm]; rfl
  · cases af
    all_goals first
      | (rw [Spec.Pvm.decode_noArgs P _ ho.symm]) | (rw [Spec.Pvm.decode_oneImm P _ ho.symm])
      | (rw [Spec.Pvm.decode_regExtImm P _ ho.symm]) | (rw [Spec.Pvm.decode_twoImm P _ ho.symm])
      | (rw [Spec.Pvm.decode_oneOffset P _ ho.symm]) | (rw [Spec.Pvm.decode_regImm P _ ho.symm])
      | (rw [Spec.Pvm.decode_regTwoImm P _ ho.symm])
      | (rw [Spec.Pvm.decode_regImmOffset P _ ho.symm])
      | (rw [Spec.Pvm.decode_twoReg P _ ho.symm]) | (rw [Spec.Pvm.decode_twoRegImm P _ ho.symm])
      | (rw [Spec.Pvm.decode_twoRegOffset P _ ho.symm])
      | (rw [Spec.Pvm.decode_twoRegTwoImm P _ ho.symm])
      | (rw [Spec.Pvm.decode_threeReg P _ ho.symm])
    all_goals
      have hz := zeta_spec P code hc
      have himm := imm_at_spec P code hc
      have hrd := read_le_spec P code hc
      have hoff := offset_at_spec P code hc
      step as ⟨o1, ho1⟩
      rw [hop] at ho1
      rcases o1 with _ | o2
      · simp only [WP.spec_ok]; rw [← ho1]; rfl
      · rw [← ho1]
        step*
        clear hz himm hrd hoff
        simp_all [Instr.toLean, Nat.add_assoc]

/-! ## The bridges used above are lossless (restated here so the axiom check covers them) -/

theorem reg_injective : Function.Injective Bridge.Pvm.reg := Bridge.Pvm.reg_injective
theorem instr_toLean_injective : Function.Injective Bridge.Pvm.Instr.toLean :=
  Bridge.Pvm.Instr.toLean_injective
theorem argFormat_toLean_injective : Function.Injective Bridge.Pvm.ArgFormat.toLean :=
  Bridge.Pvm.ArgFormat.toLean_injective
theorem byteArray_injective : Function.Injective Bridge.Pvm.byteArray := Bridge.Pvm.byteArray_injective

/-- The immediates of a decoded instruction reach jam-lean's `exec` as their Rust values. -/
theorem imm_toNat (x : U64) : (UInt64.ofNat x.val).toNat = x.val := Bridge.Pvm.imm_toNat x

end Refines.JamPvm
