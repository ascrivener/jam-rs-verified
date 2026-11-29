import Generated.JamPvm.Funs
import Bridge.JamPvm
import Spec.JamPvm

/-! # The Rust PVM refines jam-lean's (GP v0.8.1 Appendix A)

The proofs use jam-lean only through the characterisation lemmas of `Spec/JamPvm.lean`.

Each theorem states that a function of `crates/jam-pvm`, as translated by Aeneas, returns without
panicking and computes jam-lean's value. Program data is related to jam-lean's `PVM.Program` by
`P.code = Bridge.Pvm.byteArray code` and `P.mask = mask.val.toArray`. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamPvm

open jam_pvm Bridge.Pvm

/-! ## Operand helpers -/

/-- $\mathcal{X}_n$: `sext n x` is `PVM.Num.sext n x`. -/
theorem sext_spec (n : Usize) (x : U64) :
    sext n x ⦃ r => r.val = PVM.Num.sext n.val x.val ⦄ := by
  unfold sext
  split
  · simp_all [Spec.Pvm.sext_zero]
  · split
    · simp only [WP.spec_ok]; rw [Spec.Pvm.sext_of_ge _ _ (by scalar_tac) x.hBounds]
    · have hn0 : 0 < n.val := by scalar_tac
      have hn8 : n.val < 8 := by scalar_tac
      have hlt : 2 ^ (8 * n.val) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
      have hge : 256 ≤ 2 ^ (8 * n.val) := by
        have := Nat.pow_le_pow_right (n := 2) (by decide) (show 8 ≤ 8 * n.val by omega); simpa using this
      have hhalf : 2 ^ (8 * n.val) / 2 = 2 ^ (8 * n.val - 1) := by
        rw [show 8 * n.val = (8 * n.val - 1) + 1 by omega, Nat.pow_succ, Nat.mul_div_cancel _ (by decide)]
        congr 1
      step as ⟨i, hi⟩
      step as ⟨w, hw, hw1⟩
      have hw' : w.val = 2 ^ (8 * n.val) := by
        rw [hw, hi, Nat.one_shiftLeft]; exact Nat.mod_eq_of_lt (by simpa [U64.size, U64.numBits] using hlt)
      step as ⟨m, hm⟩
      step as ⟨i1, hi1⟩
      rw [Spec.Pvm.sext_pos _ _ hn0]
      rw [hw'] at hm
      rw [hw', hhalf] at hi1
      split
      · rename_i h
        simp only [WP.spec_ok]
        have : m.val < i1.val := by scalar_tac
        have h' : x.val % 2 ^ (8 * n.val) < 2 ^ (8 * n.val - 1) := by omega
        simp only [h', ite_true]; exact hm
      · rename_i h
        have : ¬ m.val < i1.val := by scalar_tac
        have hm2 : m.val < 2 ^ (8 * n.val) := hm ▸ Nat.mod_lt _ (Nat.two_pow_pos _)
        have h' : ¬ x.val % 2 ^ (8 * n.val) < 2 ^ (8 * n.val - 1) := by omega
        simp only [h', ite_false]
        have hMAX : core.num.U64.MAX.val = 2 ^ 64 - 1 := rfl
        have hr : U64.rMax = 2 ^ 64 - 1 := rfl
        have hx : U64.max = 2 ^ 64 - 1 := by simp [U64.max, U64.numBits]
        step*

/-- $\zeta_{i+\text{off}}$: `zeta code i off` is `P.zeta (i + off)`. -/
theorem zeta_spec (P : PVM.Program) (code : Slice U8) (hc : P.code = byteArray code)
    (i off : Usize) :
    zeta code i off ⦃ r => r.val = P.zeta (i.val + off.val) ⦄ := by
  unfold zeta
  rw [Spec.Pvm.zeta_eq]
  have hs : P.code.size = code.length := by simp [hc]
  by_cases h : i.val + off.val < P.code.size
  · simp only [h, ↓reduceDIte]
    have h1 : i < Slice.len code := by scalar_tac
    have h2 : off.val < code.length - i.val := by scalar_tac
    simp only [h1, ite_true]
    step*
    simp only [hc] at h ⊢
    rw [byteArray_getElem_toNat]; simp [*]
  · simp only [h, ↓reduceDIte]
    split
    · step*
    · simp

/-- $(\mathbf{k} \frown [1, 1, \dots])_{i+\text{off}}$: `mask_ext mask i off` is `P.maskExt (i + off)`. -/
theorem mask_ext_spec (P : PVM.Program) (mask : Slice Bool) (hk : P.mask = mask.val.toArray)
    (i off : Usize) :
    mask_ext mask i off ⦃ r => r = P.maskExt (i.val + off.val) ⦄ := by
  unfold mask_ext
  rw [Spec.Pvm.maskExt_eq]
  have hs : P.mask.size = mask.length := by simp [hk, Slice.length]
  by_cases h : i.val + off.val < P.mask.size
  · simp only [h, ↓reduceDIte]
    have h1 : i < Slice.len mask := by scalar_tac
    simp only [h1, ite_true]
    step*
    simp [*]
  · simp only [h, ↓reduceDIte]
    split
    · step*
    · simp

/-- Loop of `skip`: from counter `j ≤ 24`, with no set bit at `i + 1 + j'` for `j' < j`, the loop
    returns `skip(i)`. -/
theorem skip_loop_spec (P : PVM.Program) (mask : Slice Bool) (hk : P.mask = mask.val.toArray)
    (i j : Usize) (hj : j.val ≤ 24)
    (hbefore : ∀ j' < j.val, P.maskExt (i.val + 1 + j') = false) :
    skip_loop mask i j ⦃ r => r.val = P.skip i.val ⦄ := by
  unfold skip_loop
  split
  · step as ⟨j1, hj1⟩
    step with mask_ext_spec P mask hk as ⟨b, hb⟩
    split
    · simp only [WP.spec_ok]
      rw [Spec.Pvm.skip_eq_of P i.val j.val (by scalar_tac) hbefore]
      rw [show i.val + 1 + j.val = i.val + (j.val + 1) by omega]; simp_all
    · apply skip_loop_spec P mask hk i j1 (by scalar_tac)
      intro j' hj'
      rcases Nat.lt_or_ge j' j.val with h | h
      · exact hbefore j' h
      · have : j' = j.val := by scalar_tac
        subst this; rw [show i.val + 1 + j.val = i.val + (j.val + 1) by omega]; simp_all
  · simp only [WP.spec_ok]
    rw [Spec.Pvm.skip_eq_24 P i.val (fun j' hj' => hbefore j' (by scalar_tac))]
    rfl
termination_by 24 - j.val
decreasing_by scalar_decr_tac

/-- skip: `skip mask i` is `P.skip i`. -/
theorem skip_spec (P : PVM.Program) (mask : Slice Bool) (hk : P.mask = mask.val.toArray)
    (i : Usize) :
    skip mask i ⦃ r => r.val = P.skip i.val ⦄ :=
  skip_loop_spec P mask hk i 0#usize (by simp) (by simp)

/-- Loop of `read_le`: with `k` octets left to read (from the top) and `acc` holding
    $\mathcal{E}_{n-k}^{-1}(\zeta_{i+\text{off}+k \dots+(n-k)})$, the loop returns $\mathcal{E}_n^{-1}(\zeta_{i+\text{off} \dots+n})$. -/
theorem read_le_loop_spec (P : PVM.Program) (code : Slice U8) (hc : P.code = byteArray code)
    (i off : Usize) (n : Nat) (acc : U64) (k : Usize) (hk : k.val ≤ n) (hn : n ≤ 8)
    (hoff : off.val + n ≤ Usize.max)
    (hacc : acc.val = P.zetaLE (i.val + off.val + k.val) (n - k.val))
    (hbound : acc.val < 2 ^ (8 * (n - k.val))) :
    read_le_loop code i off acc k ⦃ r => r.val = P.zetaLE (i.val + off.val) n ⦄ := by
  unfold read_le_loop
  split
  · have hk0 : 0 < k.val := by scalar_tac
    have hb : acc.val * 256 < 2 ^ (8 * (n - k.val) + 8) := by
      rw [Nat.pow_add]; exact Nat.mul_lt_mul_of_pos_right hbound (by decide)
    have hb' : 2 ^ (8 * (n - k.val) + 8) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
    step as ⟨k1, hk1⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step with zeta_spec P code hc as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    have hi4' : i4.val = i3.val := by simp [hi4]
    step as ⟨acc1, hacc1⟩
    apply read_le_loop_spec P code hc i off n acc1 k1 (by scalar_tac) hn hoff
    · rw [hacc1, hi4', hi3, hi1, hacc, hi2, hk1,
        show n - (k.val - 1) = (n - k.val) + 1 by omega, Spec.Pvm.zetaLE_succ]
      rw [show i.val + off.val + (k.val - 1) + 1 = i.val + off.val + k.val by omega,
        show i.val + (off.val + (k.val - 1)) = i.val + off.val + (k.val - 1) by omega]
      ring
    · rw [hk1, show n - (k.val - 1) = (n - k.val) + 1 by omega]
      have : i3.val < 256 := i3.hBounds
      have h8 : 2 ^ (8 * (n - k.val + 1)) = 2 ^ (8 * (n - k.val)) * 256 := by
        rw [Nat.mul_add, Nat.pow_add]
      scalar_tac
  · have : k.val = 0 := by scalar_tac
    simp_all
termination_by k.val
decreasing_by scalar_decr_tac

/-- $\mathcal{E}_n^{-1}(\zeta_{i+\text{off} \dots+n})$: `read_le code i off n` is `P.zetaLE (i + off) n`, for `n ≤ 8`. -/
theorem read_le_spec (P : PVM.Program) (code : Slice U8) (hc : P.code = byteArray code)
    (i off n : Usize) (hn : n.val ≤ 8) (hoff : off.val + n.val ≤ Usize.max) :
    read_le code i off n ⦃ r => r.val = P.zetaLE (i.val + off.val) n.val ⦄ :=
  read_le_loop_spec P code hc i off n.val 0#u64 n le_rfl hn hoff
    (by simp [Spec.Pvm.zetaLE_zero]) (by simp)

/-- $\mathcal{X}_n(\mathcal{E}_n^{-1}(\zeta_{i+\text{off} \dots+n}))$: `imm_at code i off n` is `P.immAt (i + off) n`,
    for `n ≤ 8`. -/
theorem imm_at_spec (P : PVM.Program) (code : Slice U8) (hc : P.code = byteArray code)
    (i off n : Usize) (hn : n.val ≤ 8) (hoff : off.val + n.val ≤ Usize.max) :
    imm_at code i off n ⦃ r => UInt64.ofNat r.val = P.immAt (i.val + off.val) n.val ⦄ := by
  unfold imm_at
  step with read_le_spec P code hc i off n hn hoff as ⟨v, hv⟩
  step with sext_spec as ⟨r, hr⟩
  rw [Spec.Pvm.immAt_eq, hr, hv]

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

theorem sub_sat_spec (a b : Usize) : instr.sub_sat a b ⦃ r => r.val = a.val - b.val ⦄ := by
  unfold instr.sub_sat
  split
  · step*
  · simp only [WP.spec_ok]; scalar_tac

theorem min4_spec (x : Usize) : instr.min4 x ⦃ r => r.val = min 4 x.val ⦄ := by
  unfold instr.min4
  split
  · simp only [WP.spec_ok]; scalar_tac
  · simp only [WP.spec_ok]; scalar_tac

/-- An offset: `offset_at code i off n` is `P.offsetAt i (i + off) n`, for `n ≤ 8`. -/
theorem offset_at_spec (P : PVM.Program) (code : Slice U8) (hc : P.code = byteArray code)
    (i off n : Usize) (hn : n.val ≤ 8) (hoff : off.val + n.val ≤ Usize.max) :
    instr.offset_at code i off n ⦃ r => r.val = P.offsetAt i.val (i.val + off.val) n.val ⦄ := by
  unfold instr.offset_at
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
    instr.decode code mask i ⦃ r => r.map Instr.toLean = P.decode i.val ⦄ := by
  unfold instr.decode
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

end Refines.JamPvm
