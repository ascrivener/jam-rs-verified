import BinarySpike.Basic
import BinarySpike.Code.DivS64
import Generated.JamPvm.Funs
import PVMLemmas.TestCompare

/-!
# `jam_pvm::alu::div_s_64`, compiled: the ARM64 code equals the Aeneas function

The compiled code (`Code/DivS64.lean`, 10 words, a leaf with no stack frame):

```
 0: cbz   x1, 0x20                 ; b = 0 → 0x20
 4: mov   x8, x0
 8: cmn   x1, #1                   ; Z := (b = -1)
 c: mov   x0, #INT64_MIN
10: ccmp  x8, x0, #0, eq           ; Z := (b = -1) ∧ (a = INT64_MIN)
14: b.eq  0x1c                     ; overflow case: return a (x0 = INT64_MIN = a)
18: sdiv  x0, x8, x1
1c: ret
20: mov   x0, #-1                  ; b = 0: return u64::MAX
24: ret
```

`div_s_64_binary`: for every `a`, `b`, the run returns `x0 = v` where the Aeneas function returns
`ok v`. The Aeneas function never fails (the Rust guards both `/` panics), so there is no panic
block. The proof uses LNSym's CCMP semantics added in the fork (`lnsym-patch/`).
-/

namespace BinarySpike.DivS64

open BitVec Aeneas Aeneas.Std jam_pvm

/-! ## The instructions' semantics -/

section sem
variable (s : ArmState)

theorem ex_0 : exec_inst i_0 s =
    w StateField.PC (if r (StateField.GPR 1#5) s = 0#64 then r StateField.PC s + 32#64
      else r StateField.PC s + 4#64) s := by
  simp [i_0, exec_inst, state_simp_rules]

theorem ex_4 : exec_inst i_4 s =
    w (StateField.GPR 8#5) (r (StateField.GPR 0#5) s) (w StateField.PC (r StateField.PC s + 4#64) s) := by
  simp [i_4, exec_inst, state_simp_rules]

theorem ex_8 : exec_inst i_8 s =
    w (StateField.FLAG PFlag.V) (AddWithCarry (r (StateField.GPR 1#5) s) 1#64 0#1).snd.v
      (w (StateField.FLAG PFlag.C) (AddWithCarry (r (StateField.GPR 1#5) s) 1#64 0#1).snd.c
        (w (StateField.FLAG PFlag.Z) (AddWithCarry (r (StateField.GPR 1#5) s) 1#64 0#1).snd.z
          (w (StateField.FLAG PFlag.N) (AddWithCarry (r (StateField.GPR 1#5) s) 1#64 0#1).snd.n
            (w StateField.PC (r StateField.PC s + 4#64) s)))) := by
  simp [i_8, exec_inst, state_simp_rules]

theorem ex_c : exec_inst i_c s =
    w StateField.PC (r StateField.PC s + 4#64) (w (StateField.GPR 0#5) (BitVec.intMin 64) s) := by
  simp [i_c, exec_inst, state_simp_rules]
  rfl

/-- The flags `ccmp x8, x0, #0, eq` sets. -/
def ccmpFlags (s : ArmState) : PState :=
  if r (StateField.FLAG PFlag.Z) s = 1#1 then
    (AddWithCarry (r (StateField.GPR 8#5) s) (~~~r (StateField.GPR 0#5) s) 1#1).snd
  else make_pstate 0#1 0#1 0#1 0#1

theorem ex_10 : exec_inst i_10 s =
    write_pstate (ccmpFlags s) (write_pc (read_pc s + 4#64) s) := by
  rw [i_10, PVMLemmas.exec_conditional_compare _ _ rfl rfl rfl]
  congr 1
  by_cases hz : r (StateField.FLAG PFlag.Z) s = 1#1
  · rw [PVMLemmas.ccmp_flags_holds _ _ rfl rfl rfl (by simp [ConditionHolds, read_flag, hz])]
    simp [ccmpFlags, hz, read_gpr_zr, read_gpr]
  · rw [PVMLemmas.ccmp_flags_fails _ _ (by simp [ConditionHolds, read_flag, hz])]
    simp [ccmpFlags, hz]

theorem ex_14 : exec_inst i_14 s =
    if r (StateField.FLAG PFlag.Z) s = 1#1 then w StateField.PC (r StateField.PC s + 8#64) s
    else w StateField.PC (r StateField.PC s + 4#64) s := by
  simp [i_14, exec_inst, state_simp_rules, BitVec.lsb]
  by_cases h : r (StateField.FLAG PFlag.Z) s = 1#1 <;> simp [h]

theorem ex_18 : exec_inst i_18 s =
    w StateField.PC (r StateField.PC s + 4#64)
      (w (StateField.GPR 0#5) ((r (StateField.GPR 8#5) s).sdiv (r (StateField.GPR 1#5) s)) s) := by
  simp [i_18, exec_inst, state_simp_rules]

theorem ex_1c : exec_inst i_1c s = w StateField.PC (r (StateField.GPR 30#5) s) s := by
  simp [i_1c, exec_inst, state_simp_rules]

theorem ex_20 : exec_inst i_20 s =
    w StateField.PC (r StateField.PC s + 4#64) (w (StateField.GPR 0#5) (BitVec.allOnes 64) s) := by
  simp [i_20, exec_inst, state_simp_rules]
  rfl

theorem ex_24 : exec_inst i_24 s = w StateField.PC (r (StateField.GPR 30#5) s) s := by
  simp [i_24, exec_inst, state_simp_rules]

end sem

/-! ## The Aeneas side -/

theorem shl63 : (1#u64 <<< 63#i32 : Result U64) = Result.ok ⟨BitVec.intMin 64⟩ := by
  rfl

theorem s64_ok (a : U64) : alu.s64 a = Result.ok (UScalar.hcast .I64 a) := rfl

theorem hcast_i64_bv (a : U64) : (UScalar.hcast .I64 a).bv = a.bv := by
  show BitVec.zeroExtend 64 a.bv = a.bv
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_eq]

/-- The `sdiv` path of the Aeneas function, when neither panic of `/` applies. -/
theorem sdiv_path (a b : U64) (hb : b.bv ≠ 0#64) (hno : ¬ (a.bv = BitVec.intMin 64 ∧ b.bv = -1#64)) :
    (do
      let i1 ← alu.s64 a
      let i2 ← alu.s64 b
      let i3 ← i1 / i2
      Result.ok (IScalar.hcast .U64 i3)) = Result.ok ⟨a.bv.sdiv b.bv⟩ := by
  simp only [s64_ok, bind_tc_eq, bind_ok]
  show Aeneas.Std.bind (IScalar.div _ _) _ = _
  unfold IScalar.div
  have hva : (UScalar.hcast .I64 a).val = a.bv.toInt := by
    show (UScalar.hcast .I64 a).bv.toInt = _; rw [hcast_i64_bv]
  have hvb : (UScalar.hcast .I64 b).val = b.bv.toInt := by
    show (UScalar.hcast .I64 b).bv.toInt = _; rw [hcast_i64_bv]
  have h0 : b.bv.toInt ≠ 0 := fun h => hb (BitVec.toInt_inj.mp (by rw [h]; rfl))
  have hov : ¬ (a.bv.toInt = IScalar.min .I64 ∧ b.bv.toInt = -1) := by
    rintro ⟨h1, h2⟩
    apply hno
    exact ⟨BitVec.toInt_inj.mp (by rw [h1, IScalar.min_def]; simp [BitVec.toInt_intMin, IScalarTy.numBits]),
      BitVec.toInt_inj.mp (by rw [h2]; rfl)⟩
  simp only [hva, hvb, hcast_i64_bv]
  rw [if_pos (by simpa using h0), if_pos (by simpa using hov)]
  simp only [bind_tc_eq, bind_ok]
  congr 1
  simp only [IScalar.hcast]
  congr 1
  simp [IScalarTy.numBits, UScalarTy.numBits]

theorem max_bv : core.num.U64.MAX.bv = -1#64 := rfl

theorem u64_eq_iff (x y : U64) : x = y ↔ x.bv = y.bv := by
  cases x; cases y; simp

theorem adds1_z (v : BitVec 64) :
    (AddWithCarry v 1#64 0#1).snd.z = if v = -1#64 then 1#1 else 0#1 := by
  simp only [AddWithCarry, make_pstate, BitVec.zeroExtend_eq_setWidth]
  by_cases h : v = -1#64
  · subst h; decide
  · rw [if_neg h, if_neg]
    intro e; apply h
    have := congrArg BitVec.toNat e
    simp [BitVec.toNat_setWidth, BitVec.toNat_add] at this
    apply BitVec.eq_of_toNat_eq; have := v.isLt; simp; omega

/-! ## The whole function -/

/-- How the result sits in registers: `X0` holds the `u64`. -/
def res (s : ArmState) (v : U64) : Prop := read_gpr 64 0#5 s = v.bv

/-- Reads through writes, for step side conditions. -/
macro "sfacts" : tactic => `(tactic| (
  simp (disch := simp) only [read_err, read_pc, r_of_w_different, r_of_w_same, fetch_inst_of_w,
    BitVec.add_assoc, BitVec.reduceAdd, BitVec.reduceMul, Nat.reduceMul, BitVec.ofNat_eq_ofNat,
    write_pstate, write_pc, BitVec.add_zero] <;> (try assumption) <;> (try rfl)))

set_option hygiene false in
macro "xstep " k:num d:ident x:ident : tactic => `(tactic| (
  apply Reaches.step
  rw [stepi_at hc $k (by decide) (by sfacts) (by sfacts) (by sfacts) $d, $x:term]
  try simp (disch := simp) only [r_of_w_same, r_of_w_different, BitVec.add_assoc,
    BitVec.reduceAdd, w_of_w_shadow, write_pstate, write_pc, read_pc]))

/-- The leaf return of a state built from `s` by writes to `X0`, `X8`, the flags and the pc. -/
theorem ret_leaf {s s' : ArmState} (herr : read_err s' = StateError.None)
    (hpc : read_pc s' = read_gpr 64 30#5 s)
    (hgpr : ∀ k : BitVec 5, k ≠ 0#5 → k ≠ 8#5 → read_gpr 64 k s' = read_gpr 64 k s)
    (hcode : ∀ a, fetch_inst a s' = fetch_inst a s) (hmem : ∀ a, read_mem a s' = read_mem a s) :
    Returns s s' 0 :=
  Returns.leaf herr hpc (fun k hk => hgpr k (by intro e; subst e; simp at hk)
    (by intro e; subst e; simp at hk)) hcode hmem

/-- **`div_s_64`, compiled.** From an AAPCS64 entry state with `a` in `x0` and `b` in `x1`, the
    run reaches an AAPCS64 (leaf) return with `x0 = v`, where the Aeneas `alu.div_s_64 a b`
    returns `ok v`. -/
theorem div_s_64_binary (e : BitVec 64) (s : ArmState) (a b : U64)
    (hc : WordsAt s e words) (herr : read_err s = StateError.None) (hpc : read_pc s = e)
    (hx0 : read_gpr 64 0#5 s = a.bv) (hx1 : read_gpr 64 1#5 s = b.bv) :
    Reaches s (Outcome s 0 e [] res (alu.div_s_64 a b)) := by
  simp only [read_gpr, BitVec.setWidth_eq] at hx0 hx1
  have hpc' : r StateField.PC s = e := hpc
  have herr' : r StateField.ERR s = StateError.None := herr
  rw [alu.div_s_64]
  -- 0x0: cbz x1, 0x20
  xstep 0 dec_0 ex_0
  simp only [hx1, hpc']
  by_cases hb : b.bv = 0#64
  · -- b = 0: `mov x0, #-1 ; ret`
    have hb' : b = 0#u64 := by cases b; simp_all; rfl
    simp only [hb, ↓reduceIte]
    simp only [hb', ↓reduceIte]
    xstep 8 dec_20 ex_20
    xstep 9 dec_24 ex_24
    apply Reaches.here
    refine Or.inl ⟨_, rfl, ret_leaf (by sfacts) (by sfacts) (fun k h0 h8 => ?_) (fun a => by sfacts)
      (fun a => by simp only [read_mem_of_w]), by simp only [res, read_gpr, BitVec.setWidth_eq]; sfacts⟩
    simp (disch := simp [h0, h8]) only [read_gpr, r_of_w_different]
  have hb'' : ¬ b = 0#u64 := by rw [u64_eq_iff]; exact hb
  simp only [hb, hb'', ↓reduceIte, shl63, bind_tc_eq, bind_ok]
  -- 0x4 mov x8, x0 ; 0x8 cmn x1, #1 ; 0xc mov x0, #INT64_MIN ; 0x10 ccmp ; 0x14 b.eq
  xstep 1 dec_4 ex_4
  xstep 2 dec_8 ex_8
  xstep 3 dec_c ex_c
  xstep 4 dec_10 ex_10
  xstep 5 dec_14 ex_14
  simp (disch := simp) only [ccmpFlags, r_of_w_same, r_of_w_different, hx0, hx1, adds1_z,
    PVMLemmas.cmp_z]
  have hgpr : ∀ (S : ArmState), (∀ k : BitVec 5, k ≠ 0#5 → k ≠ 8#5 →
      read_gpr 64 k S = read_gpr 64 k s) → ∀ k : BitVec 5, k ≠ 0#5 → k ≠ 8#5 →
      read_gpr 64 k S = read_gpr 64 k s := fun _ h => h
  by_cases hov : a.bv = BitVec.intMin 64 ∧ b.bv = -1#64
  · -- INT64_MIN / -1: return `a`
    obtain ⟨ha, hb1⟩ := hov
    have hai : a = ⟨BitVec.intMin 64⟩ := by rw [u64_eq_iff]; exact ha
    have hbm : b = core.num.U64.MAX := by rw [u64_eq_iff, max_bv]; exact hb1
    rw [if_pos hai, if_pos hbm]
    simp only [hb1, ha, ↓reduceIte, PVMLemmas.cmp_z]
    xstep 7 dec_1c ex_1c
    apply Reaches.here
    refine Or.inl ⟨_, rfl, ret_leaf (by sfacts) (by sfacts) (fun k h0 h8 => ?_) (fun a => by sfacts)
      (fun a => by simp only [read_mem_of_w]), by
        simp only [res, read_gpr, BitVec.setWidth_eq]; sfacts; exact ha.symm⟩
    simp (disch := simp [h0, h8]) only [read_gpr, r_of_w_different]
  · -- the `sdiv` path
    have hz : (if (if b.bv = -1#64 then (1#1 : BitVec 1) else 0#1) = 1#1 then
        (AddWithCarry a.bv (~~~BitVec.intMin 64) 1#1).2 else make_pstate 0#1 0#1 0#1 0#1).z = 0#1 := by
      by_cases x : b.bv = -1#64
      · have y : ¬ a.bv = BitVec.intMin 64 := fun y => hov ⟨y, x⟩
        simp [x, PVMLemmas.cmp_z, y]
      · simp only [x, ↓reduceIte, show ¬ (0#1 : BitVec 1) = 1#1 by decide]; rfl
    by_cases hai : a = ⟨BitVec.intMin 64⟩
    · have hbm : ¬ b = core.num.U64.MAX := by
        rw [u64_eq_iff, max_bv]; intro h; apply hov; rw [u64_eq_iff] at hai; exact ⟨hai, h⟩
      rw [if_pos hai, if_neg hbm, sdiv_path a b hb hov]
      simp only [hz, show ¬ (0#1 : BitVec 1) = 1#1 by decide, ↓reduceIte]
      xstep 6 dec_18 ex_18
      xstep 7 dec_1c ex_1c
      apply Reaches.here
      refine Or.inl ⟨_, rfl, ret_leaf (by sfacts) (by sfacts) (fun k h0 h8 => ?_) (fun a => by sfacts)
        (fun a => by simp only [read_mem_of_w]), ?_⟩
      · simp (disch := simp [h0, h8]) only [read_gpr, r_of_w_different]
      · simp only [res, read_gpr, BitVec.setWidth_eq]; sfacts; rw [hx1]
    · rw [if_neg hai, sdiv_path a b hb hov]
      simp only [hz, show ¬ (0#1 : BitVec 1) = 1#1 by decide, ↓reduceIte]
      xstep 6 dec_18 ex_18
      xstep 7 dec_1c ex_1c
      apply Reaches.here
      refine Or.inl ⟨_, rfl, ret_leaf (by sfacts) (by sfacts) (fun k h0 h8 => ?_) (fun a => by sfacts)
        (fun a => by simp only [read_mem_of_w]), ?_⟩
      · simp (disch := simp [h0, h8]) only [read_gpr, r_of_w_different]
      · simp only [res, read_gpr, BitVec.setWidth_eq]; sfacts; rw [hx1]

end BinarySpike.DivS64
