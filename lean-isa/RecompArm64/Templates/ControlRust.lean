import RecompArm64.Templates.ControlOK
import RecompArm64.Templates.AluRust

/-!
# The Rust control templates emit the proved template (`control_templateOKOn`)

The Aeneas translation of `crates/jam-recomp-arm64/src/templates/control.rs` is related to the
assembly-level template `emitControl` of `Templates/Control.lean`:

* the helper specs (`b_to_ln` … `emit_djump_ln`): each Rust helper emits instructions that are
  well formed and decode (`lnsymOf`) to the matching Lean instructions (`Out`);
* `emit_ln`: for every control row, `templates.control.emit ins cx` returns instructions decoding
  to `ctlOff ins cx`, the template written over the emitter's code offsets;
* `ctlOff_eq`: on the context the backend builds (`ctxOf c`), `ctlOff` is `emitControl`
  (absolute addresses enter only through differences, and `ctxOf` subtracts `codeBase`);
* `control_templateOKOn`: with `controlTemplateOK` and the encoder theorem, the ARM64 backend
  meets `TemplateOK` on the control rows, given the stub contracts and stub alignment.
-/

namespace Recomp.Arm64.ControlRust

open Aeneas Aeneas.Std Result WP jam_recomp_arm64 Refines.JamRecompArm64 Recomp.Arm64.Control
open Recomp.Arm64
open Recomp.Arm64.AluRust (lnsymOpt)

def Out (v w : alloc.vec.Vec encode.Inst) (xs : List ArmInst) : Prop :=
  w.val.map lnsymOpt = v.val.map lnsymOpt ++ xs.map some

theorem out_push {v w : alloc.vec.Vec encode.Inst} {x : encode.Inst} {a : ArmInst}
    (hw : w.val = v.val ++ [x]) (hx : lnsymOpt x = some a) : Out v w [a] := by
  simp [Out, hw, hx]

theorem out_trans {u v w : alloc.vec.Vec encode.Inst} {xs ys : List ArmInst}
    (h1 : Out u v xs) (h2 : Out v w ys) : Out u w (xs ++ ys) := by
  simp only [Out] at *; rw [h2, h1]; simp

theorem u16_half (x : Std.U64) (k : Nat) (y z : Std.U64) (hy : y.bv = x.bv >>> k)
    (hz : z.val = (y &&& 65535#u64).val) :
    (UScalar.cast .U16 z).bv = x.bv.extractLsb' k 16 := by
  apply BitVec.eq_of_toNat_eq
  have := UScalar.cast_val_eq .U16 z
  simp only [UScalar.val] at this
  simp only [UScalar.val] at hz
  rw [this, hz]
  simp only [UScalar.bv_and, BitVec.toNat_and, hy, BitVec.toNat_ushiftRight]
  rw [show (65535#u64).bv.toNat = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  simp [UScalarTy.numBits]

@[step] theorem mov_const_ln (v : alloc.vec.Vec encode.Inst) (rd : encode.Gpr) (x : Std.U64)
    (h : v.length + 4 ≤ Usize.max) :
    templates.control.mov_const v rd x ⦃ w => w.length = v.length + 4 ∧
      Out v w (movConst (Refines.JamRecompArm64.Encode.regBv rd) x.bv) ⦄ := by
  unfold templates.control.mov_const templates.control.mov_wide
  step* <;> try (simp_all [alloc.vec.Vec.length]; omega)
  refine ⟨by simp_all [alloc.vec.Vec.length], ?_⟩
  simp only [Out, movConst, *, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
    List.cons_append, List.nil_append]
  have e0 := u16_half x 0 x i (by simp) i_post
  have e1 := u16_half x 16 i3 i4 i3_post1 i4_post
  have e2 := u16_half x 32 i7 i8 i7_post1 i8_post
  have e3 := u16_half x 48 i11 i12 i11_post1 i12_post
  simp [lnsymOpt, encode.Inst.WF, RecompArm64.Encode.lnsymOf, movz, movk,
    Refines.JamRecompArm64.Encode.movBv, Refines.JamRecompArm64.Encode.hwBv,
    Refines.JamRecompArm64.Encode.sfBv]
  exact ⟨by simpa using e0, by simpa using e1, by simpa using e2, by simpa using e3⟩

theorem imm19_new_some (v : Std.U32) (h : v.val < 2 ^ 19) : encode.Imm19.new v = ok (some v) := by
  obtain ⟨r, hr, hi⟩ := Refines.JamRecompArm64.Encode.Imm19_new_spec v
  rw [hr]; congr 1
  cases r with
  | none => exact absurd ((hi v).2 ⟨h, rfl⟩) (by simp)
  | some i => obtain ⟨-, e⟩ := (hi i).1 rfl; congr 1; exact UScalar.eq_of_val_eq e

@[step] theorem bcond_words_ln (c : encode.Cond) (w : Std.U64) :
    templates.control.bcond_words c w ⦃ x =>
      lnsymOpt x = some (bCond (Refines.JamRecompArm64.Encode.condBv c) (w.bv.setWidth 19)) ⦄ := by
  have hc : (UScalar.cast .U32 (w &&& 524287#u64)).val = w.val % 2 ^ 19 := by
    have := UScalar.cast_val_eq .U32 (w &&& 524287#u64)
    simp only [UScalar.val] at this ⊢
    rw [this]
    simp only [UScalar.bv_and, BitVec.toNat_and]
    rw [show (524287#u64).bv.toNat = 2 ^ 19 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    simp [UScalarTy.numBits]; omega
  have hlt : (UScalar.cast .U32 (w &&& 524287#u64)).val < 2 ^ 19 := by rw [hc]; omega
  unfold templates.control.bcond_words
  simp only [lift, bind_ok, imm19_new_some _ hlt, spec_ok]
  simp only [lnsymOpt, encode.Inst.WF, hlt, _root_.dite_true, RecompArm64.Encode.lnsymOf, bCond,
    Option.some.injEq]
  congr 3
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNatLT, hc, BitVec.toNat_setWidth]; rfl

theorem shr_eq (x : Std.U64) (k : Std.I32) (h0 : 0 ≤ k.val) (h1 : k.val < 64) :
    ∃ y : Std.U64, x >>> k = ok y ∧ y.bv = x.bv >>> k.toNat := by
  obtain ⟨y, hy, -, h⟩ := Alu.spec_eq_ok' (U64.ShiftRight_IScalar_spec x k h0 h1); exact ⟨y, hy, h⟩

@[step] theorem bcond_to_ln (c : encode.Cond) (f t : Std.U64) :
    templates.control.bcond_to c f t ⦃ x =>
      lnsymOpt x = some (bCond (Refines.JamRecompArm64.Encode.condBv c) (condField (t.bv - f.bv))) ⦄ := by
  obtain ⟨y, hy, hyv⟩ := shr_eq (core.num.U64.wrapping_sub t f) 2#i32 (by decide) (by decide)
  unfold templates.control.bcond_to
  simp only [lift, bind_ok, hy]
  apply spec_mono (bcond_words_ln c y)
  intro x hx; rw [hx]; congr 3
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, hyv, core.num.U64.wrapping_sub_bv_eq, condField,
    BitVec.extractLsb'_toNat, BitVec.toNat_ushiftRight]
  rfl

@[step] theorem orr_shift_ln (s : encode.Shift) (rd rm : encode.Gpr) (sh : Std.U8) (h : sh.val < 64) :
    templates.control.orr_shift s rd rm sh ⦃ x => lnsymOpt x = some (orrShift
      (Refines.JamRecompArm64.Encode.shiftBv s) (Refines.JamRecompArm64.Encode.regBv rd)
      (Refines.JamRecompArm64.Encode.regBv rm) (sh.bv.setWidth 6)) ⦄ := by
  unfold templates.control.orr_shift
  rw [Refines.JamRecompArm64.Encode.Imm6_lit_spec sh h]
  simp only [bind_ok, spec_ok, lnsymOpt, encode.Inst.WF]
  rw [dif_pos (show sh.val < 2 ^ 6 from h)]
  simp only [RecompArm64.Encode.lnsymOf, orrShift, Option.some.injEq]
  congr 3
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth]; omega

theorem imm26_new_some (v : Std.U32) (h : v.val < 2 ^ 26) : encode.Imm26.new v = ok (some v) := by
  obtain ⟨r, hr, hi⟩ := Refines.JamRecompArm64.Encode.Imm26_new_spec v
  rw [hr]; congr 1
  cases r with
  | none => exact absurd ((hi v).2 ⟨h, rfl⟩) (by simp)
  | some i => obtain ⟨-, e⟩ := (hi i).1 rfl; congr 1; exact UScalar.eq_of_val_eq e


theorem b_to_eq (f t : Std.U64) :
    ∃ (i : Std.U32) (h : i.val < 2 ^ 26), templates.control.b_to f t = ok (.B false i) ∧
      BitVec.ofNatLT i.val h = bField (t.bv - f.bv) := by
  obtain ⟨y, hy, hyv⟩ := shr_eq (core.num.U64.wrapping_sub t f) 2#i32 (by decide) (by decide)
  have hc : (UScalar.cast .U32 (y &&& 67108863#u64)).val = (t.bv - f.bv).toNat / 4 % 2 ^ 26 := by
    have := UScalar.cast_val_eq .U32 (y &&& 67108863#u64)
    simp only [UScalar.val] at this hyv ⊢
    rw [this]
    simp only [UScalar.bv_and, BitVec.toNat_and, hyv, core.num.U64.wrapping_sub_bv_eq,
      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, UScalarTy.numBits]
    rw [show (67108863#u64).bv.toNat = 2 ^ 26 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      show I32.toNat 2#i32 = 2 from rfl]
    omega
  have hlt : (UScalar.cast .U32 (y &&& 67108863#u64)).val < 2 ^ 26 := by rw [hc]; omega
  refine ⟨_, hlt, ?_, ?_⟩
  · unfold templates.control.b_to
    simp only [lift, bind_ok, hy, imm26_new_some _ hlt]
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNatLT, hc, bField, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

@[step] theorem b_to_ln (f t : Std.U64) :
    templates.control.b_to f t ⦃ x => lnsymOpt x = some (bImm (bField (t.bv - f.bv))) ⦄ := by
  obtain ⟨i, hi, he, hf⟩ := b_to_eq f t
  rw [he]
  simp only [spec_ok, lnsymOpt, encode.Inst.WF]
  rw [dif_pos hi]
  simp only [RecompArm64.Encode.lnsymOf, bImm, Option.some.injEq, hf]
  rfl

@[simp] theorem jumpTo_length (near : Bool) (a b : BitVec 64) :
    (jumpTo near a b).length = if near then 1 else 7 := by
  cases near <;> rfl

@[simp] theorem branch2_length (near : Bool) (h : BitVec 64) (c : BitVec 4) (a b : BitVec 64) :
    (branch2 near h c a b).length = if near then 2 else 15 := by
  cases near <;> rfl

@[step] theorem jump_to_ln (v : alloc.vec.Vec encode.Inst) (near : Bool) (f t : Std.U64)
    (h : v.length + 7 ≤ Usize.max) :
    templates.control.jump_to v near f t ⦃ w => w.length = v.length + (jumpTo near 0 0).length ∧
      Out v w (jumpTo near f.bv t.bv) ⦄ := by
  unfold templates.control.jump_to
  split
  · step* <;> try (simp_all [alloc.vec.Vec.length]; omega)
    subst near
    exact ⟨by simp [alloc.vec.Vec.length, w_post, jumpTo], by simp [Out, w_post, i_post, jumpTo]⟩
  · obtain ⟨a, c0, c1, c2, c3, ha, hv, e0, e1, e2, e3⟩ := Refines.JamRecompArm64.Encode.jump_far_spec f t
    simp only [ha, bind_ok]
    step* <;> try (simp_all [alloc.vec.Vec.length]; omega)
    simp only [Bool.not_eq_true] at *
    subst near
    simp only [hv, List.getElem_cons_zero, List.getElem_cons_succ] at *
    refine ⟨by simp [alloc.vec.Vec.length, *, jumpTo, jumpFar, movConst], ?_⟩
    simp [Out, *, jumpTo, jumpFar, movConst, lnsymOpt, encode.Inst.WF, RecompArm64.Encode.lnsymOf,
      adr0, addReg, brReg, movz, movk, Refines.JamRecompArm64.Encode.movBv,
      Refines.JamRecompArm64.Encode.hwBv, Refines.JamRecompArm64.Encode.sfBv,
      Refines.JamRecompArm64.Encode.bitBv, Refines.JamRecompArm64.Encode.brBv,
      Refines.JamRecompArm64.Encode.addShiftBv, X]
    exact ⟨rfl, rfl, rfl⟩

@[step] theorem neg_cond_ln (c : encode.Cond) : templates.control.neg_cond c ⦃ c' =>
    Refines.JamRecompArm64.Encode.condBv c' = negCond (Refines.JamRecompArm64.Encode.condBv c) ⦄ := by
  unfold templates.control.neg_cond; cases c <;> simp <;> rfl

@[step] theorem branch2_ln (v : alloc.vec.Vec encode.Inst) (near : Bool) (f : Std.U64)
    (c : encode.Cond) (t e : Std.U64) (h : v.length + 15 ≤ Usize.max) :
    templates.control.branch2 v near f c t e ⦃ w =>
      w.length = v.length + (branch2 near 0 0 0 0).length ∧
      Out v w (branch2 near f.bv (Refines.JamRecompArm64.Encode.condBv c) t.bv e.bv) ⦄ := by
  unfold templates.control.branch2
  split
  · rename_i hn; subst hn
    step* <;> try (simp_all [alloc.vec.Vec.length]; omega)
    refine ⟨by simp [alloc.vec.Vec.length, *, branch2], ?_⟩
    simp [Out, *, branch2, core.num.U64.wrapping_add_bv_eq]
  · rename_i hn; simp only [Bool.not_eq_true] at hn; subst hn
    unfold templates.control.jump_len
    simp only [lift, bind_ok, Bool.false_eq_true, ite_false]
    have hc7 : (UScalar.cast UScalarTy.U64 7#usize).val = 7 := by
      have := UScalar.cast_val_eq .U64 (7#usize); simp only [UScalar.val] at this ⊢; rw [this]
      rcases System.Platform.numBits_eq with h | h <;> simp [h]
    step*
    · simp only [alloc.vec.Vec.length] at h ⊢; simp only [v1_post, List.length_append]; simp; omega
    · simp only [alloc.vec.Vec.length] at h v2_post ⊢
      simp only [v2_post, v1_post, List.length_append, jumpTo_length]; simp; omega
    have h1 : i1.bv = 8#64 := by
      apply BitVec.eq_of_toNat_eq
      have : i1.val = 8 := by rw [i1_post, hc7]
      exact this
    have h5 : i5.bv = 32#64 := by
      apply BitVec.eq_of_toNat_eq
      have : i5.val = 32 := by rw [i5_post, i4_post, hc7]
      exact this
    refine ⟨by simp_all [alloc.vec.Vec.length], ?_⟩
    have := out_trans (out_trans (out_push v1_post i2_post) v2_post1) w_post1
    simp only [core.num.U64.wrapping_add_bv_eq, h1, h5, c_post, jumpTo, Bool.false_eq_true,
      ite_false] at this
    simpa [branch2, jumpTo] using this

/-- Evaluating the encoder-to-LNSym bridge on the template's instruction forms. -/
macro "ln_simp" : tactic => `(tactic| simp [lnsymOpt, encode.Inst.WF, RecompArm64.Encode.lnsymOf,
  Refines.JamRecompArm64.Encode.Imm6_zero_val, Refines.JamRecompArm64.Encode.sfBv,
  Refines.JamRecompArm64.Encode.bitBv, Refines.JamRecompArm64.Encode.addShiftBv,
  Refines.JamRecompArm64.Encode.shiftBv, Refines.JamRecompArm64.Encode.logicBv,
  Refines.JamRecompArm64.Encode.condBv, Refines.JamRecompArm64.Encode.movBv,
  Refines.JamRecompArm64.Encode.hwBv, Refines.JamRecompArm64.Encode.brBv,
  Refines.JamRecompArm64.Encode.sizeBv, Refines.JamRecompArm64.Encode.ldstBv,
  Refines.JamRecompArm64.Encode.extendBv,
  Refines.JamRecompArm64.Encode.regBv,
  movz, movk, addReg, addRegW, cmpReg, subImm, orrShift, ldrXReg, brReg, bCond, X, djumpBaseReg])

theorem ldr_ln : lnsymOpt (.LdStReg .X .Ldr .X14 .Lsl false .X22 .X16) =
    some (ldrXReg (X 16) djumpBaseReg (X 14)) := by
  ln_simp

theorem ofNat_val64 (x : Std.U64) : BitVec.ofNat 64 x.val = x.bv := by
  apply BitVec.eq_of_toNat_eq
  show (BitVec.ofNat 64 x.bv.toNat).toNat = x.bv.toNat
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt x.bv.isLt

theorem cast64 (n : Std.Usize) (hn : n.val < 2 ^ 32) : (UScalar.cast UScalarTy.U64 n).val = n.val := by
  have := UScalar.cast_val_eq .U64 n; simp only [UScalar.val] at this hn ⊢; rw [this]
  simp only [UScalarTy.numBits]; omega

set_option hygiene false in
/-- Closes one case of `emit_djump_ln`: `H` is the head length, the rest the offsets. -/
macro "dj_finish" H:term:max n22:term:max n27:term:max n33:term:max n35:term:max : tactic => `(tactic| (
    have hl : v4.len.val = $H := by simp [alloc.vec.Vec.len, alloc.vec.Vec.length, *]
    have h17 := cast64 17#usize (by decide)
    have h7 := cast64 7#usize (by decide)
    have h1 := cast64 1#usize (by decide)
    have h4 := cast64 v4.len (by rw [hl]; decide)
    have e16 : i16.bv = 15#64 := by
      apply BitVec.eq_of_toNat_eq; show i16.val = 15; scalar_tac
    have e22 : i22.bv = BitVec.ofNat 64 $n22 := by
      apply BitVec.eq_of_toNat_eq; show i22.val = _; simp only [BitVec.toNat_ofNat]; scalar_tac
    have e27 : i27.bv = BitVec.ofNat 64 $n27 := by
      apply BitVec.eq_of_toNat_eq; show i27.val = _; simp only [BitVec.toNat_ofNat]; scalar_tac
    have e33 : i33.bv = BitVec.ofNat 64 $n33 := by
      apply BitVec.eq_of_toNat_eq; show i33.val = _; simp only [BitVec.toNat_ofNat]; scalar_tac
    have e35 : i35.bv = BitVec.ofNat 64 $n35 := by
      apply BitVec.eq_of_toNat_eq; show i35.val = _; simp only [BitVec.toNat_ofNat]; scalar_tac
    have y0 := u16_half y 0 y (y &&& 65535#u64) (by simp) rfl
    have y1 := u16_half y 16 i3 (i3 &&& 65535#u64) i3_post1 rfl
    simp only [Out] at *
    simp only [w_post1, v22_post1, v21_post, v20_post, v19_post, v18_post, v17_post, v16_post, v15_post,
      v14_post, v13_post1, v12_post, v11_post, v10_post, v9_post, v8_post, v7_post, v6_post, v5_post,
      List.map_append]
    first
      | simp only [v4_post1, v3_post, v2_post, v1_post, List.map_append]
      | simp only [v4_post, v2_post, v1_post, List.map_append]
    simp only [List.map_append, List.map_cons, List.map_nil, i17_post, i18_post, i23_post, i28_post,
      i29_post, e16, e22, e27, e33, e35, core.num.U64.wrapping_add_bv_eq, ofNat_val64]
    simp [djumpCode, djTail, jumpTo, jumpFar, movConst, ldr_ln]
    ln_simp
    simp only [BitVec.add_assoc, BitVec.reduceAdd, and_true]
    try exact ⟨by simpa using y0, by simpa using y1⟩))

set_option maxHeartbeats 4000000 in
theorem emit_djump_ln (cx : module.EmitCtx) (r : encode.Gpr) (y : Std.U64) (pre : Bool)
    (a : encode.Gpr) (x : Std.U64) :
    templates.control.emit_djump (alloc.vec.Vec.new encode.Inst) cx r y pre a x ⦃ w =>
      Out (alloc.vec.Vec.new encode.Inst) w (djumpCode cx.near cx.stubs.panic.bv cx.stubs.exit.bv
        cx.at.bv cx.djump_len.val (Refines.JamRecompArm64.Encode.regBv r) y.bv
        (if pre then movConst (Refines.JamRecompArm64.Encode.regBv a) x.bv else [])) ⦄ := by
  unfold templates.control.emit_djump templates.control.mov_wide templates.control.cmp
    templates.control.add_sub_reg templates.control.jump_len templates.control.DJUMP_BODY
  have hI : encode.Imm12.lit 1#u16 = ok 1#u16 :=
    Refines.JamRecompArm64.Encode.Imm12_lit_spec _ (by decide)
  cases pre <;> cases hn : cx.near <;>
    simp only [hn, lift, bind_ok, Bool.false_eq_true, ite_false, ite_true, hI] <;>
    step* <;> try (simp_all [alloc.vec.Vec.length, alloc.vec.Vec.len]; scalar_tac)
  · dj_finish 3 21 14 92 120
  · dj_finish 3 15 8 92 96
  · dj_finish 7 21 14 108 136
  · dj_finish 7 15 8 108 112

/-! ## The whole template, over code offsets -/

@[step] theorem reg_ln (r : jam_pvm.instr.Reg) :
    templates.control.reg r ⦃ g => g = Recomp.Arm64.AluRust.gprOf r ⦄ := by
  cases r <;> simp [templates.control.reg, Recomp.Arm64.AluRust.gprOf]

@[step] theorem imm_cond_ln (o : jam_pvm.instr.RegImmOffsetOp) : templates.control.imm_cond o ⦃ c =>
    Refines.JamRecompArm64.Encode.condBv c = immCond (Bridge.Pvm.RegImmOffsetOp.toLean o) ⦄ := by
  cases o <;> simp [templates.control.imm_cond] <;> rfl

@[step] theorem reg_cond_ln (o : jam_pvm.instr.TwoRegOffsetOp) : templates.control.reg_cond o ⦃ c =>
    Refines.JamRecompArm64.Encode.condBv c = regCond (Bridge.Pvm.TwoRegOffsetOp.toLean o) ⦄ := by
  cases o <;> simp [templates.control.reg_cond] <;> rfl

@[step] theorem else_arm_ln (cx : module.EmitCtx) : templates.control.else_arm cx ⦃ e =>
    e = if cx.target = cx.stubs.panic then cx.stubs.panic else cx.cont ⦄ := by
  unfold templates.control.else_arm; split <;> simp_all

/-- `emitControl` over the emitter's offsets: the template the Rust emits for `ins` in `cx`. -/
def ctlOff (ins : jam_pvm.instr.Instr) (cx : module.EmitCtx) : List ArmInst :=
  let near := cx.near
  let here := cx.at.bv
  let p := cx.stubs.panic.bv
  let e := cx.stubs.exit.bv
  let tg := cx.target.bv
  let els := (if cx.target = cx.stubs.panic then cx.stubs.panic else cx.cont).bv
  match ins with
  | .NoArgs .Trap => jumpTo near here p
  | .NoArgs .Fallthrough => jumpTo near here tg
  | .NoArgs .Unlikely => [movz (X 13) 0 0#16]
  | .OneImm _ x => movConst (X 14) x.bv ++ [movz (X 13) 0 5#16] ++
      movConst (X 15) (cx.i.bv.setWidth 64) ++ jumpTo near (here + 36#64) e
  | .OneOffset _ _ => jumpTo near here tg
  | .RegImm .JumpInd a y =>
      djumpCode near p e here cx.djump_len.val (regMap (Bridge.Pvm.reg a)) y.bv []
  | .RegImmOffset .LoadImmJump a x _ =>
      movConst (regMap (Bridge.Pvm.reg a)) x.bv ++ jumpTo near (here + 16#64) tg
  | .RegImmOffset op a x _ =>
      movConst (X 14) x.bv ++ [cmpReg (regMap (Bridge.Pvm.reg a)) (X 14)] ++
      branch2 near (here + 20#64) (immCond (Bridge.Pvm.RegImmOffsetOp.toLean op)) tg els
  | .TwoRegOffset op a b _ =>
      [cmpReg (regMap (Bridge.Pvm.reg a)) (regMap (Bridge.Pvm.reg b))] ++
      branch2 near (here + 4#64) (regCond (Bridge.Pvm.TwoRegOffsetOp.toLean op)) tg els
  | .TwoRegTwoImm _ a b x y =>
      djumpCode near p e here cx.djump_len.val (regMap (Bridge.Pvm.reg b)) y.bv
        (movConst (regMap (Bridge.Pvm.reg a)) x.bv)
  | _ => []

theorem emit_unlikely (cx : module.EmitCtx) :
    templates.control.emit (.NoArgs .Unlikely) cx ⦃ w =>
      w.val.map lnsymOpt = (ctlOff (.NoArgs .Unlikely) cx).map some ⦄ := by
  unfold templates.control.emit templates.control.mov_wide
  step*
  simp_all [ctlOff]; ln_simp

end Recomp.Arm64.ControlRust
