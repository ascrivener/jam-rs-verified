import RecompArm64.Templates.ControlOK
import RecompArm64.Templates.AluRust
import Spec.JamPvm.Decode
import Refines.JamPvm.Decode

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


attribute [local step] emit_djump_ln

set_option maxHeartbeats 4000000 in
theorem emit_ln (ins : jam_pvm.instr.Instr) (cx : module.EmitCtx)
    (h : Spec.Recomp.isCtrl (Bridge.Pvm.Instr.toLean ins) = true) :
    templates.control.emit ins cx ⦃ w => w.val.map lnsymOpt = (ctlOff ins cx).map some ⦄ := by
  unfold templates.control.emit templates.control.mov_wide templates.control.cmp
    templates.control.add_sub_reg
  cases ins with
  | NoArgs o =>
    cases o <;> step* <;> simp_all [Out, ctlOff] <;> ln_simp
  | OneImm o x =>
    step*
    simp only [Out] at *
    simp only [w_post1, v2_post1, v1_post, v_post1, List.map_append, List.map_cons, List.map_nil,
      i1_post, i2_post, core.num.U64.wrapping_add_bv_eq, alloc.vec.Vec.new]
    simp [ctlOff, UScalar.cast_bv_eq]
    ln_simp
  | OneOffset o y =>
    step*; simp_all [Out, ctlOff]
  | RegImm o a y =>
    cases o
    case JumpInd =>
      step*
      simp_all [Out, ctlOff, AluRust.regBv_gprOf]
    all_goals simp [Bridge.Pvm.Instr.toLean, Bridge.Pvm.RegImmOp.toLean, Spec.Recomp.isCtrl] at h
  | RegImmOffset o a x y =>
    cases o
    case LoadImmJump =>
      step*
      simp only [Out] at *
      simp only [w_post1, v_post1, List.map_append, i_post, core.num.U64.wrapping_add_bv_eq,
        alloc.vec.Vec.new, g_post, AluRust.regBv_gprOf]
      simp [ctlOff]
    all_goals
      step*
      simp only [Out] at *
      simp only [w_post1, v1_post, v_post1, List.map_append, List.map_cons, List.map_nil, i1_post,
        i2_post, c_post, core.num.U64.wrapping_add_bv_eq, alloc.vec.Vec.new, g_post,
        AluRust.regBv_gprOf]
      simp [ctlOff, apply_ite U64.bv]
      simp [lnsymOpt, encode.Inst.WF, RecompArm64.Encode.lnsymOf, AluRust.regBv_gprOf]
      ln_simp
  | TwoRegOffset o a b y =>
    step*
    simp only [Out] at *
    simp only [w_post1, v_post, List.map_append, List.map_cons, List.map_nil, i1_post,
      i2_post, c_post, core.num.U64.wrapping_add_bv_eq, alloc.vec.Vec.new, g_post, g1_post,
      AluRust.regBv_gprOf]
    simp [ctlOff, apply_ite U64.bv]
    simp [lnsymOpt, encode.Inst.WF, RecompArm64.Encode.lnsymOf, AluRust.regBv_gprOf]
    ln_simp
  | TwoRegTwoImm o a b x y =>
    cases o
    step*
    simp_all [Out, ctlOff, AluRust.regBv_gprOf]
  | _ => simp [Bridge.Pvm.Instr.toLean, Spec.Recomp.isCtrl] at h

/-- The dispatcher sends a control row to the control group. -/
theorem emit_eq_control (r : jam_pvm.instr.Instr) (cx : module.EmitCtx)
    (h : Spec.Recomp.isCtrl (Bridge.Pvm.Instr.toLean r) = true) :
    templates.emit r cx = templates.control.emit r cx := by
  unfold templates.emit templates.group
  cases r with
  | RegImm o a y =>
    cases o <;> simp [Bridge.Pvm.Instr.toLean, Bridge.Pvm.RegImmOp.toLean, Spec.Recomp.isCtrl] at h
    simp [jam_pvm.exec_mem.is_mem_instr]; rfl
  | _ => first
    | (simp [Bridge.Pvm.Instr.toLean, Spec.Recomp.isCtrl] at h; done)
    | (simp [jam_pvm.exec_mem.is_mem_instr]; rfl)

/-! ## Offsets and absolute addresses -/

theorem sub_add_eq' (t f k : BitVec 64) : t - (f + k) = (t - f) - k := by bv_omega

theorem jumpTo_congr {near : Bool} {f t f' t' : BitVec 64} (h : t - f = t' - f') :
    jumpTo near f t = jumpTo near f' t' := by
  cases near <;> simp [jumpTo, jumpFar, h]

theorem branch2_congr {near : Bool} {f t e f' t' e' : BitVec 64} (c : BitVec 4)
    (ht : t - f = t' - f') (he : e - f = e' - f') :
    branch2 near f c t e = branch2 near f' c t' e' := by
  cases near <;> simp [branch2, jumpFar, sub_add_eq', ht, he]

theorem djTail_congr {near : Bool} {p e d p' e' d' : BitVec 64} (len : Nat)
    (hp : p - d = p' - d') (he : e - d = e' - d') :
    djTail near p e d len = djTail near p' e' d' len := by
  have h1 : jumpTo near (d + 80#64) e = jumpTo near (d' + 80#64) e' :=
    jumpTo_congr (by rw [sub_add_eq', sub_add_eq', he])
  have h2 : ∀ k : BitVec 64, jumpTo near (d + k) p = jumpTo near (d' + k) p' := fun k =>
    jumpTo_congr (by rw [sub_add_eq', sub_add_eq', hp])
  simp only [djTail, h1, h2]

theorem djumpCode_congr {near : Bool} {p e b p' e' b' : BitVec 64} (len : Nat) (r : BitVec 5)
    (y : BitVec 64) (pre : List ArmInst) (hp : p - b = p' - b') (he : e - b = e' - b') :
    djumpCode near p e b len r y pre = djumpCode near p' e' b' len r y pre := by
  simp only [djumpCode]; congr 1
  exact djTail_congr len (by rw [sub_add_eq', sub_add_eq', hp]) (by rw [sub_add_eq', sub_add_eq', he])

theorem djumpCode_mod {near : Bool} {p e b : BitVec 64} (len : Nat) (r : BitVec 5) (y : BitVec 64)
    (pre : List ArmInst) :
    djumpCode near p e b (len % 2 ^ 64) r y pre = djumpCode near p e b len r y pre := by
  have : BitVec.ofNat 64 (len % 18446744073709551616) = BitVec.ofNat 64 len := by
    apply BitVec.eq_of_toNat_eq; simp
  simp [djumpCode, djTail, this]

theorem u64_ofNat_val (n : Nat) : (⟨BitVec.ofNat 64 n⟩ : Std.U64).val = n % 2 ^ 64 := by
  show (BitVec.ofNat 64 n).toNat = _; simp

/-- The exit stub's address: as `panicStub`, the stub group's offset from `codeBase`. -/
noncomputable def exitStubOf (L : RecompilerCore.Layout) : BitVec 64 := L.codeBase + stubsConst.exit.bv

theorem off_bv (L : RecompilerCore.Layout) (a : BitVec 64) : (off L a).bv = a - L.codeBase := rfl

theorem diff_off (cb a b : BitVec 64) : (b - cb) - (a - cb) = b - a := by bv_omega
theorem diff_abs (cb a o : BitVec 64) : (cb + o) - a = o - (a - cb) := by bv_omega

theorem target_eq_iff (L : RecompilerCore.Layout) (t : BitVec 64) :
    off L t = stubsConst.panic ↔ t = L.codeBase + stubsConst.panic.bv := by
  constructor
  · intro h; have := congrArg U64.bv h; rw [off_bv] at this; rw [← this]; bv_omega
  · intro h; apply UScalar.eq_of_val_eq; show (off L t).bv.toNat = _
    have e : (L.codeBase + stubsConst.panic.bv) - L.codeBase = stubsConst.panic.bv := by bv_omega
    rw [off_bv, h, e]; rfl

/-- The `else` arm: offsets and absolute addresses differ by the same base. -/
theorem els_diff (L : RecompilerCore.Layout) (tgt cont h : BitVec 64) :
    (if off L tgt = stubsConst.panic then stubsConst.panic else off L cont).bv - (off L h).bv =
      (if tgt = L.codeBase + stubsConst.panic.bv then L.codeBase + stubsConst.panic.bv else cont) - h := by
  by_cases ht : tgt = L.codeBase + stubsConst.panic.bv
  · rw [if_pos ((target_eq_iff L tgt).2 ht), if_pos ht]; simp only [off_bv]; bv_omega
  · rw [if_neg (mt (target_eq_iff L tgt).1 ht), if_neg ht]; simp only [off_bv]; bv_omega

set_option maxHeartbeats 1000000 in
/-- **On the backend's context, the offset form is `emitControl`.** -/
theorem ctlOff_eq (c : RecompilerCore.Ctx) (r : jam_pvm.instr.Instr)
    (hr : Bridge.Pvm.Instr.toLean r = c.ins) (hi : c.i < 2 ^ 32) :
    ctlOff r (ctxOf c) = emitControl arm64Backend.panicStub exitStubOf c := by
  obtain ⟨i, ins, term, cont, tgt, L⟩ := c
  simp only at hr hi; subst hr
  have hp : arm64Backend.panicStub L = L.codeBase + stubsConst.panic.bv := rfl
  cases r with
  | NoArgs o =>
    cases o <;> simp only [ctlOff, ctxOf, emitControl, Bridge.Pvm.Instr.toLean, Bridge.Pvm.NoArgsOp.toLean, hp]
    all_goals first | rfl | (apply jumpTo_congr; simp only [off_bv]; bv_omega)
  | OneImm o x =>
    cases o
    simp only [ctlOff, ctxOf, emitControl, Bridge.Pvm.Instr.toLean, Bridge.Pvm.OneImmOp.toLean,
      AluRust.toBitVec_ofNat_val]
    have hw : BitVec.setWidth 64 (U32.bv ⟨BitVec.ofNat 32 i⟩) = BitVec.ofNat 64 i := by
      apply BitVec.eq_of_toNat_eq
      show (BitVec.setWidth 64 (BitVec.ofNat 32 i)).toNat = (BitVec.ofNat 64 i).toNat
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    rw [hw]; congr 1
    apply jumpTo_congr; simp only [off_bv, exitStubOf]; bv_omega
  | OneOffset o y =>
    cases o
    simp only [ctlOff, ctxOf, emitControl, Bridge.Pvm.Instr.toLean, Bridge.Pvm.OneOffsetOp.toLean]
    apply jumpTo_congr; simp only [off_bv]; bv_omega
  | RegImm o a y =>
    cases o <;> simp only [ctlOff, ctxOf, emitControl, Bridge.Pvm.Instr.toLean,
      Bridge.Pvm.RegImmOp.toLean, AluRust.toBitVec_ofNat_val]
    rw [u64_ofNat_val, djumpCode_mod]
    apply djumpCode_congr <;> simp only [off_bv, hp, exitStubOf] <;> bv_omega
  | RegImmOffset o a x y =>
    cases o <;> simp only [ctlOff, ctxOf, emitControl, Bridge.Pvm.Instr.toLean,
      Bridge.Pvm.RegImmOffsetOp.toLean, AluRust.toBitVec_ofNat_val, hp]
    · congr 1; apply jumpTo_congr; simp only [off_bv]; bv_omega
    all_goals
      congr 1
      apply branch2_congr
      · simp only [off_bv]; bv_omega
      · rw [show (off L (L.entryL i)).bv + 20#64 = (off L (L.entryL i + 20#64)).bv by
          simp only [off_bv]; bv_omega]
        exact els_diff L tgt cont _
  | TwoRegOffset o a b y =>
    simp only [ctlOff, ctxOf, emitControl, Bridge.Pvm.Instr.toLean, hp]
    congr 1
    apply branch2_congr
    · simp only [off_bv]; bv_omega
    · rw [show (off L (L.entryL i)).bv + 4#64 = (off L (L.entryL i + 4#64)).bv by
        simp only [off_bv]; bv_omega]
      exact els_diff L tgt cont _
  | TwoRegTwoImm o a b x y =>
    cases o
    simp only [ctlOff, ctxOf, emitControl, Bridge.Pvm.Instr.toLean,
      Bridge.Pvm.TwoRegTwoImmOp.toLean, AluRust.toBitVec_ofNat_val]
    rw [u64_ofNat_val, djumpCode_mod]
    apply djumpCode_congr <;> simp only [off_bv, hp, exitStubOf] <;> bv_omega
  | _ => rfl

/-! ## Every decoded control row has a Rust preimage -/

/-- Offsets of a decoded instruction are `ı + 𝒵_n(…)` with `n ≤ 4`. -/
def OffsetsAt (P : PVM.Program) (i : Nat) : PVM.Instr → Prop
  | .oneOffset _ y => ∃ s n, n ≤ 4 ∧ y = P.offsetAt i s n
  | .regImmOffset _ _ _ y => ∃ s n, n ≤ 4 ∧ y = P.offsetAt i s n
  | .twoRegOffset _ _ _ y => ∃ s n, n ≤ 4 ∧ y = P.offsetAt i s n
  | _ => True

theorem decode_offsetsAt (P : PVM.Program) (i : Nat) (ins : PVM.Instr)
    (hd : P.decode i = some ins) : OffsetsAt P i ins := by
  cases hf : PVM.formatOf? (P.zeta i) with
  | none => rw [Spec.Pvm.decode_none P i hf] at hd; cases hd
  | some f =>
    cases f
    all_goals first
      | rw [Spec.Pvm.decode_noArgs P i hf] at hd | rw [Spec.Pvm.decode_oneImm P i hf] at hd
      | rw [Spec.Pvm.decode_regExtImm P i hf] at hd | rw [Spec.Pvm.decode_twoImm P i hf] at hd
      | rw [Spec.Pvm.decode_oneOffset P i hf] at hd | rw [Spec.Pvm.decode_regImm P i hf] at hd
      | rw [Spec.Pvm.decode_regTwoImm P i hf] at hd | rw [Spec.Pvm.decode_regImmOffset P i hf] at hd
      | rw [Spec.Pvm.decode_twoReg P i hf] at hd | rw [Spec.Pvm.decode_twoRegImm P i hf] at hd
      | rw [Spec.Pvm.decode_twoRegOffset P i hf] at hd
      | rw [Spec.Pvm.decode_twoRegTwoImm P i hf] at hd | rw [Spec.Pvm.decode_threeReg P i hf] at hd
    all_goals
      simp only [Option.map_eq_some_iff] at hd
      obtain ⟨o, -, rfl⟩ := hd
      first | trivial | exact ⟨_, _, by omega, rfl⟩

theorem offsetAt_bound (P : PVM.Program) (i s n : Nat) (hn : n ≤ 4) (hi : i < 2 ^ 32) :
    -2 ^ 31 ≤ P.offsetAt i s n ∧ P.offsetAt i s n < 2 ^ 33 := by
  rw [Spec.Pvm.offsetAt_eq, Spec.Pvm.signed_eq]
  have hz := Refines.JamPvm.zetaLE_lt P s n
  have h8 : 2 ^ (8 * n) ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) (by omega)
  have hK : 2 ^ (8 * n) = 2 * 2 ^ (8 * n - 1) ∨ n = 0 := by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · right; rfl
    · left; rw [← Nat.pow_succ']; congr 1; omega
  generalize hA : 2 ^ (8 * n) = A at *
  generalize hB : 2 ^ (8 * n - 1) = B at *
  generalize P.zetaLE s n = z at *
  have hA' : ((2 : Int) ^ (8 * n)) = (A : Int) := by rw [← hA]; push_cast; rfl
  rw [hA']
  rcases hK with hK | rfl
  · split <;> omega
  · simp at hA; subst hA; split <;> omega

theorem i128_val (y : Int) (h0 : -2 ^ 31 ≤ y) (h1 : y < 2 ^ 33) :
    (⟨BitVec.ofInt 128 y⟩ : Std.I128).val = y := by
  show (BitVec.ofInt 128 y).toInt = y
  rw [BitVec.toInt_ofInt]
  apply Int.bmod_eq_of_le <;> omega

theorem noArgs_toLean_ofLean (o : PVM.NoArgsOp) :
    Bridge.Pvm.NoArgsOp.toLean (Bridge.Pvm.NoArgsOp.ofLean o) = o := by cases o <;> rfl

/-- **Every decoded control row has a Rust preimage** (offsets fit an `i128`). -/
theorem ctrl_preimage (P : PVM.Program) (i : Nat) (ins : PVM.Instr) (hd : P.decode i = some ins)
    (hc : Spec.Recomp.isCtrl ins = true) (hi : i < 2 ^ 32) :
    ∃ r, Bridge.Pvm.Instr.toLean r = ins := by
  have hoff := decode_offsetsAt P i ins hd
  cases ins with
  | noArgs o => exact ⟨.NoArgs (Bridge.Pvm.NoArgsOp.ofLean o), by
      simp [Bridge.Pvm.Instr.toLean, noArgs_toLean_ofLean]⟩
  | oneImm o x => cases o; exact ⟨.OneImm .Ecalli ⟨x.toBitVec⟩, by
      simp only [Bridge.Pvm.Instr.toLean, Bridge.Pvm.OneImmOp.toLean, AluRust.imm_ofLean]⟩
  | oneOffset o y =>
    cases o
    obtain ⟨s, n, hn, rfl⟩ := hoff
    obtain ⟨h0, h1⟩ := offsetAt_bound P i s n hn hi
    exact ⟨.OneOffset .Jump ⟨BitVec.ofInt 128 (P.offsetAt i s n)⟩, by
      simp only [Bridge.Pvm.Instr.toLean, Bridge.Pvm.OneOffsetOp.toLean, i128_val _ h0 h1]⟩
  | regImm o a y =>
    cases o <;> simp [Spec.Recomp.isCtrl] at hc
    exact ⟨.RegImm .JumpInd (Bridge.Pvm.regOfLean a) ⟨y.toBitVec⟩, by
      simp only [Bridge.Pvm.Instr.toLean, Bridge.Pvm.RegImmOp.toLean, AluRust.reg_regOfLean,
        AluRust.imm_ofLean]⟩
  | regImmOffset o a x y =>
    obtain ⟨s, n, hn, rfl⟩ := hoff
    obtain ⟨h0, h1⟩ := offsetAt_bound P i s n hn hi
    exact ⟨.RegImmOffset (Bridge.Pvm.RegImmOffsetOp.ofLean o) (Bridge.Pvm.regOfLean a) ⟨x.toBitVec⟩
      ⟨BitVec.ofInt 128 (P.offsetAt i s n)⟩, by
      simp only [Bridge.Pvm.Instr.toLean, AluRust.reg_regOfLean, AluRust.imm_ofLean, i128_val _ h0 h1]
      cases o <;> rfl⟩
  | twoRegOffset o a b y =>
    obtain ⟨s, n, hn, rfl⟩ := hoff
    obtain ⟨h0, h1⟩ := offsetAt_bound P i s n hn hi
    exact ⟨.TwoRegOffset (Bridge.Pvm.TwoRegOffsetOp.ofLean o) (Bridge.Pvm.regOfLean a)
      (Bridge.Pvm.regOfLean b) ⟨BitVec.ofInt 128 (P.offsetAt i s n)⟩, by
      simp only [Bridge.Pvm.Instr.toLean, AluRust.reg_regOfLean, i128_val _ h0 h1]
      cases o <;> rfl⟩
  | twoRegTwoImm o a b x y =>
    cases o
    exact ⟨.TwoRegTwoImm .LoadImmJumpInd (Bridge.Pvm.regOfLean a) (Bridge.Pvm.regOfLean b)
      ⟨x.toBitVec⟩ ⟨y.toBitVec⟩, by
      simp only [Bridge.Pvm.Instr.toLean, Bridge.Pvm.TwoRegTwoImmOp.toLean, AluRust.reg_regOfLean,
        AluRust.imm_ofLean]⟩
  | _ => simp [Spec.Recomp.isCtrl] at hc

/-! ## The backend's bytes, and the frozen interface -/

theorem spec_ok_exists {α : Type} {m : Result α} {p : α → Prop} (h : m ⦃ x => p x ⦄) :
    ∃ x, m = ok x ∧ p x := by
  cases m using Result.cases with
  | ret r => exact ⟨r, rfl, (spec_ok r).mp h⟩
  | vis i k => exact ((spec_vis i k).mp h).elim
  | div => exact (spec_div.mp h).elim

/-- The control rows (docs/recomp-control.md §1). -/
def CtlRows (ins : PVM.Instr) : Prop := Spec.Recomp.isCtrl ins = true

theorem emit_facts (c : RecompilerCore.Ctx) (P : PVM.Program) (hd : P.decode c.i = some c.ins)
    (h : CtlRows c.ins) (hi : c.i < 2 ^ 32) :
    (AluRust.emitWf c).map RecompArm64.Encode.lnsymOf = emitControl arm64Backend.panicStub exitStubOf c ∧
      arm64Backend.emitInstr c =
        ((AluRust.emitWf c).map (fun x => Refines.JamRecompArm64.Encode.encWord x.1)).flatMap Recomp.Arm64.leBytes := by
  obtain ⟨r, hr⟩ := ctrl_preimage P c.i c.ins hd h hi
  have hrc : Spec.Recomp.isCtrl (Bridge.Pvm.Instr.toLean r) = true := hr ▸ h
  obtain ⟨v, hv, hm⟩ := spec_ok_exists (emit_ln r (ctxOf c) hrc)
  have he : templates.emit r (ctxOf c) = ok v := by rw [emit_eq_control r _ hrc, hv]
  obtain ⟨h1, h2⟩ := AluRust.filterMap_wfOf v.val _ hm
  have hw : AluRust.emitWf c = v.val.filterMap AluRust.wfOf := by
    simp [AluRust.emitWf, ← hr, AluRust.rustInstr_toLean, he, AluRust.okOr_ok]
  refine ⟨by rw [hw, h1, ctlOff_eq c r hr hi], ?_⟩
  simp only [arm64Backend, ← hr, AluRust.rustInstr_toLean, he, AluRust.okOr_ok, bytesOf, hw]
  conv_lhs => rw [← h2]
  simp only [List.flatMap_map, List.map_map]
  apply List.flatMap_congr
  intro x _
  obtain ⟨w, hw1, hw2⟩ := Refines.JamRecompArm64.Encode.encode_spec x.1 x.2
  simp [hw1, AluRust.okOr_ok, hw2, Refines.JamRecompArm64.leBytes, Recomp.Arm64.leBytes]

/-- A template whose bytes are inside the code lies inside the code. -/
theorem inCode_of_codeHas {L : RecompilerCore.Layout} {a : BitVec 64} {bs : List (BitVec 8)}
    (hc : L.CodeHas a bs) : (a - L.codeBase).toNat + bs.length ≤ L.code.length := by
  obtain ⟨off, rfl, -, -, hoff, -⟩ := hc
  have e : L.codeBase + BitVec.ofNat 64 off - L.codeBase = BitVec.ofNat 64 off := by bv_omega
  rw [e, BitVec.toNat_ofNat]
  have := Nat.mod_le off (2 ^ 64); omega

/-- **The ARM64 backend's control templates meet the frozen interface**: `TemplateOKOn` for the
    control rows and the real backend `arm64Backend` (the Aeneas translation of `templates::emit`
    and the encoder). Hypothesis, about the stub blob only (discharged by group 2d's stub theorems
    once the stub group is fixed): at the stub offsets, the panic stub meets `PanicOK`, the exit
    stub meets `ExitOK`, and both are 4-aligned code addresses (`ControlCtxOK`). -/
theorem control_templateOKOn
    (hstub : ∀ L : RecompilerCore.Layout, L.CodeHas (arm64Backend.stubBase L) (arm64Backend.stubs L) →
      RecompilerCore.ExitOutsideCode L → RecompilerCore.LayoutDisjoint L →
      L.InCode (arm64Backend.stubBase L) →
      PanicOK L (arm64Backend.panicStub L) ∧ ExitOK L (exitStubOf L) ∧
      ControlCtxOK L (arm64Backend.panicStub L) (exitStubOf L)) :
    TemplateOKOn arm64Backend CtlRows := by
  intro L P i c hrow hctx hcode hstubs hx hdis hsb hi hcont s gas φ μ hc hst hat
  have hci : c.i = i := hctx.1
  have hd : P.decode c.i = some c.ins := by rw [hci]; exact hctx.2.2.1
  obtain ⟨hm, hb⟩ := emit_facts c P hd hrow (by omega)
  rw [hb] at hcode hc hcont
  obtain ⟨hP, hE, hCC⟩ := hstub L hstubs hx hdis hsb
  have hasm := asmAt_of_codeAt RecompArm64.Encode.lnsymOf
    (fun x => Refines.JamRecompArm64.Encode.encWord x.1) RecompArm64.Encode.decode_encWord hc
  rw [hm] at hasm
  have hlen : (List.flatMap Recomp.Arm64.leBytes ((AluRust.emitWf c).map
      (fun x => Refines.JamRecompArm64.Encode.encWord x.1))).length =
      4 * (emitControl arm64Backend.panicStub exitStubOf c).length := by
    rw [length_flatMap_leBytes, List.length_map, ← hm, List.length_map]
  refine controlTemplateOK arm64Backend exitStubOf L P i c hrow hctx
    (fun k hk => exitClear hcode hx k (by rw [hlen]; omega)) (by rw [← hlen]; exact inCode_of_codeHas hcode)
    hstubs hx hdis hsb hi (fun ht => by rw [hcont ht, hlen]) hCC hP hE s gas φ μ hasm hst hat

end Recomp.Arm64.ControlRust
