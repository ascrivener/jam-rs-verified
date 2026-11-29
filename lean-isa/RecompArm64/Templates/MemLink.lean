import RecompArm64.Templates.MemOK
import RecompArm64.Templates.MemStub
import RecompArm64.Encode
import Refines.JamRecompArm64.TemplatesMem
import Refines.JamRecompArm64.Backend
import Refines.JamPvm.Exec
import RecompArm64.Templates.MiscRust

namespace Recomp.Arm64.Mem.Link

open Aeneas Aeneas.Std Result WP jam_recomp_arm64 RecompilerCore Spec.Recomp
open Refines.JamRecompArm64.Encode RecompArm64.Encode Refines.JamRecompArm64.Mem

/-- `w` is `v` followed by well-formed instructions that LNSym reads as `xs`. -/
def Emits (v w : alloc.vec.Vec encode.Inst) (xs : List ArmInst) : Prop :=
  ∃ ws : List WfInst, w.val = v.val ++ ws.map Subtype.val ∧ ws.map lnsymOf = xs

theorem exists_wf (L : List encode.Inst) (xs : List ArmInst) (h : ∀ x ∈ L, x.WF)
    (hm : (toWf L h).map lnsymOf = xs) :
    ∃ ws : List WfInst, L = ws.map Subtype.val ∧ ws.map lnsymOf = xs := ⟨toWf L h, (toWf_val L h).symm, hm⟩

/-- The jam-lean access of a Rust access. -/
def kindL : templates.mem.AccKind → AccKind
  | .Load d s => .load (Bridge.Pvm.reg d) s
  | .StoreReg r => .storeReg (Bridge.Pvm.reg r)
  | .StoreImm x => .storeImm (UInt64.ofNat x.val)

def accL (a : templates.mem.Acc) : Acc :=
  ⟨a.base.map Bridge.Pvm.reg, UInt64.ofNat a.off.val, a.n.val, kindL a.kind⟩

theorem u64_toBitVec (x : U64) : (UInt64.ofNat x.val).toBitVec = x.bv := by
  apply BitVec.eq_of_toNat_eq; simp

theorem regMap_reg (r : jam_pvm.instr.Reg) : regMap (Bridge.Pvm.reg r) = BitVec.ofNat 5 (Bridge.Pvm.reg r).val := rfl

theorem size_eq {s : encode.Size} {m : Nat} (h : (sizeBv s).toNat = sizeCode m) :
    sizeBv s = sizeOf m := by
  apply BitVec.eq_of_toNat_eq; rw [h]; unfold sizeCode
  by_cases h1 : m = 1; · subst h1; rfl
  by_cases h2 : m = 2; · subst h2; rfl
  by_cases h4 : m = 4; · subst h4; rfl
  simp only [h1, h2, h4, ite_false]; unfold sizeOf; split <;> simp_all

theorem imm6_zero : (encode.Imm6.ZERO).val = 0 := by unfold encode.Imm6.ZERO; rfl
theorem imm2_zero : (encode.Imm2.ZERO).val = 0 := by unfold encode.Imm2.ZERO; rfl
theorem imm19_zero : (encode.Imm19.ZERO).val = 0 := by unfold encode.Imm19.ZERO; rfl

theorem rb13 : regBv .X13 = X 13 := rfl
theorem rb14 : regBv .X14 = X 14 := rfl
theorem rb15 : regBv .X15 = X 15 := rfl
theorem rb16 : regBv .X16 = X 16 := rfl
theorem rb17 : regBv .X17 = X 17 := rfl
theorem rb20 : regBv .X20 = X 20 := rfl
theorem rb21 : regBv .X21 = X 21 := rfl
theorem rb30 : regBv .X30 = X 30 := rfl
theorem rb31 : regBv .R31 = 31#5 := rfl

/-- The common end of a part proof: substitute the pushes, then name the instructions. -/
macro "link_tail" : tactic => `(tactic| (
  simp only [*, List.append_assoc, List.cons_append, List.nil_append, List.append_cancel_left_eq]
  apply exists_wf
  · simp [toWf, lnsymOf, movConst, movz, movk, movBv, hwBv, sfBv, rb13, rb14, rb15, rb16, rb17, rb20, rb21, rb30, rb31, imm6_zero, imm2_zero, imm19_zero, templates.mem.ZR, templates.mem.LINK, templates.mem.MEM_BASE, templates.mem.PERM_BASE, u64_toBitVec, addRegW,
      addReg, addImm, cmpImm, logReg, logicBv, shiftBv, addShiftBv, orrShift, ldstReg, ldstBv,
      extendBv, cbzW, bCond, condBv, bImm, blImm, adr, brReg, brBv, bitBv, regMap, linkReg,
      memBaseReg, permBaseReg, chunk]
    all_goals (try simp_all)
    all_goals (repeat' apply And.intro)
    all_goals first
      | exact size_eq (by assumption)
      | (apply BitVec.eq_of_toNat_eq; simp_all [sizeBv] <;> omega)
  · simp [encode.Inst.WF, imm6_zero, imm2_zero, imm19_zero] <;> scalar_tac))

macro "link_steps" : tactic => `(tactic| (
  (try simp only [templates.mem.movw, templates.mem.add_imm, templates.mem.eor, templates.mem.add_reg,
    templates.mem.cmp_imm, templates.mem.lsr_imm, templates.mem.orr, templates.mem.ldst,
    templates.mem.cbz_w, templates.mem.b, bind_ok])
  step* <;> first | (simp_all; scalar_tac) | skip))

theorem emits_trans {u v w : alloc.vec.Vec encode.Inst} {xs ys : List ArmInst}
    (h1 : Emits u v xs) (h2 : Emits v w ys) : Emits u w (xs ++ ys) := by
  obtain ⟨a, ha, ha'⟩ := h1; obtain ⟨b, hb, hb'⟩ := h2
  exact ⟨a ++ b, by simp [hb, ha], by simp [ha', hb']⟩

theorem emits_len {v w : alloc.vec.Vec encode.Inst} {xs : List ArmInst} (h : Emits v w xs) :
    w.val.length = v.val.length + xs.length := by
  obtain ⟨a, ha, ha'⟩ := h; subst ha'; simp [ha]

theorem emits_bind {m : Result (alloc.vec.Vec encode.Inst)}
    {k : alloc.vec.Vec encode.Inst → Result (alloc.vec.Vec encode.Inst)}
    {v : alloc.vec.Vec encode.Inst} {xs ys : List ArmInst}
    (hm : m ⦃ u => Emits v u xs ⦄) (hk : ∀ u, Emits v u xs → k u ⦃ w => Emits u w ys ⦄) :
    (do let u ← m; k u) ⦃ w => Emits v w (xs ++ ys) ⦄ := by
  obtain ⟨u, hu, hu'⟩ := spec_eq_ok' hm
  rw [hu, bind_ok]
  exact spec_mono (hk u hu') (fun w hw => emits_trans hu' hw)

/-- The `B`/`BL` field of a re-encoded word offset is the offset. -/
theorem bField_sext (y : BitVec 26) : bField (BitVec.signExtend 64 (y ++ 0#2)) = y := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp [bField, BitVec.getLsbD_signExtend, BitVec.getLsbD_append, hj]
  have h1 : 2 + j < 64 := by omega
  have h2 : 2 + j < 28 := by omega
  simp only [h1, h2, decide_true, Bool.true_and, ite_true]
  rw [BitVec.getLsbD_append]
  simp only [show (2 + j < 2) = False by simp; omega, ite_false, show 2 + j - 2 = j by omega]
  rw [BitVec.getElem_eq_testBit_toNat, BitVec.getLsbD, BitVec.testBit_toNat]

section parts
variable (v : alloc.vec.Vec encode.Inst) (a : templates.mem.Acc) (h : v.val.length < 2 ^ 14)
include h

theorem val_code_link : templates.mem.val_code v a ⦃ w => Emits v w (valCode (accL a)) ⦄ := by
  obtain ⟨base, off, n, kind⟩ := a
  unfold templates.mem.val_code
  rcases kind with ⟨d, sg⟩ | r | x
  · simp [Emits, valCode, accL, kindL]
  · simp [Emits, valCode, accL, kindL]
  · link_steps
    simp only [Emits, valCode, accL, kindL]
    link_tail

theorem addr_code_link : templates.mem.addr_code v a ⦃ w => Emits v w (addrCode (accL a)) ⦄ := by
  obtain ⟨base, off, n, kind⟩ := a
  unfold templates.mem.addr_code
  rcases base with _ | b
  · link_steps
    simp only [Emits, addrCode, accL, Option.map]
    link_tail
  · link_steps
    simp only [Emits, addrCode, accL, Option.map]
    link_tail

theorem check_code_link (δ : U32) (hδ : δ.val < 2 ^ 19)
    (hn : a.n.val = 1 ∨ a.n.val = 2 ∨ a.n.val = 4 ∨ a.n.val = 8) :
    templates.mem.check_code v a δ ⦃ w => Emits v w (checkCode (accL a) δ.val) ⦄ := by
  obtain ⟨base, off, n, kind⟩ := a
  unfold templates.mem.check_code
  by_cases h1 : n = 1#usize
  · have : n.val = 1 := by simp [h1]
    simp [h1, this, Emits, checkCode, accL]
  · have : n.val ≠ 1 := fun e => h1 (UScalar.eq_of_val_eq (by simp [e]))
    simp only [bne_iff_ne, ne_eq, h1, not_false_eq_true, decide_true, reduceIte]
    link_steps
    simp only [Emits, checkCode, accL, this, ite_false]
    link_tail

theorem perm_code_link (δ : U32) (hδ : δ.val < 2 ^ 19) :
    templates.mem.perm_code v a δ ⦃ w => Emits v w (permCode (accL a) δ.val) ⦄ := by
  obtain ⟨base, off, n, kind⟩ := a
  unfold templates.mem.perm_code
  rcases kind with ⟨d, sg⟩ | r | x <;> simp only [templates.mem.acc_w] <;> link_steps <;>
    simp only [Emits, permCode, accL, kindL, Acc.w] <;> link_tail

theorem access_code_link (k : U32) (hk : k.val < 2 ^ 26) :
    templates.mem.access_code v a k ⦃ w =>
      Emits v w [accessInst (accL a), bImm (BitVec.ofNat 26 k.val)] ⦄ := by
  obtain ⟨base, off, n, kind⟩ := a
  unfold templates.mem.access_code
  rcases kind with ⟨d, sg⟩ | r | x <;> (try cases sg) <;>
    (try simp only [Bool.false_eq_true, ↓reduceIte, ite_true, ite_false]) <;> link_steps <;>
    simp only [Emits, accessInst, accL, kindL] <;> link_tail

theorem slow_head_link (i : U32) : templates.mem.slow_head v a i ⦃ w => Emits v w
    ([movz (X 14) 0 (chunk (BitVec.ofNat 64 i.val) 0), movk (X 14) 1 (chunk (BitVec.ofNat 64 i.val) 1)] ++
      argCode (accL a)) ⦄ := by
  obtain ⟨base, off, n, kind⟩ := a
  unfold templates.mem.slow_head
  rcases kind with ⟨d, sg⟩ | r | x <;> link_steps <;>
    simp only [Emits, argCode, accL, kindL] <;> link_tail

theorem fix_code_link (hn : a.n.val = 1 ∨ a.n.val = 2 ∨ a.n.val = 4 ∨ a.n.val = 8) :
    templates.mem.fix_code v a ⦃ w => Emits v w (fixCode (accL a)) ⦄ := by
  obtain ⟨base, off, n, kind⟩ := a
  unfold templates.mem.fix_code
  rcases kind with ⟨d, sg⟩ | r | x <;> (try cases sg) <;>
    (try simp only [Bool.false_eq_true, ↓reduceIte, ite_true, ite_false]) <;> link_steps <;>
    (try simp only [Emits, fixCode, accL, kindL]) <;> first | link_tail | exact ⟨[], by simp, rfl⟩

theorem far_jump_link (f t : U64) :
    templates.mem.far_jump v f t ⦃ w => Emits v w (farJump f.bv t.bv) ⦄ := by
  unfold templates.mem.far_jump
  link_steps
  simp only [Emits, farJump]
  link_tail

theorem call_link (h1 : v.val.length + 1 < 2 ^ 14) (near : Bool) (f t : U64)
    (hnear : near = true → (t.bv - f.bv).toNat % 4 = 0 ∧ ((t.bv - f.bv).toNat + 2 ^ 27) % 2 ^ 64 < 2 ^ 28) :
    templates.mem.call v near f t ⦃ w => Emits v w (callCode near f.bv t.bv) ⦄ := by
  unfold templates.mem.call callCode
  cases near
  · simp only [Bool.false_eq_true, reduceIte]
    rw [Refines.JamRecompArm64.Encode.Imm19_lit_spec 8#u32 (by decide), bind_ok]
    obtain ⟨v1, hv1, hv1'⟩ := spec_eq_ok' (alloc.vec.Vec.push_spec v
      (encode.Inst.Adr false encode.Imm2.ZERO 8#u32 templates.mem.LINK) (by scalar_tac))
    rw [hv1, bind_ok]
    have e1 : Emits v v1 [adr linkReg (BitVec.ofNat 21 32)] := by
      simp only [Emits, hv1']
      simp only [List.append_cancel_left_eq]
      apply exists_wf
      · simp [toWf, lnsymOf, adr, linkReg, rb30, templates.mem.LINK, imm2_zero, bitBv]
      · simp [encode.Inst.WF, imm2_zero]
    obtain ⟨i1, hi1, hi1'⟩ : ∃ i1, lift (core.num.U64.wrapping_add f 4#u64) = ok i1 ∧ i1.bv = f.bv + 4#64 := by
      simp [lift, core.num.U64.wrapping_add, UScalar.wrapping_add]
    rw [hi1, bind_ok]
    have := far_jump_link v1 (by rw [emits_len e1]; simp; omega) i1 t
    rw [hi1'] at this
    exact spec_mono this (fun w hw => emits_trans e1 hw)
  · simp only [reduceIte]
    obtain ⟨r, hr, hsome, hval⟩ := Refines.JamRecompArm64.Encode.imm26_offset_spec f t
    rw [hr, bind_ok]
    obtain ⟨i, rfl⟩ := Option.isSome_iff_exists.mp (hsome.mpr (hnear rfl))
    obtain ⟨hi, hit⟩ := hval i rfl
    simp only []
    obtain ⟨w, hw, hw'⟩ := spec_eq_ok' (alloc.vec.Vec.push_spec v (encode.Inst.B true i) (by scalar_tac))
    rw [hw]
    apply (spec_ok _).mpr
    simp only [Emits, hw', List.append_cancel_left_eq]
    apply exists_wf
    · have e : t.bv - f.bv = BitVec.signExtend 64 (i.bv.setWidth 26 ++ 0#2) := by
        rw [← hit]; simp
      simp [toWf, lnsymOf, blImm, bitBv, e, bField_sext]
      apply BitVec.eq_of_toNat_eq; simp; omega
    · simpa [encode.Inst.WF] using hi

end parts

/-! ## Lengths -/

section lens
variable (a : templates.mem.Acc)

theorem valL_eq : valL a = (valCode (accL a)).length := by
  obtain ⟨base, off, n, kind⟩ := a; rcases kind with ⟨d, sg⟩ | r | x <;> rfl
theorem addrL_eq : addrL a = (addrCode (accL a)).length := by
  obtain ⟨base, off, n, kind⟩ := a; rcases base with _ | b <;> rfl
theorem checkL_eq (δ : Nat) : checkL a = (checkCode (accL a) δ).length := by
  obtain ⟨base, off, n, kind⟩ := a; simp only [checkL, checkCode, accL]; split <;> simp_all
theorem permL_eq (δ : Nat) : permL a = (permCode (accL a) δ).length := by
  obtain ⟨base, off, n, kind⟩ := a; rcases kind with ⟨d, sg⟩ | r | x <;> rfl
theorem argL_eq : argL a = (argCode (accL a)).length := by
  obtain ⟨base, off, n, kind⟩ := a; rcases kind with ⟨d, sg⟩ | r | x <;> rfl
theorem fixL_eq : fixL a = (fixCode (accL a)).length := by
  obtain ⟨base, off, n, kind⟩ := a; rcases kind with ⟨d, sg⟩ | r | x <;> (try cases sg) <;> rfl
theorem callL_eq (near : Bool) (x y : BitVec 64) : callL near = (callCode near x y).length := by
  cases near <;> rfl
theorem fastLen_eq : fastLen (accL a) = valL a + addrL a + checkL a + permL a + 2 := by
  simp only [fastLen, preLen, ← valL_eq, ← addrL_eq, ← checkL_eq, ← permL_eq]
theorem w_eq : (accL a).w = decide (permL a = 4) := by
  obtain ⟨base, off, n, kind⟩ := a; rcases kind with ⟨d, sg⟩ | r | x <;> rfl
theorem slowIdx_eq (hn : a.n.val = 1 ∨ a.n.val = 2 ∨ a.n.val = 4 ∨ a.n.val = 8) (w : Bool) :
    slowIdx a.n.val w = slowIndex (accL a).n w := by
  simp only [slowIdx, sizeCode, slowIndex, accL]
  rcases hn with h | h | h | h <;> rw [h] <;> rfl

end lens

/-! ## The whole template -/

/-- The slow-path entries of a stub blob whose slow path starts at `ms`. -/
def slowAt (ms : BitVec 64) (n : Nat) (w : Bool) : BitVec 64 := ms + BitVec.ofNat 64 (8 * slowIndex n w)

theorem emit_acc_link (a : templates.mem.Acc) (near : Bool) (at_ : U64) (i : U32) (ms : U64)
    (hn : a.n.val = 1 ∨ a.n.val = 2 ∨ a.n.val = 4 ∨ a.n.val = 8)
    (hnear : near = true →
      (slowAt ms.bv (accL a).n (accL a).w - callAt at_.bv (accL a)).toNat % 4 = 0 ∧
      ((slowAt ms.bv (accL a).n (accL a).w - callAt at_.bv (accL a)).toNat + 2 ^ 27) % 2 ^ 64 < 2 ^ 28) :
    templates.mem.emit_acc a near at_ i ms ⦃ w => Emits (alloc.vec.Vec.new encode.Inst) w
      (memCode near (slowAt ms.bv) at_.bv i.val (accL a)) ⦄ := by
  have := valL_le a; have := addrL_bd a; have := checkL_le a; have := permL_bd a
  have := argL_le a; have := callL_bd near; have := fixL_le a
  unfold templates.mem.emit_acc
  step; step; step; step; step; step
  step with val_code_link (alloc.vec.Vec.new encode.Inst) a (by simp) as ⟨v0, hv0⟩
  have l0 := emits_len hv0; rw [← valL_eq] at l0
  step with addr_code_link v0 a (by simp at l0; omega) as ⟨v1, hv1⟩
  have l1 := emits_len hv1; rw [← addrL_eq] at l1
  step; step; step; step
  step with check_code_link v1 a (by simp at l0; omega) i6 (by simp only [i6_post, UScalar.cast_val_eq]; scalar_tac) hn as ⟨v2, hv2⟩
  have l2 := emits_len hv2; rw [← checkL_eq] at l2
  step; step; step; step
  step with perm_code_link v2 a (by simp at l0; omega) i10 (by simp only [i10_post, UScalar.cast_val_eq]; scalar_tac) as ⟨v3, hv3⟩
  have l3 := emits_len hv3; rw [← permL_eq] at l3
  step; step; step
  step with access_code_link v3 a (by simp at l0; omega) i13 (by simp only [i13_post, UScalar.cast_val_eq]; scalar_tac) as ⟨v4, hv4⟩
  have l4 := emits_len hv4
  step with slow_head_link v4 a (by simp at l0 l4; omega) i as ⟨v5, hv5⟩
  have l5 := emits_len hv5; simp only [List.length_append, ← argL_eq] at l5
  step; step; step; step; step; step; step; step; step; step
  have hca : call_at.bv = callAt at_.bv (accL a) := by
    rw [call_at_post, core.num.U64.wrapping_add_bv_eq]; unfold callAt; congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [UScalar.bv_toNat, BitVec.toNat_ofNat, fastLen_eq, ← argL_eq, i18_post, i17_post,
      UScalar.cast_val_eq]
    simp only [UScalarTy.numBits]; omega
  have hen : entry.bv = slowAt ms.bv (accL a).n (accL a).w := by
    rw [entry_post, core.num.U64.wrapping_add_bv_eq]; unfold slowAt; congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [UScalar.bv_toNat, BitVec.toNat_ofNat, i20_post, i19_post1, b_post, ← w_eq,
      slowIdx_eq a hn]
    have : slowIndex (accL a).n (accL a).w ≤ 7 := by unfold slowIndex; split <;> split <;> omega
    omega
  step with call_link v5 (by simp at l0 l4 l5; omega) (by simp at l0 l4 l5; omega) near call_at entry
    (by rw [hca, hen]; exact hnear) as ⟨v6, hv6⟩
  have l6 := emits_len hv6
  apply spec_mono (fix_code_link v6 a (by simp at l0 l4 l5 l6; rw [← callL_eq] at l6; omega) hn)
  intro w hw
  have hall := emits_trans hv0 (emits_trans hv1 (emits_trans hv2 (emits_trans hv3
    (emits_trans hv4 (emits_trans hv5 (emits_trans hv6 hw))))))
  have e6 : i6.val = fastLen (accL a) - (preLen (accL a) + (checkCode (accL a) 0).length - 1) := by
    simp only [i6_post, UScalar.cast_val_eq, UScalarTy.numBits, fastLen_eq, preLen, ← valL_eq,
      ← addrL_eq, ← checkL_eq]
    omega
  have e10 : i10.val = fastLen (accL a) -
      (preLen (accL a) + (checkCode (accL a) 0).length + (permCode (accL a) 0).length - 1) := by
    simp only [i10_post, UScalar.cast_val_eq, UScalarTy.numBits, fastLen_eq, preLen, ← valL_eq,
      ← addrL_eq, ← checkL_eq, ← permL_eq]
    omega
  have e13 : i13.val = slowLen near (accL a) + 1 := by
    simp only [i13_post, UScalar.cast_val_eq, UScalarTy.numBits, slowLen, ← argL_eq, ← callL_eq,
      ← fixL_eq]
    omega
  convert hall using 1
  simp only [memCode, List.append_assoc, List.cons_append, List.nil_append, e6, e10, e13, hca, hen]

/-! ## From the backend's `emitInstr` to `emit_acc` -/

section dispatch
open Bridge.Pvm

/-- A register index as a Rust register (right inverse of `Bridge.Pvm.reg`). -/
def regInv (k : PVM.RegIdx) : jam_pvm.instr.Reg :=
  match k.val with
  | 0 => .R0 | 1 => .R1 | 2 => .R2 | 3 => .R3 | 4 => .R4 | 5 => .R5 | 6 => .R6
  | 7 => .R7 | 8 => .R8 | 9 => .R9 | 10 => .R10 | 11 => .R11 | _ => .R12

theorem reg_regInv (k : PVM.RegIdx) : reg (regInv k) = k := by
  fin_cases k <;> rfl

theorem u64_ofNat (x : UInt64) : UInt64.ofNat (({ bv := x.toBitVec } : U64)).val = x := by
  apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq; simp; rfl

/-- Every memory row is the image of a Rust instruction. -/
theorem exists_rust (ins : PVM.Instr) (h : Spec.Pvm.isMemRow ins = true) :
    ∃ r, Instr.toLean r = ins := by
  cases ins with
  | twoImm op x y =>
    exact ⟨.TwoImm (TwoImmOp.ofLean op) ⟨x.toBitVec⟩ ⟨y.toBitVec⟩, by
      simp only [Instr.toLean, u64_ofNat]; cases op <;> rfl⟩
  | regImm op a x =>
    exact ⟨.RegImm (RegImmOp.ofLean op) (regInv a) ⟨x.toBitVec⟩, by
      simp only [Instr.toLean, u64_ofNat, reg_regInv]; cases op <;> rfl⟩
  | regTwoImm op a x y =>
    exact ⟨.RegTwoImm (RegTwoImmOp.ofLean op) (regInv a) ⟨x.toBitVec⟩ ⟨y.toBitVec⟩, by
      simp only [Instr.toLean, u64_ofNat, reg_regInv]; cases op <;> rfl⟩
  | twoRegImm op a b x =>
    exact ⟨.TwoRegImm (TwoRegImmOp.ofLean op) (regInv a) (regInv b) ⟨x.toBitVec⟩, by
      simp only [Instr.toLean, u64_ofNat, reg_regInv]; cases op <;> rfl⟩
  | _ => simp [Spec.Pvm.isMemRow] at h

/-- `acc_of` computes jam-lean's `accOf`, through `accL`. -/
theorem acc_of_link (r : jam_pvm.instr.Instr) : ∃ o, templates.mem.acc_of r = ok o ∧
    accOf (Instr.toLean r) = o.map accL := by
  unfold templates.mem.acc_of
  cases r with
  | TwoImm op x y => cases op <;> simp [templates.mem.mk, templates.mem.two_imm_width, Instr.toLean,
      TwoImmOp.toLean, accOf, accL, kindL, PVM.TwoImmOp.width]
  | RegImm op r x => cases op <;> simp [templates.mem.mk, Instr.toLean, RegImmOp.toLean, accOf, accL, kindL]
  | RegTwoImm op r x y => cases op <;> simp [templates.mem.mk, templates.mem.reg_two_imm_width,
      Instr.toLean, RegTwoImmOp.toLean, accOf, accL, kindL, PVM.RegTwoImmOp.width]
  | TwoRegImm op r b x => cases op <;> simp [templates.mem.mk, Instr.toLean, TwoRegImmOp.toLean, accOf, accL, kindL]
  | _ => simp [Instr.toLean, accOf]

end dispatch

/-! ## Positions: the template depends on addresses only through differences -/

theorem callCode_shift (near : Bool) (x y k : BitVec 64) :
    callCode near (x + k) (y + k) = callCode near x y := by
  have e1 : y + k - (x + k) = y - x := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_add]
    have := x.isLt; have := y.isLt; have := k.isLt; omega
  have e2 : y + k - (x + k + 4#64) = y - (x + 4#64) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_add]
    have := x.isLt; have := y.isLt; have := k.isLt; omega
  simp only [callCode, farJump, e1, e2]

theorem callAt_shift (base k : BitVec 64) (acc : Acc) :
    callAt (base + k) acc = callAt base acc + k := by
  simp only [callAt]
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add]
  have := base.isLt; have := k.isLt; omega

theorem memCode_shift (near : Bool) (se : Nat → Bool → BitVec 64) (base k : BitVec 64) (i : Nat)
    (acc : Acc) : memCode near (fun n w => se n w + k) (base + k) i acc = memCode near se base i acc := by
  simp only [memCode, callAt_shift, callCode_shift]

/-! ## The backend's bytes for a memory row -/

noncomputable section
open Refines.JamRecompArm64 Bridge.Pvm

theorem ok_inj {α : Type} {a b : α} (h : (ok a : Result α) = ok b) : a = b := by
  have : (ok a : Result α) ⦃ fun x => x = a ⦄ := (spec_ok _).mpr rfl
  rw [h] at this; exact ((spec_ok _).mp this).symm

theorem okOr_ok {α : Type} (a d : α) : okOr (ok a) d = a := by
  have h : ∃ b, (ok a : Result α) = ok b := ⟨a, rfl⟩
  unfold okOr; rw [dif_pos h]
  exact (ok_inj (Classical.choose_spec h)).symm

/-- The word the backend emits for a well-formed instruction. -/
def encW (x : WfInst) : BitVec 32 := (okOr (encode.encode x.1) 0#u32).bv

theorem encW_dec (x : WfInst) : decode_raw_inst (encW x) = some (lnsymOf x) := by
  obtain ⟨w, hw, hd⟩ := encode_correct x
  simp only [encW, hw, okOr_ok, hd]

/-- The slow-path entries of the ARM64 backend (absolute): `mem_slow + 8 · slowIndex n w` in the
    stub blob at `codeBase`. -/
def memSlowEntry (L : Layout) : Nat → Bool → BitVec 64 :=
  slowEntryAt (L.codeBase + stubsConst.mem_slow.bv)

theorem memSlowEntry_eq (L : Layout) (n : Nat) (w : Bool) :
    memSlowEntry L n w = slowAt stubsConst.mem_slow.bv n w + L.codeBase := by
  simp only [memSlowEntry, slowEntryAt, slowAt]
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add]
  have := L.codeBase.isLt; omega

/-- The near-call condition, at absolute addresses: in near code, the slow entry is a 4-aligned
    `BL` offset away from the call. -/
def NearOK (c : Ctx) : Prop :=
  ∀ acc, accOf c.ins = some acc → nearOf c.layout = true →
    (memSlowEntry c.layout acc.n acc.w - callAt (c.layout.entryL c.i) acc).toNat % 4 = 0 ∧
    ((memSlowEntry c.layout acc.n acc.w - callAt (c.layout.entryL c.i) acc).toNat + 2 ^ 27) % 2 ^ 64
      < 2 ^ 28

/-- **The bytes are the template**: for a memory row, the backend's bytes are the encodings of
    well-formed instructions that LNSym reads as `emitMem memSlowEntry c`. -/
theorem emitInstr_mem (c : Ctx) (hrow : MemRows c.ins) (hi : c.i < 2 ^ 32) (hnear : NearOK c) :
    ∃ ws : List WfInst, arm64Backend.emitInstr c = (ws.map encW).flatMap Recomp.Arm64.leBytes ∧
      ws.map lnsymOf = emitMem memSlowEntry c := by
  have hmem : Spec.Pvm.isMemRow c.ins = true := by rw [← accOf_isSome]; exact hrow
  obtain ⟨r0, hr0⟩ := exists_rust c.ins hmem
  have hex : ∃ r, Instr.toLean r = c.ins := ⟨r0, hr0⟩
  have hri : rustInstr c.ins = some (Classical.choose hex) := by unfold rustInstr; rw [dif_pos hex]
  have hr := Classical.choose_spec hex
  generalize Classical.choose hex = r at hri hr
  obtain ⟨o, ho, hacc⟩ := acc_of_link r
  rw [hr] at hacc
  obtain ⟨a, rfl⟩ : ∃ a, o = some a := by
    cases o with
    | none => simp [MemRows, hacc] at hrow
    | some a => exact ⟨a, rfl⟩
  have hn : a.n.val = 1 ∨ a.n.val = 2 ∨ a.n.val = 4 ∨ a.n.val = 8 := by
    obtain ⟨o', ho', hw⟩ := spec_eq_ok' (acc_of_spec r)
    rw [ho] at ho'; cases ok_inj ho'; exact hw a rfl
  -- the dispatcher sends the row to `mem::emit`
  have hgroup : templates.group r = ok 1#u8 := by
    obtain ⟨b, hb, hb'⟩ := spec_eq_ok' (Refines.JamPvm.is_mem_instr_spec r)
    unfold templates.group; rw [hb, hb', hr, hmem]; simp
  have hemit : templates.emit r (ctxOf c) = templates.mem.emit_acc a (nearOf c.layout)
      (off c.layout (c.layout.entryL c.i)) ⟨BitVec.ofNat 32 c.i⟩ stubsConst.mem_slow := by
    unfold templates.emit templates.mem.emit
    rw [hgroup, bind_ok]; simp only [ho, bind_ok]; rfl
  -- the near condition, relative to the code base
  have hrel : ∀ k : BitVec 64, ∀ x y : BitVec 64, (y + k) - (x + k) = y - x := by
    intro k x y; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_add]
    have := x.isLt; have := y.isLt; have := k.isLt; omega
  have hentry : (off c.layout (c.layout.entryL c.i)).bv + c.layout.codeBase = c.layout.entryL c.i := by
    show (c.layout.entryL c.i - c.layout.codeBase) + c.layout.codeBase = _
    exact BitVec.sub_add_cancel _ _
  have hnear' : nearOf c.layout = true →
      (slowAt stubsConst.mem_slow.bv (accL a).n (accL a).w -
        callAt (off c.layout (c.layout.entryL c.i)).bv (accL a)).toNat % 4 = 0 ∧
      ((slowAt stubsConst.mem_slow.bv (accL a).n (accL a).w -
        callAt (off c.layout (c.layout.entryL c.i)).bv (accL a)).toNat + 2 ^ 27) % 2 ^ 64 < 2 ^ 28 := by
    intro hN
    have := hnear (accL a) hacc hN
    rwa [memSlowEntry_eq, ← hentry, callAt_shift, hrel] at this
  obtain ⟨v, hv, ⟨ws, hws, hwsm⟩⟩ := spec_eq_ok' (emit_acc_link a (nearOf c.layout)
    (off c.layout (c.layout.entryL c.i)) ⟨BitVec.ofNat 32 c.i⟩ stubsConst.mem_slow hn hnear')
  refine ⟨ws, ?_, ?_⟩
  · change (match rustInstr c.ins with
      | some r => bytesOf (okOr (templates.emit r (ctxOf c)) emptyVec) | none => []) = _
    rw [hri]; simp only [hemit, hv, okOr_ok, bytesOf]
    rw [hws]; simp [encW, List.flatMap_map]; rfl
  · rw [hwsm, emitMem, hacc]
    simp only [Option.map]
    have hiv : (⟨BitVec.ofNat 32 c.i⟩ : U32).val = c.i := by
      show (BitVec.ofNat 32 c.i).toNat = c.i
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hi
    rw [hiv, ← memCode_shift _ _ _ c.layout.codeBase, hentry]
    congr 1; funext n w; exact (memSlowEntry_eq _ n w).symm

end

/-! ## The real backend meets the frozen interface -/

noncomputable section
open Refines.JamRecompArm64

/-- Two 4-aligned code offsets below 2^21 differ by a 4-aligned `BL` offset. -/
theorem near_cond (cb x y : BitVec 64) (hx : (x - cb).toNat < 2 ^ 21)
    (hy : (y - cb).toNat < 2 ^ 21) (hx4 : (x - cb).toNat % 4 = 0) (hy4 : (y - cb).toNat % 4 = 0) :
    (y - x).toNat % 4 = 0 ∧ ((y - x).toNat + 2 ^ 27) % 2 ^ 64 < 2 ^ 28 := by
  have e : y - x = (y - cb) - (x - cb) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub]
    have := y.isLt; have := x.isLt; have := cb.isLt; omega
  rw [e, BitVec.toNat_sub]; have := (y - cb).isLt; have := (x - cb).isLt
  constructor <;> omega

/-- `NearOK` from the layout: the template entry and the slow entry are 4-aligned code
    addresses, and near code is at most 2^20 bytes. -/
theorem nearOK_of_inCode (L : Layout) (c : Ctx) (i : Nat) (hci : c.i = i) (hcl : c.layout = L)
    (hentry : L.InCode (L.entryL i)) (hin : ∀ n w, L.InCode (memSlowEntry L n w)) : NearOK c := by
  subst hci hcl
  intro acc _ hN
  have hsz : c.layout.code.length ≤ 2 ^ 20 := of_decide_eq_true hN
  obtain ⟨he, he4⟩ := hentry
  obtain ⟨hs, hs4⟩ := hin acc.n acc.w
  have hf := fastLen_lt acc
  have harg : (argCode acc).length ≤ 1 := by unfold argCode; split <;> simp
  have ho := off_add (c.layout.entryL c.i) c.layout.codeBase
    (4 * (fastLen acc + 2 + (argCode acc).length)) (by omega)
  apply near_cond c.layout.codeBase
  · unfold callAt; rw [ho]; omega
  · omega
  · unfold callAt; rw [ho]; omega
  · exact hs4

/-- **The ARM64 backend's memory templates meet the frozen interface**: `TemplateOKOn` for the 30
    memory rows and the real backend `arm64Backend` (the Aeneas translation of `templates::emit`
    and the encoder). Hypotheses, about the stub blob only (discharged once the stub group places
    the memory slow path at `stubs.mem_slow`):
    * `hslow`: the slow-path entries `memSlowEntry` meet `SlowPathOK` (from `slowPathOK_holds`);
    * `hin`: every slow-path entry is a 4-aligned code address. -/
theorem mem_templateOKOn
    (hslow : ∀ L : Layout, L.CodeHas (arm64Backend.stubBase L) (arm64Backend.stubs L) →
      ExitOutsideCode L → LayoutDisjoint L → L.InCode (arm64Backend.stubBase L) →
      SlowPathOK L (memSlowEntry L))
    (hin : ∀ L : Layout, L.CodeHas (arm64Backend.stubBase L) (arm64Backend.stubs L) →
      ExitOutsideCode L → L.InCode (arm64Backend.stubBase L) → ∀ n w, L.InCode (memSlowEntry L n w)) :
    TemplateOKOn arm64Backend MemRows := by
  intro L P i c hrow hctx hcode hstubs hx hdis hsb hi hcont s gas φ μ hc hst hat
  have hci : c.i = i := hctx.1
  have hcl : c.layout = L := hctx.2.1
  obtain ⟨ws, hb, hm⟩ := emitInstr_mem c hrow (by omega)
    (nearOK_of_inCode L c i hci hcl hctx.2.2.2.2.2.2.1 (hin L hstubs hx hsb))
  rw [hb] at hcode hc hcont
  have hasm := asmAt_of_codeAt lnsymOf encW encW_dec hc
  rw [hm] at hasm
  refine mem_templateOKAsm arm64Backend memSlowEntry hslow hin L P i c hrow hctx
    (fun k hk => exitClear hcode hx k ?_) hstubs hx hdis hsb hi
    (fun ht => by rw [hcont ht, length_flatMap_leBytes, List.length_map, ← hm, List.length_map])
    s gas φ μ hasm hst hat
  rw [length_flatMap_leBytes, List.length_map]; rw [← hm, List.length_map] at hk; omega

/-- `mem_templateOKOn` with the rows as `Spec.Pvm.isMemRow` (the form the end-to-end theorem
    consumes; `MemRows` is the same predicate by `accOf_isSome`). -/
theorem mem_templateOKOn_isMemRow
    (hslow : ∀ L : Layout, L.CodeHas (arm64Backend.stubBase L) (arm64Backend.stubs L) →
      ExitOutsideCode L → LayoutDisjoint L → L.InCode (arm64Backend.stubBase L) →
      SlowPathOK L (memSlowEntry L))
    (hin : ∀ L : Layout, L.CodeHas (arm64Backend.stubBase L) (arm64Backend.stubs L) →
      ExitOutsideCode L → L.InCode (arm64Backend.stubBase L) → ∀ n w, L.InCode (memSlowEntry L n w)) :
    TemplateOKOn arm64Backend (fun ins => Spec.Pvm.isMemRow ins = true) := by
  have h := mem_templateOKOn hslow hin
  intro L P i c hrow
  exact h L P i c (by simp only [MemRows, accOf_isSome]; exact hrow)

end

/-! ## The slow-path stub -/

section stub

theorem off19_toNat (f t : Nat) (hf : f < 2 ^ 32) (ht : t < 2 ^ 32) :
    (off19 f t).toNat = (t + 2 ^ 32 - f) % 2 ^ 32 % 2 ^ 19 := by
  simp only [off19, BitVec.toNat_ofInt]; omega

theorem off26_toNat (f t : Nat) (hf : f < 2 ^ 32) (ht : t < 2 ^ 32) :
    (off26 f t).toNat = (t + 2 ^ 32 - f) % 2 ^ 32 % 2 ^ 26 := by
  simp only [off26, BitVec.toNat_ofInt]; omega

theorem emit_slow_loop_link (v : alloc.vec.Vec encode.Inst) (j : U32) (hj : j.val ≤ 8)
    (h : v.val.length + 2 * (8 - j.val) < 2 ^ 14) :
    templates.mem.emit_slow_loop v j ⦃ r =>
      Emits v r ((List.range' j.val (8 - j.val)).flatMap stubEntry) ⦄ := by
  induction hk : 8 - j.val generalizing v j with
  | zero =>
    rw [templates.mem.emit_slow_loop]
    have : ¬ j < 8#u32 := by scalar_tac
    simp only [this, ↓reduceIte]
    exact (spec_ok _).mpr ⟨[], by simp, by simp⟩
  | succ k ih =>
    rw [templates.mem.emit_slow_loop]
    have : j < 8#u32 := by scalar_tac
    simp only [this, ↓reduceIte, templates.mem.movw, templates.mem.b, bind_ok]
    step*
    split <;> step* <;> first | scalar_tac | (simp_all; scalar_tac) | skip
    all_goals
      rw [j1_post] at r_post
      rw [List.range'_succ, List.flatMap_cons]
      refine emits_trans ?_ r_post
      simp only [Emits, v2_post, v1_post, List.append_assoc, List.cons_append, List.nil_append,
        List.append_cancel_left_eq]
      apply exists_wf
      · have hj4 : j.val < 4 ∨ ¬ j.val < 4 := by omega
        have hm : j.val % 4 = 0 ∨ j.val % 4 = 1 ∨ j.val % 4 = 2 ∨ j.val % 4 = 3 := by omega
        simp only [toWf, List.attach_cons, List.attach_nil, List.map_cons, List.map_nil, lnsymOf,
          stubEntry, movz, bImm, movBv, hwBv, sfBv, rb16, bitBv, List.cons.injEq, and_true]
        refine ⟨?_, ?_⟩
        · congr 3
          apply BitVec.eq_of_toNat_eq
          rcases hm with h' | h' | h' | h' <;> simp [h'] at n_post ⊢ <;> simp [n_post]
        · congr 3
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ofNatLT, off26_toNat _ _ (by omega) (by split <;> omega), i3_post, i2_post,
            i1_post]
          by_cases hc : j.val < 4 <;> simp only [hc, ite_true, ite_false] <;>
            first | omega | (exfalso; scalar_tac)
      · simp [encode.Inst.WF]; scalar_tac

set_option maxHeartbeats 4000000 in
theorem emit_slow_link (near : Bool) (s : module.StubOffsets) (hs : templates.stub_offsets = ok s)
    (hP : (s.panic.bv - (s.mem_slow.bv + 216#64)).toNat % 4 = 0 ∧
      ((s.panic.bv - (s.mem_slow.bv + 216#64)).toNat + 2 ^ 20) % 2 ^ 64 < 2 ^ 21)
    (hE : (s.exit.bv - (s.mem_slow.bv + 232#64)).toNat % 4 = 0 ∧
      ((s.exit.bv - (s.mem_slow.bv + 232#64)).toNat + 2 ^ 27) % 2 ^ 64 < 2 ^ 28) :
    templates.mem.emit_slow near ⦃ w => ∃ (pF : BitVec 19) (eF : BitVec 26),
      Emits (alloc.vec.Vec.new encode.Inst) w (slowStub pF eF) ∧
      BitVec.signExtend 64 (pF ++ 0#2) = s.panic.bv - (s.mem_slow.bv + 216#64) ∧
      BitVec.signExtend 64 (eF ++ 0#2) = s.exit.bv - (s.mem_slow.bv + 232#64) ⦄ := by
  unfold templates.mem.emit_slow
  rw [hs, bind_ok]
  step with emit_slow_loop_link (alloc.vec.Vec.new encode.Inst) 0#u32 (by simp) (by simp) as ⟨v, hv⟩
  have lv : v.val.length = 16 := by rw [emits_len hv]; simp [stubEntry, List.range'_succ]
  simp only [templates.mem.movw, templates.mem.add_imm, templates.mem.add_reg, templates.mem.ldst,
    templates.mem.orr, templates.mem.lsr_imm, templates.mem.cbz_w, templates.mem.b,
    templates.mem.cmp_imm, bind_ok]
  step* <;> first | (simp_all [chkInsts]; scalar_tac) | (simp [*, chkInsts]; done) | skip
  have hi31 : i31.bv = s.mem_slow.bv + 216#64 := by
    rw [i31_post, core.num.U64.wrapping_add_bv_eq]; congr 1
    apply BitVec.eq_of_toNat_eq; simp [i30_post]
  obtain ⟨pi, rfl⟩ := Option.isSome_iff_exists.mp (o_post.mpr (by rw [hi31]; exact hP))
  obtain ⟨hpi, hpe⟩ := o_post1 pi rfl
  step* <;> first | (simp_all [chkInsts]; scalar_tac) | (simp [*, chkInsts]; scalar_tac) | skip
  all_goals
    have hi36 : i36.bv = s.mem_slow.bv + 232#64 := by
      rw [i36_post, core.num.U64.wrapping_add_bv_eq]; congr 1
      apply BitVec.eq_of_toNat_eq; simp [i35_post]
    have hsome := o1_post.mpr (by rw [hi36]; exact hE)
    obtain ⟨ei, hei_eq⟩ := Option.isSome_iff_exists.mp hsome
    obtain ⟨hei, hee⟩ := o1_post1 ei hei_eq
  all_goals first | (exfalso; subst_vars; simp at hei_eq; done) | skip
  subst_vars
  simp only [Option.some.injEq] at hei_eq
  subst hei_eq
  refine ⟨BitVec.ofNatLT pi.val hpi, BitVec.ofNatLT imm26.val hei, ?_, ?_, ?_⟩
  · rw [slowStub, List.range_eq_range']; simp only [List.append_assoc]
    refine emits_trans (by simpa using hv) ?_
    simp only [Emits, *, chkInsts, List.append_assoc, List.cons_append, List.nil_append,
      List.append_cancel_left_eq, Bool.false_eq_true, ite_true, ite_false]
    apply exists_wf
    · simp [toWf, lnsymOf, commonR, commonW, excCode, movz, movk, movBv, hwBv, sfBv, rb13, rb14,
        rb15, rb16, rb17, rb20, rb21, rb30, rb31, imm6_zero, imm2_zero, imm19_zero, templates.mem.ZR,
        templates.mem.LINK, templates.mem.MEM_BASE, templates.mem.PERM_BASE, addRegW, addImm,
        addImmW, subImmW, cmpImm, logReg, logicBv, shiftBv, addShiftBv, orrShift, orrLsl, ldstReg,
        ldstBv, sizeBv, extendBv, cbzW, cbnzW, bCond, condBv, bImm, retReg, brBv, bitBv, linkReg,
        memBaseReg, permBaseReg]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply BitVec.eq_of_toNat_eq <;>
        rw [BitVec.toNat_ofNatLT] <;>
        first
        | (rw [off19_toNat _ _ (by norm_num) (by norm_num)]; omega)
        | (rw [off26_toNat _ _ (by norm_num) (by norm_num)]; omega)
    · simp [encode.Inst.WF, imm6_zero]; scalar_tac
  · rw [ofNatLT_val, ← hpe, hi31]; simp
  · rw [ofNatLT_val, ← hee, hi36]; simp

end stub

/-! ## Closing the stub-blob hypotheses with the stub group's facts (`MiscRust`) -/

noncomputable section
open Refines.JamRecompArm64

theorem bytesOf_eq (ws : List WfInst) (v : alloc.vec.Vec encode.Inst)
    (hv : v.val = [] ++ ws.map Subtype.val) :
    bytesOf v = (ws.map encW).flatMap Recomp.Arm64.leBytes := by
  simp only [bytesOf, hv, List.nil_append]; simp [encW, List.flatMap_map]; rfl

/-- The slow path as the backend emits it: its instructions, branch fields and bytes. -/
theorem slow_facts (L : Layout) : ∃ (v : alloc.vec.Vec encode.Inst) (ws : List WfInst)
    (pF : BitVec 19) (eF : BitVec 26),
    templates.mem.emit_slow (nearOf L) = ok v ∧
    bytesOf v = (ws.map encW).flatMap Recomp.Arm64.leBytes ∧ ws.map lnsymOf = slowStub pF eF ∧
    BitVec.signExtend 64 (pF ++ 0#2) = 64#64 - (156#64 + 216#64) ∧
    BitVec.signExtend 64 (eF ++ 0#2) = 76#64 - (156#64 + 232#64) := by
  have hr := MiscRust.stub_offsets_slow_ranges _ MiscRust.stub_offsets_dispatch
  obtain ⟨v, hv, pF, eF, ⟨ws, hws, hm⟩, hp, he⟩ := spec_eq_ok' (emit_slow_link (nearOf L) _
    MiscRust.stub_offsets_dispatch hr.1 hr.2)
  exact ⟨v, ws, pF, eF, hv, bytesOf_eq ws v hws, hm, hp, he⟩

theorem slow_bytes_length (L : Layout) (v : alloc.vec.Vec encode.Inst)
    (hv : templates.mem.emit_slow (nearOf L) = ok v) : (bytesOf v).length = 4 * 59 := by
  obtain ⟨v', ws, pF, eF, hv', hb, hm, -, -⟩ := slow_facts L
  rw [hv] at hv'; cases ok_inj hv'
  rw [hb, length_flatMap_leBytes, List.length_map]
  have := congrArg List.length hm; simp only [List.length_map, slowStub_length] at this; omega

/-- **`hin` holds**: every slow-path entry is a code address (4-aligned). -/
theorem mem_hin (L : Layout) (hst : L.CodeHas (arm64Backend.stubBase L) (arm64Backend.stubs L))
    (hx : ExitOutsideCode L) (_hsb : L.InCode (arm64Backend.stubBase L)) (n : Nat) (w : Bool) :
    L.InCode (memSlowEntry L n w) := by
  obtain ⟨v, _, _, _, hv, -⟩ := slow_facts L
  have h := MiscRust.slow_inCode L hst hx v hv (2 * slowIndex n w)
    (by rw [slow_bytes_length L v hv]; have := slowIndex_lt n w; omega)
  simpa [memSlowEntry, slowEntryAt, show 8 * slowIndex n w = 4 * (2 * slowIndex n w) by ring] using h

/-- **`hslow` holds**: the slow-path entries meet `SlowPathOK`, by `slowPathOK_holds` with the
    stub group's placement, panic and exit facts. -/
theorem mem_hslow (L : Layout) (hst : L.CodeHas (arm64Backend.stubBase L) (arm64Backend.stubs L))
    (hx : ExitOutsideCode L) (hd : LayoutDisjoint L) (_hsb : L.InCode (arm64Backend.stubBase L)) :
    SlowPathOK L (memSlowEntry L) := by
  obtain ⟨v, ws, pF, eF, hv, hb, hm, hp, he⟩ := slow_facts L
  have hms : stubsConst.mem_slow.bv = 156#64 := by rw [MiscRust.stubsConst_eq]; rfl
  have F : StubFacts L (L.codeBase + stubsConst.mem_slow.bv) pF eF (L.codeBase + 64#64)
      (L.codeBase + 76#64) := {
    code := fun s hF => by
      obtain ⟨v', hv', hc⟩ := MiscRust.slow_codeAt L hst hx s hF
      rw [hv] at hv'; cases ok_inj hv'
      rw [hb] at hc
      have := asmAt_of_codeAt lnsymOf encW encW_dec hc
      rwa [hm] at this
    hP := by
      rw [hp, hms]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_add,
        BitVec.toNat_ofNat]; have := L.codeBase.isLt; omega
    hE := by
      rw [he, hms]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_add,
        BitVec.toNat_ofNat]; have := L.codeBase.isLt; omega
    panic := MiscRust.panicOK_holds L hst hx hd
    exit := MiscRust.exitOK_holds L hst hx hd
    disj := hd
    noexit := fun k hk => by
      obtain ⟨v', hv', hc⟩ := MiscRust.slow_codeHas L hst hx
      rw [hv] at hv'; cases ok_inj hv'
      exact exitClear hc hx k (by rw [slow_bytes_length L v hv]; omega) }
  exact slowPathOK_holds F

/-- **The memory templates meet the frozen interface, with no hypotheses**: `TemplateOKOn` for
    the 30 memory rows and the real backend, the stub-blob facts discharged by the stub group's
    lemmas (`MiscRust`). -/
theorem mem_templateOK_closed : TemplateOKOn arm64Backend (fun ins => Spec.Pvm.isMemRow ins = true) :=
  mem_templateOKOn_isMemRow mem_hslow mem_hin

end
