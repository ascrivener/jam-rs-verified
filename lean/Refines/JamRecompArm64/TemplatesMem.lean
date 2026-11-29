import Generated.JamRecompArm64.Funs
import Refines.JamRecompArm64.Encode
import Bridge.JamPvm.Instr

/-!
# The memory templates' interface facts (template group 2b, `templates/mem.rs`)

What the compiler's proof needs from `templates.mem` (see `Templates.lean`), for the real code:

* `len_le`: `len` returns `n` with `1 ≤ n ≤ 30`; `len_mono`: the near form is never longer;
* `emit_len`: `emit` returns exactly `len` instructions (via `emit_acc_spec`: `emit_acc` returns
  `accLen a near` instructions, the sum of the parts' lengths, mirroring Lean `memCode`);
* `slow_len_eq`, `emit_slow_spec`: the slow path is 59 instructions.

The helper specs also give values (`chunk`, `gpr`, `size_of`, `slow_index`, `acc_w`, `off19`,
`off26`, `entry_width`, `chk`, `imm*_offset`). That the emitted instructions are the ones of
`Recomp.Arm64.Mem.memCode` / `slowStub` needs LNSym, so it is proved in `lean-isa`
(`RecompArm64/Templates/MemLink.lean`: `emit_acc_link`, `emit_slow_link`, `mem_templateOKOn`).
-/

namespace Refines.JamRecompArm64.Mem
open Aeneas Aeneas.Std Result jam_recomp_arm64 WP

/-- A total-correctness spec gives the value (as `Templates.spec_eq_ok`). -/
theorem spec_eq_ok' {α : Type} {m : Result α} {p : α → Prop} (h : m ⦃ p ⦄) : ∃ v, m = ok v ∧ p v := by
  cases m using Result.cases with
  | ret r => exact ⟨r, rfl, (spec_ok r).mp h⟩
  | vis i k => exact ((spec_vis i k).mp h).elim
  | div => exact (spec_div.mp h).elim

/-! ### The length functions -/

/-- Lengths of the parts, as functions of the access. -/
def valL (a : templates.mem.Acc) : Nat := match a.kind with | .StoreImm _ => 4 | _ => 0
def addrL (a : templates.mem.Acc) : Nat := match a.base with | some _ => 3 | none => 2
def checkL (a : templates.mem.Acc) : Nat := if a.n.val = 1 then 0 else 4
def permL (a : templates.mem.Acc) : Nat := match a.kind with | .Load _ _ => 3 | _ => 4
def argL (a : templates.mem.Acc) : Nat := match a.kind with | .StoreReg _ => 1 | _ => 0
def callL (near : Bool) : Nat := if near then 1 else 8
def fixL (a : templates.mem.Acc) : Nat :=
  match a.kind with | .Load _ false => 1 | .Load _ true => 2 | _ => 0
/-- The template length (Lean `(memCode near _ _ _ acc).length`). -/
def accLen (a : templates.mem.Acc) (near : Bool) : Nat :=
  valL a + addrL a + checkL a + permL a + 2 + (2 + argL a + callL near + fixL a)

theorem valL_le (a : templates.mem.Acc) : valL a ≤ 4 := by
  unfold valL; split <;> omega
theorem addrL_bd (a : templates.mem.Acc) : 2 ≤ addrL a ∧ addrL a ≤ 3 := by
  unfold addrL; split <;> omega
theorem checkL_le (a : templates.mem.Acc) : checkL a ≤ 4 := by
  unfold checkL; split <;> omega
theorem permL_bd (a : templates.mem.Acc) : 3 ≤ permL a ∧ permL a ≤ 4 := by
  unfold permL; split <;> omega
theorem argL_le (a : templates.mem.Acc) : argL a ≤ 1 := by
  unfold argL; split <;> omega
theorem callL_bd (near : Bool) : 1 ≤ callL near ∧ callL near ≤ 8 := by
  unfold callL; split <;> omega
theorem fixL_le (a : templates.mem.Acc) : fixL a ≤ 2 := by
  unfold fixL; split <;> omega


@[step] theorem imm12_lit (v : U16) (h : v.val < 2 ^ 12) : encode.Imm12.lit v ⦃ r => r = v ⦄ := by
  rw [Encode.Imm12_lit_spec v h]; exact (spec_ok _).mpr rfl
@[step] theorem imm19_lit (v : U32) (h : v.val < 2 ^ 19) : encode.Imm19.lit v ⦃ r => r = v ⦄ := by
  rw [Encode.Imm19_lit_spec v h]; exact (spec_ok _).mpr rfl
@[step] theorem imm26_lit (v : U32) (h : v.val < 2 ^ 26) : encode.Imm26.lit v ⦃ r => r = v ⦄ := by
  rw [Encode.Imm26_lit_spec v h]; exact (spec_ok _).mpr rfl
@[step] theorem imm6_lit (v : U8) (h : v.val < 2 ^ 6) : encode.Imm6.lit v ⦃ r => r = v ⦄ := by
  rw [Encode.Imm6_lit_spec v h]; exact (spec_ok _).mpr rfl

@[step] theorem chunk_spec (v : U64) (k : U32) (hk : k.val < 4) :
    templates.mem.chunk v k ⦃ r => r.bv = v.bv.extractLsb' (16 * k.val) 16 ⦄ := by
  unfold templates.mem.chunk
  step*
  apply BitVec.eq_of_toNat_eq
  have h2 : i2.val = i1.val % 2 ^ 16 := by
    rw [i2_post, UScalar.val_and, show (65535#u64).val = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  simp only [U16.bv, UScalar.bv_toNat, UScalar.cast_val_eq, UScalarTy.numBits, BitVec.extractLsb'_toNat, h2, i1_post, i_post]
  rw [Nat.mod_mod_of_dvd _ (by norm_num)]

/-- The size field's code (Lean `sizeOf`). -/
def sizeCode (n : Nat) : Nat := if n = 1 then 0 else if n = 2 then 1 else if n = 4 then 2 else 3

/-- The slow-path entry index (Lean `slowIndex`). -/
def slowIdx (n : Nat) (w : Bool) : Nat := sizeCode n + (if w then 4 else 0)

@[step] theorem gpr_spec (r : jam_pvm.instr.Reg) : templates.mem.gpr r ⦃ g =>
    Encode.regBv g = BitVec.ofNat 5 (Bridge.Pvm.reg r).val ⦄ := by
  cases r <;> simp [templates.mem.gpr] <;> rfl
@[step] theorem size_of_spec (n : Usize) : templates.mem.size_of n ⦃ s =>
    (Encode.sizeBv s).toNat = sizeCode n.val ⦄ := by
  unfold templates.mem.size_of sizeCode; split <;> simp_all [Encode.sizeBv] <;> scalar_tac
@[step] theorem slow_index_spec (n : Usize) (w : Bool) :
    templates.mem.slow_index n w ⦃ r => r.val < 8 ∧ r.val = slowIdx n.val w ⦄ := by
  unfold templates.mem.slow_index slowIdx sizeCode; split <;> cases w <;> simp_all <;> step* <;> scalar_tac

theorem push_len {α : Type} (v : alloc.vec.Vec α) (x : α) (h : v.val.length < 2 ^ 16) :
    alloc.vec.Vec.push v x ⦃ w => w.val.length = v.val.length + 1 ⦄ :=
  spec_mono (alloc.vec.Vec.push_spec v x (by scalar_tac)) (fun w hw => by simp [hw])

@[step] theorem far_jump_spec (v : alloc.vec.Vec encode.Inst) (f t : U64) (h : v.val.length < 2 ^ 15) :
    templates.mem.far_jump v f t ⦃ w => w.val.length = v.val.length + 7 ⦄ := by
  unfold templates.mem.far_jump
  simp only [templates.mem.movw, templates.mem.add_reg, bind_ok]
  step* <;> simp_all <;> scalar_tac

@[step] theorem call_spec (v : alloc.vec.Vec encode.Inst) (near : Bool) (f t : U64)
    (h : v.val.length < 2 ^ 14) :
    templates.mem.call v near f t ⦃ w => w.val.length = v.val.length + callL near ⦄ := by
  unfold templates.mem.call callL
  cases near
  · simp only [Bool.false_eq_true, reduceIte]
    step* <;> simp_all <;> scalar_tac
  · obtain ⟨r, hr, -⟩ := Encode.imm26_offset_spec f t
    simp only [reduceIte, hr, bind_ok]
    cases r <;> simp only [] <;> step* <;> simp_all

section parts
variable (v : alloc.vec.Vec encode.Inst) (a : templates.mem.Acc) (h : v.val.length < 2 ^ 14)
include h

local macro "parts" : tactic => `(tactic|
  ((try simp only [templates.mem.movw, templates.mem.add_imm, templates.mem.eor, templates.mem.add_reg,
    templates.mem.cmp_imm, templates.mem.lsr_imm, templates.mem.orr, templates.mem.ldst, templates.mem.cbz_w,
    templates.mem.b, bind_ok])
   step* <;> first | scalar_tac | (simp_all; scalar_tac) | simp_all))

@[step] theorem val_code_spec : templates.mem.val_code v a ⦃ w => w.val.length = v.val.length + valL a ⦄ := by
  obtain ⟨base, off, n, kind⟩ := a; simp only [valL]
  unfold templates.mem.val_code; rcases kind with ⟨d, sg⟩ | r | x <;> (try simp only [Bool.false_eq_true, ↓reduceIte, ite_true, ite_false]) <;> parts

@[step] theorem addr_code_spec : templates.mem.addr_code v a ⦃ w => w.val.length = v.val.length + addrL a ⦄ := by
  obtain ⟨base, off, n, kind⟩ := a; simp only [addrL]
  unfold templates.mem.addr_code; rcases base with _ | b <;> (try simp only [Bool.false_eq_true, ↓reduceIte, ite_true, ite_false]) <;> parts

@[step] theorem check_code_spec (δ : U32) (hδ : δ.val < 2 ^ 19)
    (hn : a.n.val = 1 ∨ a.n.val = 2 ∨ a.n.val = 4 ∨ a.n.val = 8) :
    templates.mem.check_code v a δ ⦃ w => w.val.length = v.val.length + checkL a ⦄ := by
  obtain ⟨base, off, n, kind⟩ := a; simp only [checkL]
  unfold templates.mem.check_code
  by_cases h1 : n = 1#usize
  · have : n.val = 1 := by simp [h1]
    simp [h1, this]
  · have : n.val ≠ 1 := fun e => h1 (UScalar.eq_of_val_eq (by simp [e]))
    simp only [bne_iff_ne, ne_eq, h1, not_false_eq_true, decide_true, reduceIte, this]
    parts

@[step] theorem perm_code_spec (δ : U32) (hδ : δ.val < 2 ^ 19) :
    templates.mem.perm_code v a δ ⦃ w => w.val.length = v.val.length + permL a ⦄ := by
  obtain ⟨base, off, n, kind⟩ := a; simp only [permL]
  unfold templates.mem.perm_code
  rcases kind with ⟨d, sg⟩ | r | x <;> simp [templates.mem.acc_w] <;> parts

@[step] theorem access_code_spec (k : U32) (hk : k.val < 2 ^ 26) :
    templates.mem.access_code v a k ⦃ w => w.val.length = v.val.length + 2 ⦄ := by
  obtain ⟨base, off, n, kind⟩ := a
  unfold templates.mem.access_code
  rcases kind with ⟨d, sg⟩ | r | x <;> (try cases sg) <;> (try simp only [Bool.false_eq_true, ↓reduceIte, ite_true, ite_false]) <;> parts

@[step] theorem slow_head_spec (i : U32) : templates.mem.slow_head v a i ⦃ w => w.val.length =
    v.val.length + 2 + argL a ⦄ := by
  obtain ⟨base, off, n, kind⟩ := a; simp only [argL]
  unfold templates.mem.slow_head
  rcases kind with ⟨d, sg⟩ | r | x <;> (try simp only [Bool.false_eq_true, ↓reduceIte, ite_true, ite_false]) <;> parts

@[step] theorem fix_code_spec (hn : a.n.val = 1 ∨ a.n.val = 2 ∨ a.n.val = 4 ∨ a.n.val = 8) :
    templates.mem.fix_code v a ⦃ w => w.val.length = v.val.length + fixL a ⦄ := by
  obtain ⟨base, off, n, kind⟩ := a; simp only [fixL]
  unfold templates.mem.fix_code
  rcases kind with ⟨d, sg⟩ | r | x <;> (try cases sg) <;> (try simp only [Bool.false_eq_true, ↓reduceIte, ite_true, ite_false]) <;> parts
end parts

@[step] theorem val_len_spec (a : templates.mem.Acc) :
    templates.mem.val_len a ⦃ r => r.val = valL a ∧ r.val ≤ 4 ⦄ := by
  unfold templates.mem.val_len valL; split <;> simp_all
@[step] theorem addr_len_spec (a : templates.mem.Acc) :
    templates.mem.addr_len a ⦃ r => r.val = addrL a ∧ 2 ≤ r.val ∧ r.val ≤ 3 ⦄ := by
  unfold templates.mem.addr_len addrL; split <;> simp_all
@[step] theorem check_len_spec (a : templates.mem.Acc) :
    templates.mem.check_len a ⦃ r => r.val = checkL a ∧ r.val ≤ 4 ⦄ := by
  unfold templates.mem.check_len checkL
  by_cases h1 : a.n = 1#usize
  · have : a.n.val = 1 := by simp [h1]
    simp [h1, this]
  · have : a.n.val ≠ 1 := fun e => h1 (UScalar.eq_of_val_eq (by simp [e]))
    simp [h1, this]
@[step] theorem perm_len_spec (a : templates.mem.Acc) :
    templates.mem.perm_len a ⦃ r => r.val = permL a ∧ 3 ≤ r.val ∧ r.val ≤ 4 ⦄ := by
  obtain ⟨base, off, n, kind⟩ := a
  unfold templates.mem.perm_len permL; rcases kind with ⟨d, sg⟩ | r | x <;> simp [templates.mem.acc_w]
@[step] theorem arg_len_spec (a : templates.mem.Acc) :
    templates.mem.arg_len a ⦃ r => r.val = argL a ∧ r.val ≤ 1 ⦄ := by
  unfold templates.mem.arg_len argL; split <;> simp_all
@[step] theorem call_len_spec (near : Bool) :
    templates.mem.call_len near ⦃ r => r.val = callL near ∧ 1 ≤ r.val ∧ r.val ≤ 8 ⦄ := by
  unfold templates.mem.call_len callL; cases near <;> simp
@[step] theorem fix_len_spec (a : templates.mem.Acc) :
    templates.mem.fix_len a ⦃ r => r.val = fixL a ∧ r.val ≤ 2 ⦄ := by
  obtain ⟨base, off, n, kind⟩ := a
  unfold templates.mem.fix_len fixL; rcases kind with ⟨d, sg⟩ | r | x <;> (try cases sg) <;> simp
@[step] theorem acc_w_spec (a : templates.mem.Acc) : templates.mem.acc_w a ⦃ b => b = decide (permL a = 4) ⦄ := by
  obtain ⟨base, off, n, kind⟩ := a
  unfold templates.mem.acc_w permL; rcases kind with ⟨d, sg⟩ | r | x <;> simp

@[step] theorem fast_len_spec (a : templates.mem.Acc) : templates.mem.fast_len a ⦃ r =>
    r.val = valL a + addrL a + checkL a + permL a + 2 ⦄ := by
  unfold templates.mem.fast_len; step* <;> scalar_tac
@[step] theorem slow_part_len_spec (near : Bool) (a : templates.mem.Acc) :
    templates.mem.slow_part_len near a ⦃ r => r.val = 2 + argL a + callL near + fixL a ⦄ := by
  unfold templates.mem.slow_part_len; step* <;> scalar_tac
theorem len_acc_spec (a : templates.mem.Acc) (near : Bool) :
    templates.mem.len_acc a near ⦃ r => r.val = accLen a near ⦄ := by
  have := valL_le a; have := addrL_bd a; have := checkL_le a; have := permL_bd a
  have := argL_le a; have := callL_bd near; have := fixL_le a
  unfold templates.mem.len_acc accLen; step* <;> scalar_tac

theorem emit_acc_spec (a : templates.mem.Acc) (near : Bool) (at_ : U64) (i : U32) (ms : U64)
    (hn : a.n.val = 1 ∨ a.n.val = 2 ∨ a.n.val = 4 ∨ a.n.val = 8) :
    templates.mem.emit_acc a near at_ i ms ⦃ w => w.val.length = accLen a near ⦄ := by
  have := valL_le a; have := addrL_bd a; have := checkL_le a; have := permL_bd a
  have := argL_le a; have := callL_bd near; have := fixL_le a
  unfold templates.mem.emit_acc accLen
  step*
  all_goals scalar_tac

/-! ### The slow path -/

@[step] theorem off19_spec (fr t : U32) : templates.mem.off19 fr t ⦃ r =>
    r.val = (t.val + 2 ^ 32 - fr.val) % 2 ^ 32 % 2 ^ 19 ⦄ := by
  unfold templates.mem.off19; step*
  have hs : UScalar.size UScalarTy.U32 = 2 ^ 32 := by simp [U32.size_eq]
  have h1 : i1.val = i.val % 2 ^ 19 := by
    rw [i1_post, UScalar.val_and, show (524287#u32).val = 2 ^ 19 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have h2 : i.val = (t.val + (2 ^ 32 - fr.val)) % 2 ^ 32 := by
    rw [i_post, core.num.U32.wrapping_sub_val_eq, hs]
  rw [r_post, h1, h2]; have : fr.val < 2 ^ 32 := by scalar_tac
  omega
@[step] theorem off26_spec (fr t : U32) : templates.mem.off26 fr t ⦃ r =>
    r.val = (t.val + 2 ^ 32 - fr.val) % 2 ^ 32 % 2 ^ 26 ⦄ := by
  unfold templates.mem.off26; step*
  have hs : UScalar.size UScalarTy.U32 = 2 ^ 32 := by simp [U32.size_eq]
  have h1 : i1.val = i.val % 2 ^ 26 := by
    rw [i1_post, UScalar.val_and, show (67108863#u32).val = 2 ^ 26 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have h2 : i.val = (t.val + (2 ^ 32 - fr.val)) % 2 ^ 32 := by
    rw [i_post, core.num.U32.wrapping_sub_val_eq, hs]
  rw [r_post, h1, h2]; have : fr.val < 2 ^ 32 := by scalar_tac
  omega
@[step] theorem imm19_offset_spec' (f t : U64) : encode.imm19_offset f t ⦃ r =>
    (r.isSome ↔ (t.bv - f.bv).toNat % 4 = 0 ∧ ((t.bv - f.bv).toNat + 2^20) % 2^64 < 2^21) ∧
    ∀ i, r = some i → i.val < 2^19 ∧ f.bv + BitVec.signExtend 64 (i.bv.setWidth 19 ++ 0#2) = t.bv ⦄ := by
  obtain ⟨r, hr, h⟩ := Encode.imm19_offset_spec f t; rw [hr]; exact (spec_ok _).mpr h
@[step] theorem imm26_offset_spec' (f t : U64) : encode.imm26_offset f t ⦃ r =>
    (r.isSome ↔ (t.bv - f.bv).toNat % 4 = 0 ∧ ((t.bv - f.bv).toNat + 2^27) % 2^64 < 2^28) ∧
    ∀ i, r = some i → i.val < 2^26 ∧ f.bv + BitVec.signExtend 64 (i.bv.setWidth 26 ++ 0#2) = t.bv ⦄ := by
  obtain ⟨r, hr, h⟩ := Encode.imm26_offset_spec f t; rw [hr]; exact (spec_ok _).mpr h

theorem chk_spec (v : alloc.vec.Vec encode.Inst) (w : Bool) (src : encode.Gpr) (off : encode.Imm19)
    (h : v.val.length < 2 ^ 14) :
    templates.mem.chk v w src off ⦃ r => r.val.length = v.val.length + (if w then 4 else 3) ⦄ := by
  unfold templates.mem.chk
  cases w <;> simp only [Bool.false_eq_true, ↓reduceIte, templates.mem.lsr_imm, templates.mem.orr,
    templates.mem.ldst, templates.mem.cmp_imm, templates.mem.cbz_w, bind_ok] <;>
  step* <;> first | scalar_tac | (simp_all; scalar_tac) | simp_all
/-- The instructions of `chk` (Lean `chkCode`-like: page permission of `src` into X17). -/
def chkInsts (w : Bool) (src : encode.Gpr) (off : encode.Imm19) : List encode.Inst :=
  [.LogicalReg .X .Orr false .Lsr src 12#u8 .R31 .X17,
   .LdStReg .B .Ldr .X17 .Lsl false .X21 .X17] ++
  (if w then [.AddSubImm .X true true false 2#u16 .X17 .R31, .BCond .Ne off]
   else [.Cbz .W false off .X17])

theorem chk_val_spec (v : alloc.vec.Vec encode.Inst) (w : Bool) (src : encode.Gpr) (off : encode.Imm19)
    (h : v.val.length < 2 ^ 14) :
    templates.mem.chk v w src off ⦃ r => r.val = v.val ++ chkInsts w src off ⦄ := by
  unfold templates.mem.chk chkInsts
  cases w <;> simp only [Bool.false_eq_true, ↓reduceIte, templates.mem.lsr_imm, templates.mem.orr,
    templates.mem.ldst, templates.mem.cmp_imm, templates.mem.cbz_w, bind_ok] <;>
  step* <;> first | scalar_tac | (simp_all [templates.mem.ZR, templates.mem.PERM_BASE]) | simp_all
@[step] theorem chk_r_spec (v : alloc.vec.Vec encode.Inst) (src : encode.Gpr) (off : encode.Imm19)
    (h : v.val.length < 2 ^ 14) :
    templates.mem.chk v false src off ⦃ r => r.val.length = v.val.length + 3 ∧
      r.val = v.val ++ chkInsts false src off ⦄ :=
  spec_mono (chk_val_spec v false src off h) (fun r hr => ⟨by simp [hr, chkInsts], hr⟩)
@[step] theorem chk_w_spec (v : alloc.vec.Vec encode.Inst) (src : encode.Gpr) (off : encode.Imm19)
    (h : v.val.length < 2 ^ 14) :
    templates.mem.chk v true src off ⦃ r => r.val.length = v.val.length + 4 ∧
      r.val = v.val ++ chkInsts true src off ⦄ :=
  spec_mono (chk_val_spec v true src off h) (fun r hr => ⟨by simp [hr, chkInsts], hr⟩)

@[step] theorem entry_width_spec (j : U32) : templates.mem.entry_width j ⦃ r => r.val =
    (if j.val % 4 = 0 then 1 else if j.val % 4 = 1 then 2 else if j.val % 4 = 2 then 4 else 8) ⦄ := by
  unfold templates.mem.entry_width; step*
  all_goals
    have e : ∀ c : U32, (k = c ↔ k.val = c.val) :=
      fun c => ⟨fun h => by rw [h], fun h => UScalar.eq_of_val_eq h⟩
    simp only [e, k_post] at *
    split_ifs <;> simp_all <;> omega

theorem emit_slow_loop_spec (v : alloc.vec.Vec encode.Inst) (j : U32) (hj : j.val ≤ 8)
    (h : v.val.length + 2 * (8 - j.val) < 2 ^ 14) :
    templates.mem.emit_slow_loop v j ⦃ r => r.val.length = v.val.length + 2 * (8 - j.val) ⦄ := by
  induction hk : 8 - j.val generalizing v j with
  | zero =>
    rw [templates.mem.emit_slow_loop]
    have : ¬ j < 8#u32 := by scalar_tac
    simp only [this, ↓reduceIte]; exact (spec_ok _).mpr (by omega)
  | succ k ih =>
    rw [templates.mem.emit_slow_loop]
    have : j < 8#u32 := by scalar_tac
    simp only [this, ↓reduceIte, templates.mem.movw, templates.mem.b, bind_ok]
    step*
    split <;> step* <;> first | scalar_tac | (simp_all; scalar_tac)

set_option maxHeartbeats 4000000 in
/-- `emit_slow` returns its 59 instructions, given that the stub offsets are computed. -/
theorem emit_slow_spec (near : Bool) (s : module.StubOffsets) (hs : templates.stub_offsets = ok s) :
    templates.mem.emit_slow near ⦃ r => r.val.length = 59 ⦄ := by
  unfold templates.mem.emit_slow
  rw [hs]
  simp only [bind_ok, templates.mem.movw, templates.mem.add_imm, templates.mem.add_reg,
    templates.mem.cmp_imm, templates.mem.lsr_imm, templates.mem.orr, templates.mem.ldst, templates.mem.cbz_w,
    templates.mem.b]
  have hl : templates.mem.emit_slow_loop (alloc.vec.Vec.new encode.Inst) 0#u32 ⦃ r => r.val.length = 16 ⦄ :=
    spec_mono (emit_slow_loop_spec (alloc.vec.Vec.new encode.Inst) 0#u32 (by simp) (by simp))
      (fun r hr => by simpa using hr)
  step*
  all_goals (try scalar_tac)
  rcases o with _ | _ <;> (try simp only []) <;> step* <;> scalar_tac

/-! ### The template interface -/

/-- `acc_of` succeeds, and every access it returns has width 1, 2, 4 or 8. -/
@[step] theorem acc_of_spec (ins : jam_pvm.instr.Instr) : templates.mem.acc_of ins ⦃ o =>
    ∀ a, o = some a → a.n.val = 1 ∨ a.n.val = 2 ∨ a.n.val = 4 ∨ a.n.val = 8 ⦄ := by
  unfold templates.mem.acc_of
  cases ins with
  | TwoImm op x y => cases op <;> simp [templates.mem.mk, templates.mem.two_imm_width]
  | RegImm op r x => cases op <;> simp [templates.mem.mk]
  | RegTwoImm op r x y => cases op <;> simp [templates.mem.mk, templates.mem.reg_two_imm_width]
  | TwoRegImm op r b x => cases op <;> simp [templates.mem.mk]
  | _ => simp

theorem len_spec (ins : jam_pvm.instr.Instr) (near : Bool) : templates.mem.len ins near ⦃ n =>
    (∀ a, templates.mem.acc_of ins = ok (some a) → n.val = accLen a near) ∧
    (templates.mem.acc_of ins = ok none → n.val = 1) ⦄ := by
  unfold templates.mem.len
  obtain ⟨o, ho, -⟩ := spec_eq_ok' (acc_of_spec ins)
  rw [ho]; simp only [bind_ok]
  rcases o with _ | a
  · simp
  · apply spec_mono (len_acc_spec a near); intro r hr; simp [hr]

theorem accLen_le (a : templates.mem.Acc) (near : Bool) : accLen a near ≤ 30 := by
  have := valL_le a; have := addrL_bd a; have := checkL_le a; have := permL_bd a
  have := argL_le a; have := callL_bd near; have := fixL_le a
  unfold accLen; omega

theorem accLen_mono (a : templates.mem.Acc) : accLen a true ≤ accLen a false := by
  unfold accLen callL; simp

/-- `len` succeeds, with at most 30 instructions, at least 1, and the near form is never longer. -/
theorem len_eq (ins : jam_pvm.instr.Instr) (near : Bool) :
    ∃ n, templates.mem.len ins near = ok n ∧
      (∀ a, templates.mem.acc_of ins = ok (some a) → n.val = accLen a near) ∧
      (templates.mem.acc_of ins = ok none → n.val = 1) :=
  spec_eq_ok' (len_spec ins near)

theorem len_le (ins : jam_pvm.instr.Instr) (near : Bool) (n : Usize)
    (hn : templates.mem.len ins near = ok n) : 1 ≤ n.val ∧ n.val ≤ 30 := by
  obtain ⟨m, hm, h1, h2⟩ := len_eq ins near
  rw [hm] at hn; obtain rfl := Result.ok_injective hn
  obtain ⟨o, ho, -⟩ := spec_eq_ok' (acc_of_spec ins)
  rcases o with _ | a
  · rw [h2 ho]; omega
  · rw [h1 a ho]; have := accLen_le a near; unfold accLen at *; omega

theorem len_mono (ins : jam_pvm.instr.Instr) (a b : Usize)
    (ha : templates.mem.len ins true = ok a) (hb : templates.mem.len ins false = ok b) :
    a.val ≤ b.val := by
  obtain ⟨m, hm, h1, h2⟩ := len_eq ins true
  obtain ⟨m', hm', h1', h2'⟩ := len_eq ins false
  rw [hm] at ha; rw [hm'] at hb
  obtain rfl := Result.ok_injective ha; obtain rfl := Result.ok_injective hb
  obtain ⟨o, ho, -⟩ := spec_eq_ok' (acc_of_spec ins)
  rcases o with _ | x
  · rw [h2 ho, h2' ho]
  · rw [h1 x ho, h1' x ho]; exact accLen_mono x

theorem emit_len (ins : jam_pvm.instr.Instr) (cx : module.EmitCtx) (n : Usize)
    (hn : templates.mem.len ins cx.near = ok n) :
    templates.mem.emit ins cx ⦃ xs => xs.val.length = n.val ⦄ := by
  obtain ⟨m, hm, h1, h2⟩ := len_eq ins cx.near
  rw [hm] at hn; obtain rfl := Result.ok_injective hn
  obtain ⟨o, ho, hw⟩ := spec_eq_ok' (acc_of_spec ins)
  unfold templates.mem.emit
  rw [ho]; simp only [bind_ok]
  rcases o with _ | a
  · simp only []
    apply spec_mono (alloc.vec.Vec.push_spec _ _ (by simp; scalar_tac))
    intro v hv; simp [hv, h2 ho]
  · simp only []
    apply spec_mono (emit_acc_spec a cx.near cx.at cx.i cx.stubs.mem_slow (hw a rfl))
    intro v hv; rw [hv, h1 a ho]

theorem slow_len_eq : templates.mem.slow_len = ok 59#usize := rfl

end Refines.JamRecompArm64.Mem
