import Generated.JamRecompArm64.Funs
import Refines.JamRecompArm64.Encode

/-!
# The stub group's Rust (`templates/misc.rs`), evaluated

The charge sequence and the stubs are straight-line Rust, so their Aeneas translations evaluate to
fixed instruction lists:

* `emit_stubs_eq`: `emit_stubs near` returns `stubsList` (39 instructions: entry, panic, exit).
* `emit_charge_eq`: `emit_charge cost cx` returns `chargeList` of the cost's and the index's
  16-bit pieces and the two jumps.
* `charge_len_eq`, `stubs_len_eq`, `stub_offsets_eq`: the lengths and offsets.

These are what the compiler's interface lemmas (`Templates.lean`) and the link to the
assembly-level proofs (`lean-isa/RecompArm64/Templates/MiscRust.lean`) use.
-/

namespace Refines.JamRecompArm64.Misc

open Aeneas Aeneas.Std Result jam_recomp_arm64

/-- Pushing onto a short vector. -/
theorem push_ok {α : Type} (v : alloc.vec.Vec α) (x : α) (h : v.val.length < 2 ^ 16) :
    alloc.vec.Vec.push v x = ok (alloc.vec.Vec.from (v.val ++ [x]) (by simp; scalar_tac)) := by
  have hs := alloc.vec.Vec.push_spec v x (by scalar_tac)
  cases hm : alloc.vec.Vec.push v x using Result.cases with
  | ret r =>
    rw [hm] at hs
    have := (WP.spec_ok r).mp hs
    congr 1; ext1; simp [this]
  | vis i k => rw [hm] at hs; exact ((WP.spec_vis i k).mp hs).elim
  | div => rw [hm] at hs; exact (WP.spec_div.mp hs).elim

theorem push_from {α : Type} (l : List α) (h : l.length ≤ Usize.max) (x : α)
    (hl : l.length < 2 ^ 16) :
    alloc.vec.Vec.push (alloc.vec.Vec.from l h) x =
      ok (alloc.vec.Vec.from (l ++ [x]) (by simp; scalar_tac)) := by
  rw [push_ok _ _ (by simpa using hl)]; simp [alloc.vec.Vec.from_val]

theorem new_from {α : Type} : alloc.vec.Vec.new α = alloc.vec.Vec.from [] (by simp) := rfl

/-- 64-bit `LDR`/`STR Xt, [X23, #8·w]`. -/
def ctxI (op : encode.LdStOp) (w : Std.U16) (rt : encode.Gpr) : encode.Inst :=
  .LdStImm .X op w .X23 rt

def movI (op : encode.MovOp) (hw : encode.Hw) (imm : Std.U16) (rd : encode.Gpr) : encode.Inst :=
  .MovWide .X op hw imm rd

theorem cast16_32 (w : Std.U16) : UScalar.cast UScalarTy.U16 (UScalar.cast UScalarTy.U32 w) = w := by
  apply UScalar.eq_of_val_eq; simp [UScalar.cast_val_eq]

theorem ctx_word_eq (op : encode.LdStOp) (w : Std.U16) (hw : w.val < 4096) (rt : encode.Gpr) :
    templates.misc.ctx_word op w rt = ok (ctxI op w rt) := by
  simp only [templates.misc.ctx_word, encode.Imm12.new, lift, bind_ok]
  rw [ite_eq_left_iff.mpr (fun h => absurd (by scalar_tac) h)]; simp [cast16_32, ctxI]

/-- The entry stub (offset 0). -/
def callList : List encode.Inst :=
  [ctxI .Ldr 3#u16 .X19, ctxI .Ldr 5#u16 .X0, ctxI .Ldr 6#u16 .X1, ctxI .Ldr 7#u16 .X2, ctxI .Ldr 8#u16 .X3,
   ctxI .Ldr 9#u16 .X4, ctxI .Ldr 10#u16 .X5, ctxI .Ldr 11#u16 .X6, ctxI .Ldr 12#u16 .X7, ctxI .Ldr 13#u16 .X8,
   ctxI .Ldr 14#u16 .X9, ctxI .Ldr 15#u16 .X10, ctxI .Ldr 16#u16 .X11, ctxI .Ldr 17#u16 .X12,
   ctxI .Ldr 18#u16 .X16, .BrReg .Br .X16]

/-- The panic stub (offset 64); it falls into the exit stub. -/
def panicList : List encode.Inst :=
  [movI .Movz .H0 2#u16 .X13, movI .Movz .H0 0#u16 .X14, movI .Movz .H0 0#u16 .X15]

/-- The exit stub (offset 76). -/
def exitList : List encode.Inst :=
  [ctxI .Str 0#u16 .X13, ctxI .Str 1#u16 .X14, ctxI .Str 2#u16 .X15, ctxI .Str 3#u16 .X19,
   .Bitfield .X .Ubfm true 2#u8 63#u8 .X13 .X14, ctxI .Str 4#u16 .X14,
   ctxI .Str 5#u16 .X0, ctxI .Str 6#u16 .X1, ctxI .Str 7#u16 .X2, ctxI .Str 8#u16 .X3,
   ctxI .Str 9#u16 .X4, ctxI .Str 10#u16 .X5, ctxI .Str 11#u16 .X6, ctxI .Str 12#u16 .X7, ctxI .Str 13#u16 .X8,
   ctxI .Str 14#u16 .X9, ctxI .Str 15#u16 .X10, ctxI .Str 16#u16 .X11, ctxI .Str 17#u16 .X12,
   .BrReg .Br .X24]

def stubsList : List encode.Inst := callList ++ panicList ++ exitList

theorem emit_stubs_eq (near : Bool) :
    ∃ h, templates.misc.emit_stubs near = ok (alloc.vec.Vec.from stubsList h) := by
  refine ⟨by simp [stubsList, callList, panicList, exitList]; scalar_tac, ?_⟩
  simp (disch := decide) only [templates.misc.emit_stubs, ctx_word_eq, templates.misc.mov_wide,
    encode.Imm6.lit, massert, bind_ok]
  simp only [show (2#u8 : Std.U8) < 64#u8 by decide, show (63#u8 : Std.U8) < 64#u8 by decide,
    ↓reduceIte, bind_ok]
  rw [new_from]
  simp (disch := simp) only [push_from, bind_ok, List.nil_append, List.cons_append]
  rfl

/-! ## The charge sequence -/

/-- The jump `jump_to` emits from `f` to `t`: `B` by the word offset (near), or the far form. -/
def JumpList (near : Bool) (f t : Std.U64) (xs : List encode.Inst) : Prop :=
  if near then
    ∃ imm : encode.Imm26, xs = [.B false imm] ∧ imm.val = ((t.bv - f.bv).toNat / 4) % 2 ^ 26
  else
    ∃ c0 c1 c2 c3 : Std.U16,
      xs = [encode.Inst.Adr false 0#u8 0#u32 .X16, .MovWide .X .Movz .H0 c0 .X17,
        .MovWide .X .Movk .H1 c1 .X17, .MovWide .X .Movk .H2 c2 .X17,
        .MovWide .X .Movk .H3 c3 .X17, .AddSubReg .X false false .Lsl .X17 0#u8 .X16 .X16,
        .BrReg .Br .X16] ∧
      c0.bv = (t.bv - f.bv).extractLsb' 0 16 ∧ c1.bv = (t.bv - f.bv).extractLsb' 16 16 ∧
      c2.bv = (t.bv - f.bv).extractLsb' 32 16 ∧ c3.bv = (t.bv - f.bv).extractLsb' 48 16

theorem JumpList.length {near : Bool} {f t : Std.U64} {xs : List encode.Inst}
    (h : JumpList near f t xs) : xs.length = if near then 1 else 7 := by
  unfold JumpList at h
  split at h
  · obtain ⟨_, rfl, -⟩ := h; simp [*]
  · obtain ⟨_, _, _, _, rfl, -⟩ := h; simp [*]

theorem cast_mask26_val (x : Std.U64) :
    (UScalar.cast UScalarTy.U32 (x &&& 67108863#u64)).val = x.val % 2 ^ 26 := by
  simp only [UScalar.cast_val_eq, UScalar.val_and]
  rw [show (67108863#u64).val = 2 ^ 26 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  simp [UScalarTy.numBits]; omega

theorem b_to_eq (f t : Std.U64) : ∃ imm : encode.Imm26,
    templates.misc.b_to f t = ok (.B false imm) ∧
      imm.val = ((t.bv - f.bv).toNat / 4) % 2 ^ 26 := by
  simp (disch := first | decide | scalar_tac) only [templates.misc.b_to, lift, bind_ok,
    Encode.shr64_spec, encode.Imm26.new]
  split
  · simp only [bind_ok, ok.injEq, encode.Inst.B.injEq, true_and, exists_eq_left']
    rw [cast_mask26_val]
    simp only [UScalar.val, core.num.U64.wrapping_sub_bv_eq, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, BitVec.toNat_sub]
    simp
  · rename_i h; exfalso; apply h
    have := cast_mask26_val ⟨(core.num.U64.wrapping_sub t f).bv >>> I32.toNat 2#i32⟩
    have h2 : ∀ n : Nat, n % 2 ^ 26 < 67108864 := fun n => Nat.mod_lt _ (by decide)
    scalar_tac

theorem index_eq {α : Type} {n : Usize} (a : Aeneas.Std.Array α n) (k : Usize)
    (hk : k.val < a.val.length) : Aeneas.Std.Array.index_usize a k = ok (a.val[k.val]) := by
  have hs := Aeneas.Std.Array.index_usize_spec a k hk
  cases hm : Aeneas.Std.Array.index_usize a k using Result.cases with
  | ret r => rw [hm] at hs; rw [(WP.spec_ok r).mp hs]
  | vis i k => rw [hm] at hs; exact ((WP.spec_vis i k).mp hs).elim
  | div => rw [hm] at hs; exact (WP.spec_div.mp hs).elim

theorem jump_to_eq (l : List encode.Inst) (h : l.length ≤ Usize.max) (near : Bool) (f t : Std.U64)
    (hl : l.length + 7 < 2 ^ 16) :
    ∃ xs h', JumpList near f t xs ∧
      templates.misc.jump_to (alloc.vec.Vec.from l h) near f t =
        ok (alloc.vec.Vec.from (l ++ xs) h') := by
  cases near
  · obtain ⟨a, c0, c1, c2, c3, ha, hv, e0, e1, e2, e3⟩ := Encode.jump_far_spec f t
    refine ⟨_, by simp; scalar_tac, ⟨c0, c1, c2, c3, rfl, e0, e1, e2, e3⟩, ?_⟩
    simp (disch := first | decide | (simp [hv]) | (simp; omega)) only [templates.misc.jump_to, ha,
      bind_ok, Bool.false_eq_true, ↓reduceIte, index_eq]
    simp only [hv]
    simp (disch := (simp; omega)) only [push_from, bind_ok, List.getElem_cons_zero,
      List.getElem_cons_succ, List.append_assoc, List.cons_append, List.nil_append]
    rfl
  · obtain ⟨imm, hb, hv⟩ := b_to_eq f t
    refine ⟨_, by simp; scalar_tac, ⟨imm, rfl, hv⟩, ?_⟩
    simp (disch := (simp; omega)) only [templates.misc.jump_to, hb, bind_ok, ↓reduceIte, push_from]

/-- The charge sequence before its first jump: the cost into X13, `CMP X19, X13`,
    `B.LO` by `bw` words, `SUB X19, X19, X13`. -/
def chargeHead (c0 c1 c2 c3 : Std.U16) (bw : encode.Imm19) : List encode.Inst :=
  [movI .Movz .H0 c0 .X13, movI .Movk .H1 c1 .X13, movI .Movk .H2 c2 .X13, movI .Movk .H3 c3 .X13,
   .AddSubReg .X true true .Lsl .X13 0#u8 .X19 .R31, .BCond .Lo bw,
   .AddSubReg .X true false .Lsl .X13 0#u8 .X19 .X19]

/-- The out-of-gas path before its jump: X13 := 3, X14 := 0, X15 := ı. -/
def chargeOog (i0 i1 : Std.U16) : List encode.Inst :=
  [movI .Movz .H0 3#u16 .X13, movI .Movz .H0 0#u16 .X14, movI .Movz .H0 i0 .X15,
   movI .Movk .H1 i1 .X15]

theorem half64 (x y : Std.U64) (s : Nat) (hy : y.val = x.val >>> s) :
    (UScalar.cast .U16 (y &&& 65535#u64)).bv = x.bv.extractLsb' s 16 := by
  apply BitVec.eq_of_toNat_eq
  have := UScalar.cast_val_eq .U16 (y &&& 65535#u64)
  simp only [UScalar.val] at this hy
  rw [this]
  simp [BitVec.extractLsb'_toNat, hy, UScalarTy.numBits]
  rw [show (65535 : Nat) = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; simp

theorem half32 (x y : Std.U32) (s : Nat) (hy : y.val = x.val >>> s) :
    (UScalar.cast .U16 (y &&& 65535#u32)).bv = x.bv.extractLsb' s 16 := by
  apply BitVec.eq_of_toNat_eq
  have := UScalar.cast_val_eq .U16 (y &&& 65535#u32)
  simp only [UScalar.val] at this hy
  rw [this]
  simp [BitVec.extractLsb'_toNat, hy, UScalarTy.numBits]
  rw [show (65535 : Nat) = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; simp

theorem spec_eq {α : Type} {m : Result α} {p : α → Prop} (h : m ⦃ p ⦄) : ∃ v, m = ok v ∧ p v := by
  cases m using Result.cases with
  | ret r => exact ⟨r, rfl, (WP.spec_ok r).mp h⟩
  | vis i k => exact ((WP.spec_vis i k).mp h).elim
  | div => exact (WP.spec_div.mp h).elim

theorem add64_eq (x y z : Std.U64) (h : x.val + y.val = z.val) : x + y = ok z := by
  obtain ⟨w, hw, hv⟩ := spec_eq (U64.add_spec (x := x) (y := y) (by scalar_tac))
  rw [hw]; congr 1; apply UScalar.eq_of_val_eq; omega

theorem mul64_eq (x y z : Std.U64) (h : x.val * y.val = z.val) : x * y = ok z := by
  obtain ⟨w, hw, hv⟩ := spec_eq (U64.mul_spec (x := x) (y := y) (by scalar_tac))
  rw [hw]; congr 1; apply UScalar.eq_of_val_eq; omega

theorem usize_add_eq (x y z : Usize) (h : x.val + y.val = z.val) : x + y = ok z := by
  obtain ⟨w, hw, hv⟩ := spec_eq (Usize.add_spec (x := x) (y := y) (by scalar_tac))
  rw [hw]; congr 1; apply UScalar.eq_of_val_eq; omega

theorem usize_mul_eq (x y z : Usize) (h : x.val * y.val = z.val) : x * y = ok z := by
  obtain ⟨w, hw, hv⟩ := spec_eq (Usize.mul_spec (x := x) (y := y) (by scalar_tac))
  rw [hw]; congr 1; apply UScalar.eq_of_val_eq; omega

theorem charge_len_eq (near : Bool) :
    templates.misc.charge_len near = ok (if near then 13#usize else 25#usize) := by
  cases near
  · simp only [templates.misc.charge_len, templates.misc.jump_len, Bool.false_eq_true, ↓reduceIte,
      bind_ok, usize_mul_eq 2#usize 7#usize 14#usize (by simp),
      usize_add_eq 11#usize 14#usize 25#usize (by simp)]
  · simp only [templates.misc.charge_len, templates.misc.jump_len, ↓reduceIte,
      bind_ok, usize_mul_eq 2#usize 1#usize 2#usize (by simp),
      usize_add_eq 11#usize 2#usize 13#usize (by simp)]

theorem stubs_len_eq : templates.misc.stubs_len = ok 39#usize := by
  simp only [templates.misc.stubs_len, templates.misc.CALL_LEN, templates.misc.PANIC_LEN,
    templates.misc.EXIT_LEN, bind_ok, usize_add_eq 16#usize 3#usize 19#usize (by simp),
    usize_add_eq 19#usize 20#usize 39#usize (by simp)]

theorem imm19_new_eq (x : Std.U64) (y : Std.U32) (h : x.val = y.val) (hy : y.val < 524288) :
    encode.Imm19.new (UScalar.cast UScalarTy.U32 x) = ok (some y) := by
  have hc : UScalar.cast UScalarTy.U32 x = y := by
    apply UScalar.eq_of_val_eq; simp [UScalar.cast_val_eq, h]
  rw [hc]; simp [encode.Imm19.new]; omega

theorem emit_charge_eq (cost : Std.U64) (cx : module.EmitCtx) :
    ∃ (c0 c1 c2 c3 i0 i1 : Std.U16) (bw : encode.Imm19) (f1 f2 : Std.U64)
      (j1 j2 : List encode.Inst) (h : _),
      c0.bv = cost.bv.extractLsb' 0 16 ∧ c1.bv = cost.bv.extractLsb' 16 16 ∧
      c2.bv = cost.bv.extractLsb' 32 16 ∧ c3.bv = cost.bv.extractLsb' 48 16 ∧
      i0.bv = cx.i.bv.extractLsb' 0 16 ∧ i1.bv = cx.i.bv.extractLsb' 16 16 ∧
      bw.val = (if cx.near then 3 else 9) ∧
      f1.bv = cx.at.bv + 28#64 ∧ f2.bv = cx.at.bv + (if cx.near then 48#64 else 72#64) ∧
      JumpList cx.near f1 cx.cont j1 ∧ JumpList cx.near f2 cx.stubs.exit j2 ∧
      templates.misc.emit_charge cost cx =
        ok (alloc.vec.Vec.from (chargeHead c0 c1 c2 c3 bw ++ j1 ++ chargeOog i0 i1 ++ j2) h) := by
  let c0 := UScalar.cast UScalarTy.U16 (cost &&& 65535#u64)
  let c1 := UScalar.cast UScalarTy.U16 ((⟨cost.bv >>> I32.toNat 16#i32⟩ : Std.U64) &&& 65535#u64)
  let c2 := UScalar.cast UScalarTy.U16 ((⟨cost.bv >>> I32.toNat 32#i32⟩ : Std.U64) &&& 65535#u64)
  let c3 := UScalar.cast UScalarTy.U16 ((⟨cost.bv >>> I32.toNat 48#i32⟩ : Std.U64) &&& 65535#u64)
  let i0 := UScalar.cast UScalarTy.U16 (cx.i &&& 65535#u32)
  let i1 := UScalar.cast UScalarTy.U16 ((⟨cx.i.bv >>> I32.toNat 16#i32⟩ : Std.U32) &&& 65535#u32)
  have hc0 : c0.bv = cost.bv.extractLsb' 0 16 := half64 cost cost 0 (by simp)
  have hc1 : c1.bv = cost.bv.extractLsb' 16 16 := half64 cost _ 16 (by simp only [UScalar.val, BitVec.toNat_ushiftRight]; rfl)
  have hc2 : c2.bv = cost.bv.extractLsb' 32 16 := half64 cost _ 32 (by simp only [UScalar.val, BitVec.toNat_ushiftRight]; rfl)
  have hc3 : c3.bv = cost.bv.extractLsb' 48 16 := half64 cost _ 48 (by simp only [UScalar.val, BitVec.toNat_ushiftRight]; rfl)
  have hi0 : i0.bv = cx.i.bv.extractLsb' 0 16 := half32 cx.i cx.i 0 (by simp)
  have hi1 : i1.bv = cx.i.bv.extractLsb' 16 16 := half32 cx.i _ 16 (by simp only [UScalar.val, BitVec.toNat_ushiftRight]; rfl)
  let f1 := core.num.U64.wrapping_add cx.at 28#u64
  have hf1 : f1.bv = cx.at.bv + 28#64 := by simp [f1, core.num.U64.wrapping_add_bv_eq]
  have ef1 : core.num.U64.wrapping_add cx.at 28#u64 = f1 := rfl
  have ec0 : UScalar.cast UScalarTy.U16 (cost &&& 65535#u64) = c0 := rfl
  have ec1 : UScalar.cast UScalarTy.U16 ((⟨cost.bv >>> I32.toNat 16#i32⟩ : Std.U64) &&& 65535#u64) = c1 := rfl
  have ec2 : UScalar.cast UScalarTy.U16 ((⟨cost.bv >>> I32.toNat 32#i32⟩ : Std.U64) &&& 65535#u64) = c2 := rfl
  have ec3 : UScalar.cast UScalarTy.U16 ((⟨cost.bv >>> I32.toNat 48#i32⟩ : Std.U64) &&& 65535#u64) = c3 := rfl
  have ei0 : UScalar.cast UScalarTy.U16 (cx.i &&& 65535#u32) = i0 := rfl
  have ei1 : UScalar.cast UScalarTy.U16 ((⟨cx.i.bv >>> I32.toNat 16#i32⟩ : Std.U32) &&& 65535#u32) = i1 := rfl
  clear_value c0 c1 c2 c3 i0 i1 f1
  cases hn : cx.near
  · let f2 := core.num.U64.wrapping_add cx.at 72#u64
    have hf2 : f2.bv = cx.at.bv + 72#64 := by simp [f2, core.num.U64.wrapping_add_bv_eq]
    have ef2 : core.num.U64.wrapping_add cx.at 72#u64 = f2 := rfl
    clear_value f2
    obtain ⟨bw, hbw⟩ : ∃ bw : encode.Imm19, bw = 9#u32 := ⟨_, rfl⟩
    obtain ⟨j1, h1, hj1, e1⟩ := jump_to_eq (chargeHead c0 c1 c2 c3 bw)
      (by simp only [chargeHead, List.length_cons, List.length_nil]; scalar_tac)
      false f1 cx.cont (by simp only [chargeHead, List.length_cons, List.length_nil]; omega)
    have hl1 := hj1.length
    simp only [Bool.false_eq_true, ↓reduceIte] at hl1
    obtain ⟨j2, h2, hj2, e2⟩ := jump_to_eq (chargeHead c0 c1 c2 c3 bw ++ j1 ++ chargeOog i0 i1)
      (by simp only [chargeHead, chargeOog, List.length_append, List.length_cons, List.length_nil]; rw [hl1]; scalar_tac)
      false f2 cx.stubs.exit (by simp only [chargeHead, chargeOog, List.length_append, List.length_cons, List.length_nil]; rw [hl1]; omega)
    refine ⟨c0, c1, c2, c3, i0, i1, bw, f1, f2, j1, j2, h2, hc0, hc1, hc2, hc3, hi0, hi1, by simp [hbw], hf1,
      by simp [hf2], hj1, hj2, ?_⟩
    have ea : (2#u64 + UScalar.cast UScalarTy.U64 7#usize) = ok 9#u64 := add64_eq _ _ _ (by simp)
    have eb := imm19_new_eq 9#u64 9#u32 (by simp) (by simp)
    have ec : (4#u64 * UScalar.cast UScalarTy.U64 7#usize) = ok 28#u64 := mul64_eq _ _ _ (by simp)
    have ed : (28#u64 + 28#u64) = ok 56#u64 := add64_eq _ _ _ (by simp)
    have ee : (56#u64 + 16#u64) = ok 72#u64 := add64_eq _ _ _ (by simp)
    simp only [templates.misc.emit_charge, hn, templates.misc.jump_len, bind_ok,
      Bool.false_eq_true, ↓reduceIte, lift, templates.misc.mov_wide]
    simp (disch := first | decide | scalar_tac) only [Encode.shr64_spec, Encode.shr_spec, bind_ok]
    simp only [ea, eb, ec, ed, ee, bind_ok, ef1, ef2, ec0, ec1, ec2, ec3, ei0, ei1]
    simp only [← hbw, encode.Imm6.ZERO]
    rw [new_from]
    simp (disch := first | (simp; done) | (simp; omega)) only [push_from, bind_ok, List.nil_append, List.cons_append]
    simp only [chargeHead, movI, encode.Imm6.ZERO] at e1
    rw [e1]
    simp (disch := first | (simp; done) | (simp; omega)) only [push_from, bind_ok, List.nil_append,
      List.cons_append, List.append_assoc]
    simp only [chargeHead, chargeOog, movI, List.append_assoc, List.cons_append, List.nil_append] at e2 ⊢
    exact e2
  · let f2 := core.num.U64.wrapping_add cx.at 48#u64
    have hf2 : f2.bv = cx.at.bv + 48#64 := by simp [f2, core.num.U64.wrapping_add_bv_eq]
    have ef2 : core.num.U64.wrapping_add cx.at 48#u64 = f2 := rfl
    clear_value f2
    obtain ⟨bw, hbw⟩ : ∃ bw : encode.Imm19, bw = 3#u32 := ⟨_, rfl⟩
    obtain ⟨j1, h1, hj1, e1⟩ := jump_to_eq (chargeHead c0 c1 c2 c3 bw)
      (by simp only [chargeHead, List.length_cons, List.length_nil]; scalar_tac)
      true f1 cx.cont (by simp only [chargeHead, List.length_cons, List.length_nil]; omega)
    have hl1 := hj1.length
    simp only [↓reduceIte] at hl1
    obtain ⟨j2, h2, hj2, e2⟩ := jump_to_eq (chargeHead c0 c1 c2 c3 bw ++ j1 ++ chargeOog i0 i1)
      (by simp only [chargeHead, chargeOog, List.length_append, List.length_cons, List.length_nil]; rw [hl1]; scalar_tac)
      true f2 cx.stubs.exit (by simp only [chargeHead, chargeOog, List.length_append, List.length_cons, List.length_nil]; rw [hl1]; omega)
    refine ⟨c0, c1, c2, c3, i0, i1, bw, f1, f2, j1, j2, h2, hc0, hc1, hc2, hc3, hi0, hi1, by simp [hbw], hf1,
      by simp [hf2], hj1, hj2, ?_⟩
    have ea : (2#u64 + UScalar.cast UScalarTy.U64 1#usize) = ok 3#u64 := add64_eq _ _ _ (by simp)
    have eb := imm19_new_eq 3#u64 3#u32 (by simp) (by simp)
    have ec : (4#u64 * UScalar.cast UScalarTy.U64 1#usize) = ok 4#u64 := mul64_eq _ _ _ (by simp)
    have ed : (28#u64 + 4#u64) = ok 32#u64 := add64_eq _ _ _ (by simp)
    have ee : (32#u64 + 16#u64) = ok 48#u64 := add64_eq _ _ _ (by simp)
    simp only [templates.misc.emit_charge, hn, templates.misc.jump_len, bind_ok,
      ↓reduceIte, lift, templates.misc.mov_wide]
    simp (disch := first | decide | scalar_tac) only [Encode.shr64_spec, Encode.shr_spec, bind_ok]
    simp only [ea, eb, ec, ed, ee, bind_ok, ef1, ef2, ec0, ec1, ec2, ec3, ei0, ei1]
    simp only [← hbw, encode.Imm6.ZERO]
    rw [new_from]
    simp (disch := first | (simp; done) | (simp; omega)) only [push_from, bind_ok, List.nil_append, List.cons_append]
    simp only [chargeHead, movI, encode.Imm6.ZERO] at e1
    rw [e1]
    simp (disch := first | (simp; done) | (simp; omega)) only [push_from, bind_ok, List.nil_append,
      List.cons_append, List.append_assoc]
    simp only [chargeHead, chargeOog, movI, List.append_assoc, List.cons_append, List.nil_append] at e2 ⊢
    exact e2

end Refines.JamRecompArm64.Misc
