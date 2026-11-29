import Generated.JamRecompArm64.Funs
import Refines.JamPvm.ExecMem
import Refines.JamRecompArm64.Encode
import Refines.JamRecompArm64.Misc
import Refines.JamRecompArm64.TemplatesMem
import Refines.JamRecompArm64.Alu

/-!
# The template interface the compiler's proof relies on

For every group `G` (`alu`, `mem`, `control`, `misc`), and for the charge sequence, the stubs and the
encoder, the compiler's proof (`compile_spec`) needs exactly these facts:

* `len` returns `ok n` with `n ≤ maxLen` (so code offsets never overflow `u64`);
* `emit` returns exactly `n` instructions when `len` returned `n`;
* `encode` returns `ok`.

**Ownership.** The `*_placeholder` sections prove these for the current placeholder files; each
template child (2a–2d) and the encoder child replaces its section with the same statements about
its real code, under the same names. The dispatcher lemmas at the end are the compiler's.
-/

namespace Refines.JamRecompArm64

open Aeneas Aeneas.Std Result jam_recomp_arm64 WP

/-- Upper bound on any template's instruction count. -/
def maxLen : Nat := 2 ^ 16

/-! ## Group lemmas (placeholders; owners replace these sections) -/

section alu
/-! ALU (template group 2a, `templates/alu.rs`): `body` succeeds with at most 40 instructions
(`Alu.body_ok`); `len` is its length and `emit` is `body`. -/
theorem alu_len_ok (ins : jam_pvm.instr.Instr) (near : Bool) :
    ∃ n, templates.alu.len ins near = ok n ∧ n.val ≤ maxLen := by
  obtain ⟨v, hv, -, hl⟩ := Alu.body_ok ins
  refine ⟨alloc.vec.Vec.len v, by simp [templates.alu.len, hv], ?_⟩
  simp only [alloc.vec.Vec.len_val, maxLen]; simp only [alloc.vec.Vec.length] at hl; scalar_tac
theorem alu_emit_len (ins : jam_pvm.instr.Instr) (cx : module.EmitCtx) (n : Usize)
    (hn : templates.alu.len ins cx.near = ok n) :
    templates.alu.emit ins cx ⦃ xs => xs.val.length = n.val ⦄ := by
  obtain ⟨v, hv, -, -⟩ := Alu.body_ok ins
  simp only [templates.alu.len, hv, bind_ok] at hn
  obtain rfl := Result.ok_injective hn
  simp only [templates.alu.emit, hv]
  exact (spec_ok _).mpr (by simp)
/-- Long forms are never shorter: the ALU templates do not depend on `near`. -/
theorem alu_len_mono (ins : jam_pvm.instr.Instr) (a b : Usize)
    (ha : templates.alu.len ins true = ok a) (hb : templates.alu.len ins false = ok b) :
    a.val ≤ b.val := by
  simp only [templates.alu.len] at ha hb
  rw [ha] at hb; obtain rfl := Result.ok_injective hb; exact Nat.le_refl _
/-- Every ALU template has at least one instruction. -/
theorem alu_len_pos (ins : jam_pvm.instr.Instr) (near : Bool) (n : Usize)
    (hn : templates.alu.len ins near = ok n) : 1 ≤ n.val := by
  obtain ⟨v, hv, h1, -⟩ := Alu.body_ok ins
  simp only [templates.alu.len, hv, bind_ok] at hn
  obtain rfl := Result.ok_injective hn
  simp only [alloc.vec.Vec.len_val]; simpa [alloc.vec.Vec.length] using h1
end alu


section control
/-! ### Group 2c (control): `len` is the closed form `lenNat`, and `emit` returns that many

Owned by group 2c. `ControlLen.len_spec` and `ControlLen.emit_spec` characterise the Rust
`templates::control::{len, emit}`; the interface lemmas follow. `control_len_mono` and
`control_len_pos` are the compiler's near/far and non-empty obligations. -/

namespace ControlLen
open Refines.JamRecompArm64.Encode

@[step] theorem Imm26_new_wp (v : Std.U32) : encode.Imm26.new v ⦃ _ => True ⦄ := by
  obtain ⟨r, hr, -⟩ := Imm26_new_spec v; rw [hr]; simp
@[step] theorem Imm19_new_wp (v : Std.U32) : encode.Imm19.new v ⦃ _ => True ⦄ := by
  obtain ⟨r, hr, -⟩ := Imm19_new_spec v; rw [hr]; simp

@[step] theorem b_to_spec (f t : Std.U64) : templates.control.b_to f t ⦃ _ => True ⦄ := by
  unfold templates.control.b_to
  step*

@[step] theorem bcond_words_spec (c : encode.Cond) (w : Std.U64) :
    templates.control.bcond_words c w ⦃ _ => True ⦄ := by
  unfold templates.control.bcond_words
  step*

@[step] theorem bcond_to_spec (c : encode.Cond) (f t : Std.U64) :
    templates.control.bcond_to c f t ⦃ _ => True ⦄ := by
  unfold templates.control.bcond_to
  step*

@[step] theorem orr_shift_spec (s : encode.Shift) (rd rm : encode.Gpr) (sh : Std.U8) (h : sh.val < 64) :
    templates.control.orr_shift s rd rm sh ⦃ _ => True ⦄ := by
  unfold templates.control.orr_shift
  rw [Imm6_lit_spec sh h]; simp

@[step] theorem mov_const_spec (v : alloc.vec.Vec encode.Inst) (rd : encode.Gpr) (x : Std.U64)
    (h : v.length + 4 ≤ Usize.max) :
    templates.control.mov_const v rd x ⦃ v' => v'.length = v.length + 4 ⦄ := by
  unfold templates.control.mov_const templates.control.mov_wide
  step* <;> simp_all [alloc.vec.Vec.length] <;> omega

@[step] theorem jump_far_wp (f t : Std.U64) :
    encode.jump_far f t ⦃ a => a.val.length = 7 ⦄ := by
  obtain ⟨a, c0, c1, c2, c3, ha, hv, -⟩ := jump_far_spec f t
  rw [ha]; simp [hv]

@[step] theorem jump_to_spec (v : alloc.vec.Vec encode.Inst) (near : Bool) (f t : Std.U64)
    (h : v.length + 7 ≤ Usize.max) :
    templates.control.jump_to v near f t ⦃ v' => v'.length = v.length + (if near then 1 else 7) ⦄ := by
  unfold templates.control.jump_to
  split <;> step* <;> simp_all [alloc.vec.Vec.length] <;> omega

@[step] theorem neg_cond_spec (c : encode.Cond) : templates.control.neg_cond c ⦃ _ => True ⦄ := by
  unfold templates.control.neg_cond; split <;> simp

@[step] theorem imm_cond_spec (o : jam_pvm.instr.RegImmOffsetOp) :
    templates.control.imm_cond o ⦃ _ => True ⦄ := by
  unfold templates.control.imm_cond; split <;> simp

@[step] theorem reg_cond_spec (o : jam_pvm.instr.TwoRegOffsetOp) :
    templates.control.reg_cond o ⦃ _ => True ⦄ := by
  unfold templates.control.reg_cond; split <;> simp

@[step] theorem else_arm_spec (cx : module.EmitCtx) : templates.control.else_arm cx ⦃ _ => True ⦄ := by
  unfold templates.control.else_arm; split <;> simp

@[step] theorem branch2_spec (v : alloc.vec.Vec encode.Inst) (near : Bool) (f : Std.U64)
    (c : encode.Cond) (t e : Std.U64) (h : v.length + 15 ≤ Usize.max) :
    templates.control.branch2 v near f c t e ⦃ v' => v'.length = v.length + (if near then 2 else 15) ⦄ := by
  unfold templates.control.branch2
  split
  · step* <;> simp_all [alloc.vec.Vec.length] <;> omega
  · unfold templates.control.jump_len
    simp only [lift, bind_ok, Bool.false_eq_true, ite_false]
    step* <;> simp_all [alloc.vec.Vec.length] <;> omega

@[step] theorem reg_spec (r : jam_pvm.instr.Reg) : templates.control.reg r ⦃ _ => True ⦄ := by
  unfold templates.control.reg; split <;> simp

set_option maxHeartbeats 2000000 in
@[step] theorem emit_djump_spec (v : alloc.vec.Vec encode.Inst) (cx : module.EmitCtx)
    (r : encode.Gpr) (y : Std.U64) (pre : Bool) (a : encode.Gpr) (x : Std.U64)
    (h : v.length + 41 ≤ Usize.max) (hv : v.length ≤ 8) :
    templates.control.emit_djump v cx r y pre a x ⦃ v' => v'.length =
      v.length + (if pre then 7 else 3) + 20 + 2 * (if cx.near then 1 else 7) ⦄ := by
  unfold templates.control.emit_djump templates.control.mov_wide templates.control.cmp
    templates.control.add_sub_reg templates.control.jump_len templates.control.DJUMP_BODY
  have hI : encode.Imm12.lit 1#u16 = ok 1#u16 := Imm12_lit_spec _ (by decide)
  cases pre <;> cases hn : cx.near <;>
    simp only [hn, lift, bind_ok, Bool.false_eq_true, ite_false, ite_true, hI] <;>
    step* <;> simp_all [alloc.vec.Vec.length] <;> scalar_tac

def jl (near : Bool) : Nat := if near then 1 else 7
def b2 (near : Bool) : Nat := if near then 2 else 15

def lenNat : jam_pvm.instr.Instr → Bool → Nat
  | .NoArgs .Unlikely, _ => 1
  | .NoArgs _, near => jl near
  | .OneImm _ _, near => 9 + jl near
  | .OneOffset _ _, near => jl near
  | .RegImm .JumpInd _ _, near => 23 + 2 * jl near
  | .RegImmOffset .LoadImmJump _ _ _, near => 4 + jl near
  | .RegImmOffset _ _ _ _, near => 5 + b2 near
  | .TwoRegOffset _ _ _ _, near => 1 + b2 near
  | .TwoRegTwoImm _ _ _ _ _, near => 27 + 2 * jl near
  | _, _ => 1

theorem len_spec (ins : jam_pvm.instr.Instr) (near : Bool) :
    templates.control.len ins near ⦃ n => n.val = lenNat ins near ⦄ := by
  unfold templates.control.len
  cases near <;> split <;> (try split) <;>
    simp [templates.control.jump_len, templates.control.branch2_len, templates.control.DJUMP_BODY,
      lenNat, jl, b2]
  all_goals step*

set_option maxHeartbeats 1000000 in
theorem emit_spec (ins : jam_pvm.instr.Instr) (cx : module.EmitCtx) :
    templates.control.emit ins cx ⦃ xs => xs.length = lenNat ins cx.near ⦄ := by
  unfold templates.control.emit templates.control.mov_wide templates.control.cmp
    templates.control.add_sub_reg
  split <;> (try split) <;>
    simp only [lift, bind_ok, lenNat, jl, b2, alloc.vec.Vec.new] <;>
    step* <;> simp_all [alloc.vec.Vec.length] <;> scalar_tac

theorem spec_ok_exists {α : Type} {m : Result α} {p : α → Prop} (h : m ⦃ x => p x ⦄) :
    ∃ x, m = ok x ∧ p x := by
  cases m using Result.cases with
  | ret r => exact ⟨r, rfl, (spec_ok r).mp h⟩
  | vis i k => exact ((spec_vis i k).mp h).elim
  | div => exact (spec_div.mp h).elim

theorem len_val {ins : jam_pvm.instr.Instr} {near : Bool} {n : Usize}
    (hn : templates.control.len ins near = ok n) : n.val = lenNat ins near := by
  have := len_spec ins near
  rw [hn] at this
  exact (spec_ok n).mp this

theorem lenNat_le (ins : jam_pvm.instr.Instr) (near : Bool) : lenNat ins near ≤ 41 := by
  unfold lenNat jl b2; split <;> cases near <;> simp

theorem lenNat_mono (ins : jam_pvm.instr.Instr) : lenNat ins true ≤ lenNat ins false := by
  unfold lenNat jl b2; split <;> simp

theorem lenNat_pos (ins : jam_pvm.instr.Instr) (near : Bool) : 1 ≤ lenNat ins near := by
  unfold lenNat jl b2; split <;> cases near <;> simp

end ControlLen

open ControlLen in
theorem control_len_ok (ins : jam_pvm.instr.Instr) (near : Bool) :
    ∃ n, templates.control.len ins near = ok n ∧ n.val ≤ maxLen := by
  obtain ⟨n, hn, hv⟩ := spec_ok_exists (len_spec ins near)
  exact ⟨n, hn, by have := lenNat_le ins near; simp only [maxLen]; omega⟩

open ControlLen in
theorem control_emit_len (ins : jam_pvm.instr.Instr) (cx : module.EmitCtx) (n : Usize)
    (hn : templates.control.len ins cx.near = ok n) :
    templates.control.emit ins cx ⦃ xs => xs.val.length = n.val ⦄ := by
  apply spec_mono (emit_spec ins cx)
  intro xs hxs; rw [len_val hn]; exact hxs

open ControlLen in
theorem control_len_mono (ins : jam_pvm.instr.Instr) (a b : Usize)
    (ha : templates.control.len ins true = ok a) (hb : templates.control.len ins false = ok b) :
    a.val ≤ b.val := by
  rw [len_val ha, len_val hb]; exact lenNat_mono ins

open ControlLen in
theorem control_len_pos (ins : jam_pvm.instr.Instr) (near : Bool) (n : Usize)
    (hn : templates.control.len ins near = ok n) : 1 ≤ n.val := by
  rw [len_val hn]; exact lenNat_pos ins near

end control

section misc_placeholder
theorem misc_len_ok (ins : jam_pvm.instr.Instr) (near : Bool) :
    ∃ n, templates.misc.len ins near = ok n ∧ n.val ≤ maxLen :=
  ⟨1#usize, rfl, by simp [maxLen]⟩
theorem misc_emit_len (ins : jam_pvm.instr.Instr) (cx : module.EmitCtx) (n : Usize)
    (hn : templates.misc.len ins cx.near = ok n) :
    templates.misc.emit ins cx ⦃ xs => xs.val.length = n.val ⦄ := by
  simp only [templates.misc.len] at hn
  obtain rfl := Result.ok_injective hn
  unfold templates.misc.emit
  apply spec_mono (alloc.vec.Vec.push_spec _ _ (by simp; scalar_tac))
  intro v hv; simp [hv]
theorem misc_len_mono (ins : jam_pvm.instr.Instr) (a b : Usize)
    (ha : templates.misc.len ins true = ok a) (hb : templates.misc.len ins false = ok b) :
    a.val ≤ b.val := by
  simp only [templates.misc.len] at ha hb
  rw [← Result.ok_injective ha, ← Result.ok_injective hb]
theorem misc_len_pos (ins : jam_pvm.instr.Instr) (near : Bool) (n : Usize)
    (hn : templates.misc.len ins near = ok n) : 1 ≤ n.val := by
  simp only [templates.misc.len] at hn
  rw [← Result.ok_injective hn]; simp
end misc_placeholder

section charge_stubs
-- Group 2d (`templates/misc.rs`): the charge sequence and the stubs, evaluated in
-- `Refines.JamRecompArm64.Misc`.
theorem charge_len_ok (near : Bool) :
    ∃ n, templates.misc.charge_len near = ok n ∧ n.val ≤ maxLen :=
  ⟨_, Misc.charge_len_eq near, by cases near <;> simp [maxLen]⟩
/-- Long branch forms are never shorter. -/
theorem charge_len_mono (a b : Usize) (ha : templates.misc.charge_len true = ok a)
    (hb : templates.misc.charge_len false = ok b) : a.val ≤ b.val := by
  rw [Misc.charge_len_eq] at ha hb
  rw [← Result.ok_injective ha, ← Result.ok_injective hb]; simp
theorem charge_len_pos (near : Bool) (n : Usize) (hn : templates.misc.charge_len near = ok n) :
    1 ≤ n.val := by
  rw [Misc.charge_len_eq] at hn
  rw [← Result.ok_injective hn]; cases near <;> simp
theorem charge_emit_len (cost : U64) (cx : module.EmitCtx) (n : Usize)
    (hn : templates.misc.charge_len cx.near = ok n) :
    templates.misc.emit_charge cost cx ⦃ xs => xs.val.length = n.val ⦄ := by
  rw [Misc.charge_len_eq] at hn
  obtain rfl := Result.ok_injective hn
  obtain ⟨c0, c1, c2, c3, i0, i1, bw, f1, f2, j1, j2, h, -, -, -, -, -, -, -, -, -, hj1, hj2, he⟩ :=
    Misc.emit_charge_eq cost cx
  rw [he]
  apply (spec_ok _).mpr
  have := hj1.length; have := hj2.length
  cases hn : cx.near <;> simp_all [Misc.chargeHead, Misc.chargeOog]
theorem stubs_len_ok : ∃ n, templates.misc.stubs_len = ok n ∧ n.val ≤ maxLen :=
  ⟨39#usize, Misc.stubs_len_eq, by simp [maxLen]⟩
theorem stub_offsets_eq :
    templates.misc.stub_offsets = ok ⟨64#u64, 76#u64, 0#u64, 0#u64⟩ := rfl
theorem stub_offsets_ok : ∃ s, templates.misc.stub_offsets = ok s := ⟨_, stub_offsets_eq⟩
/-- The entry stub is first; the panic and exit stubs are 4-aligned and inside the stubs. -/
theorem stub_offsets_in_range (s : module.StubOffsets) (n : Usize)
    (hs : templates.misc.stub_offsets = ok s) (hn : templates.misc.stubs_len = ok n) :
    s.call.val = 0 ∧ s.panic.val < 4 * n.val ∧ s.panic.val % 4 = 0 ∧
      s.exit.val < 4 * n.val ∧ s.exit.val % 4 = 0 := by
  rw [stub_offsets_eq] at hs; rw [Misc.stubs_len_eq] at hn
  rw [← Result.ok_injective hs, ← Result.ok_injective hn]; simp
theorem stubs_emit_len (near : Bool) (n : Usize) (hn : templates.misc.stubs_len = ok n) :
    templates.misc.emit_stubs near ⦃ xs => xs.val.length = n.val ⦄ := by
  rw [Misc.stubs_len_eq] at hn
  obtain rfl := Result.ok_injective hn
  obtain ⟨h, he⟩ := Misc.emit_stubs_eq near
  rw [he]
  apply (spec_ok _).mpr
  simp [Misc.stubsList, Misc.callList, Misc.panicList, Misc.exitList]
end charge_stubs

section mem
/-! Memory (template group 2b, `templates/mem.rs`; proofs in `TemplatesMem.lean`). Placed after
the stub section because the slow path reads the stub offsets. -/
theorem mem_len_ok (ins : jam_pvm.instr.Instr) (near : Bool) :
    ∃ n, templates.mem.len ins near = ok n ∧ n.val ≤ maxLen := by
  obtain ⟨n, hn, -⟩ := Mem.len_eq ins near
  exact ⟨n, hn, by have := (Mem.len_le ins near n hn).2; simp only [maxLen]; omega⟩
theorem mem_emit_len (ins : jam_pvm.instr.Instr) (cx : module.EmitCtx) (n : Usize)
    (hn : templates.mem.len ins cx.near = ok n) :
    templates.mem.emit ins cx ⦃ xs => xs.val.length = n.val ⦄ := Mem.emit_len ins cx n hn
theorem mem_len_mono (ins : jam_pvm.instr.Instr) (a b : Usize)
    (ha : templates.mem.len ins true = ok a) (hb : templates.mem.len ins false = ok b) :
    a.val ≤ b.val := Mem.len_mono ins a b ha hb
theorem mem_len_pos (ins : jam_pvm.instr.Instr) (near : Bool) (n : Usize)
    (hn : templates.mem.len ins near = ok n) : 1 ≤ n.val := (Mem.len_le ins near n hn).1
theorem mem_slow_len_ok : ∃ n, templates.mem.slow_len = ok n ∧ n.val ≤ maxLen :=
  ⟨59#usize, Mem.slow_len_eq, by simp [maxLen]⟩
/-- The dispatcher's stub offsets are computed (from the stub group's facts). -/
theorem stub_offsets_computed : ∃ s, templates.stub_offsets = ok s := by
  obtain ⟨s, hs⟩ := stub_offsets_ok
  obtain ⟨a, ha, hab⟩ := stubs_len_ok
  have : templates.stub_offsets ⦃ _ => True ⦄ := by
    unfold templates.stub_offsets; rw [hs, ha]; simp only [bind_ok]
    step*
    simp only [maxLen] at hab; scalar_tac
  obtain ⟨r, hr, -⟩ := Mem.spec_eq_ok' this
  exact ⟨r, hr⟩
theorem mem_slow_emit_len (near : Bool) (n : Usize) (hn : templates.mem.slow_len = ok n) :
    templates.mem.emit_slow near ⦃ xs => xs.val.length = n.val ⦄ := by
  rw [Mem.slow_len_eq] at hn; obtain rfl := Result.ok_injective hn
  obtain ⟨s, hs⟩ := stub_offsets_computed
  exact spec_mono (Mem.emit_slow_spec near s hs) (fun r hr => by simp [hr])
end mem

-- `encode_ok` (the encoder is total) is proved in `Refines.JamRecompArm64.Encode`.

/-! ## Dispatcher (the compiler's) -/

/-- A total-correctness spec gives the value: `Result` has only failure effects. -/
theorem spec_eq_ok {α : Type} {m : Result α} {p : α → Prop} (h : m ⦃ p ⦄) : ∃ v, m = ok v ∧ p v := by
  cases m using Result.cases with
  | ret r => exact ⟨r, rfl, (spec_ok r).mp h⟩
  | vis i k => exact ((spec_vis i k).mp h).elim
  | div => exact (spec_div.mp h).elim

theorem group_ok (ins : jam_pvm.instr.Instr) : ∃ g, templates.group ins = ok g := by
  unfold templates.group
  cases ins with
  | RegImm op _ _ => cases op <;> simp [jam_pvm.exec_mem.is_mem_instr]
  | TwoRegImm op _ _ _ => cases op <;> simp [jam_pvm.exec_mem.is_mem_instr]
  | _ => simp [jam_pvm.exec_mem.is_mem_instr]

theorem group_spec (ins : jam_pvm.instr.Instr) : templates.group ins ⦃ _ => True ⦄ := by
  obtain ⟨g, hg⟩ := group_ok ins; rw [hg]; exact (spec_ok g).mpr trivial

theorem len_spec (ins : jam_pvm.instr.Instr) (near : Bool) :
    templates.len ins near ⦃ n => n.val ≤ maxLen ⦄ := by
  unfold templates.len
  step with group_spec ins as ⟨g⟩
  split
  · obtain ⟨n, h, hb⟩ := alu_len_ok ins near; rw [h]; exact (spec_ok n).mpr hb
  · obtain ⟨n, h, hb⟩ := mem_len_ok ins near; rw [h]; exact (spec_ok n).mpr hb
  · obtain ⟨n, h, hb⟩ := control_len_ok ins near; rw [h]; exact (spec_ok n).mpr hb
  · obtain ⟨n, h, hb⟩ := misc_len_ok ins near; rw [h]; exact (spec_ok n).mpr hb

theorem len_ok (ins : jam_pvm.instr.Instr) (near : Bool) :
    ∃ n, templates.len ins near = ok n ∧ n.val ≤ maxLen := spec_eq_ok (len_spec ins near)

theorem emit_len (ins : jam_pvm.instr.Instr) (cx : module.EmitCtx) (n : Usize)
    (hn : templates.len ins cx.near = ok n) :
    templates.emit ins cx ⦃ xs => xs.val.length = n.val ⦄ := by
  obtain ⟨g, hg⟩ := group_ok ins
  unfold templates.len at hn
  unfold templates.emit
  rw [hg] at hn ⊢
  simp only [bind_ok] at hn ⊢
  split at hn
  · exact alu_emit_len ins cx n hn
  · exact mem_emit_len ins cx n hn
  · exact control_emit_len ins cx n hn
  · exact misc_emit_len ins cx n hn

theorem len_mono (ins : jam_pvm.instr.Instr) (a b : Usize)
    (ha : templates.len ins true = ok a) (hb : templates.len ins false = ok b) : a.val ≤ b.val := by
  obtain ⟨g, hg⟩ := group_ok ins
  unfold templates.len at ha hb
  rw [hg] at ha hb
  simp only [bind_ok] at ha hb
  split at ha <;> simp only at hb
  · exact alu_len_mono ins a b ha hb
  · exact mem_len_mono ins a b ha hb
  · exact control_len_mono ins a b ha hb
  · exact misc_len_mono ins a b ha hb

theorem len_pos (ins : jam_pvm.instr.Instr) (near : Bool) (n : Usize)
    (hn : templates.len ins near = ok n) : 1 ≤ n.val := by
  obtain ⟨g, hg⟩ := group_ok ins
  unfold templates.len at hn
  rw [hg] at hn
  simp only [bind_ok] at hn
  split at hn
  · exact alu_len_pos ins near n hn
  · exact mem_len_pos ins near n hn
  · exact control_len_pos ins near n hn
  · exact misc_len_pos ins near n hn

theorem charge_len_ok' (near : Bool) :
    ∃ n, templates.charge_len near = ok n ∧ n.val ≤ maxLen := charge_len_ok near

/-! ### Stubs: the misc stubs followed by the memory slow path -/

theorem emit_stubs_loop_spec (v w : alloc.vec.Vec encode.Inst) (k : Usize)
    (hfit : v.length + (w.length - k.val) ≤ Usize.max) :
    templates.emit_stubs_loop v w k ⦃ r => r.val = v.val ++ w.val.drop k.val ⦄ := by
  unfold templates.emit_stubs_loop
  dsimp only
  split
  · rw [alloc.vec.Vec.index_slice_index]
    apply spec_bind (alloc.vec.Vec.index_usize_spec w k (by scalar_tac))
    intro x hx
    step with alloc.vec.Vec.push_spec v x (by scalar_tac) as ⟨v1, hv1⟩
    step as ⟨k1, hk1⟩
    step with emit_stubs_loop_spec v1 w k1 (by scalar_tac) as ⟨r, hr⟩
    have hlt : k.val < w.val.length := by scalar_tac
    rw [hr, hv1, hk1, hx, List.drop_eq_getElem_cons hlt]
    simp
  · simp only [WP.spec_ok]
    have : w.val.length ≤ k.val := by scalar_tac
    simp [List.drop_eq_nil_of_le this]
termination_by w.length - k.val
decreasing_by scalar_decr_tac

/-- The stubs are the misc stubs followed by the memory slow path. -/
theorem emit_stubs_spec (near : Bool) :
    templates.emit_stubs near ⦃ xs => ∃ a b, templates.misc.emit_stubs near = ok a ∧
      templates.mem.emit_slow near = ok b ∧ xs.val = a.val ++ b.val ∧
      a.length ≤ maxLen ∧ b.length ≤ maxLen ⦄ := by
  obtain ⟨n, hn, hnb⟩ := stubs_len_ok
  obtain ⟨m, hm, hmb⟩ := mem_slow_len_ok
  obtain ⟨a, ha, hal⟩ := spec_eq_ok (stubs_emit_len near n hn)
  obtain ⟨b, hb, hbl⟩ := spec_eq_ok (mem_slow_emit_len near m hm)
  unfold templates.emit_stubs
  rw [ha, hb]
  simp only [bind_ok]
  have hU : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  apply spec_mono (emit_stubs_loop_spec a b 0#usize (by
    simp only [alloc.vec.Vec.length] at *; simp [maxLen] at *; omega))
  intro r hr
  refine ⟨a, b, rfl, rfl, by simpa using hr, ?_, ?_⟩ <;>
    simp only [alloc.vec.Vec.length] at * <;> omega

/-- The dispatcher's stub length is the misc stubs' plus the slow path's. -/
theorem stubs_len_dispatch :
    ∃ n a b, templates.misc.stubs_len = ok a ∧ templates.mem.slow_len = ok b ∧
      templates.stubs_len = ok n ∧ n.val = a.val + b.val ∧ a.val ≤ maxLen ∧ b.val ≤ maxLen := by
  obtain ⟨a, ha, hab⟩ := stubs_len_ok
  obtain ⟨b, hb, hbb⟩ := mem_slow_len_ok
  have hU : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  have : templates.stubs_len ⦃ n => n.val = a.val + b.val ⦄ := by
    unfold templates.stubs_len; rw [ha, hb]; simp only [bind_ok]
    step as ⟨n, hn⟩
    all_goals first | exact hn | (simp only [maxLen] at *; omega)
  obtain ⟨n, hn, hnv⟩ := spec_eq_ok this
  exact ⟨n, a, b, ha, hb, hn, hnv, hab, hbb⟩

/-- The slow path starts right after the misc stubs; the other offsets are the misc ones. -/
theorem stub_offsets_dispatch :
    ∃ s a s', templates.misc.stub_offsets = ok s ∧ templates.misc.stubs_len = ok a ∧
      templates.stub_offsets = ok s' ∧ s'.panic = s.panic ∧ s'.exit = s.exit ∧
      s'.call = s.call ∧ s'.mem_slow.val = 4 * a.val := by
  obtain ⟨s, hs⟩ := stub_offsets_ok
  obtain ⟨a, ha, hab⟩ := stubs_len_ok
  have hU : 2 ^ 32 - 1 ≤ U64.max := by scalar_tac
  have : templates.stub_offsets ⦃ r => r.panic = s.panic ∧ r.exit = s.exit ∧
      r.call = s.call ∧ r.mem_slow.val = 4 * a.val ⦄ := by
    unfold templates.stub_offsets; rw [hs, ha]; simp only [bind_ok]
    simp only [maxLen] at hab
    step as ⟨c, hc⟩
    step as ⟨d, hd⟩
    rw [hd, hc, UScalar.cast_val_eq]
    simp [UScalarTy.U64_numBits_eq]
    omega
  obtain ⟨r, hr, hp⟩ := spec_eq_ok this
  exact ⟨s, a, r, hs, ha, hr, hp⟩

end Refines.JamRecompArm64
