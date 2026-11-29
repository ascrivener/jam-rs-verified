import Generated.JamRecompArm64.Funs
import Refines.JamPvm.ExecMem
import Refines.JamRecompArm64.Encode
import Refines.JamRecompArm64.Misc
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

section mem_placeholder
theorem mem_len_ok (ins : jam_pvm.instr.Instr) (near : Bool) :
    ∃ n, templates.mem.len ins near = ok n ∧ n.val ≤ maxLen :=
  ⟨1#usize, rfl, by simp [maxLen]⟩
theorem mem_emit_len (ins : jam_pvm.instr.Instr) (cx : module.EmitCtx) (n : Usize)
    (hn : templates.mem.len ins cx.near = ok n) :
    templates.mem.emit ins cx ⦃ xs => xs.val.length = n.val ⦄ := by
  simp only [templates.mem.len] at hn
  obtain rfl := Result.ok_injective hn
  unfold templates.mem.emit
  apply spec_mono (alloc.vec.Vec.push_spec _ _ (by simp; scalar_tac))
  intro v hv; simp [hv]
theorem mem_slow_len_ok : ∃ n, templates.mem.slow_len = ok n ∧ n.val ≤ maxLen :=
  ⟨1#usize, rfl, by simp [maxLen]⟩
theorem mem_slow_emit_len (near : Bool) (n : Usize) (hn : templates.mem.slow_len = ok n) :
    templates.mem.emit_slow near ⦃ xs => xs.val.length = n.val ⦄ := by
  simp only [templates.mem.slow_len] at hn
  obtain rfl := Result.ok_injective hn
  unfold templates.mem.emit_slow
  apply spec_mono (alloc.vec.Vec.push_spec _ _ (by simp; scalar_tac))
  intro v hv; simp [hv]
end mem_placeholder

section control_placeholder
theorem control_len_ok (ins : jam_pvm.instr.Instr) (near : Bool) :
    ∃ n, templates.control.len ins near = ok n ∧ n.val ≤ maxLen :=
  ⟨1#usize, rfl, by simp [maxLen]⟩
theorem control_emit_len (ins : jam_pvm.instr.Instr) (cx : module.EmitCtx) (n : Usize)
    (hn : templates.control.len ins cx.near = ok n) :
    templates.control.emit ins cx ⦃ xs => xs.val.length = n.val ⦄ := by
  simp only [templates.control.len] at hn
  obtain rfl := Result.ok_injective hn
  unfold templates.control.emit
  apply spec_mono (alloc.vec.Vec.push_spec _ _ (by simp; scalar_tac))
  intro v hv; simp [hv]
end control_placeholder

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

theorem charge_len_ok' (near : Bool) :
    ∃ n, templates.charge_len near = ok n ∧ n.val ≤ maxLen := charge_len_ok near

end Refines.JamRecompArm64
