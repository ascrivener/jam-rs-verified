import Generated.JamRecompArm64.Funs
import Refines.JamPvm.ExecMem
import Refines.JamRecompArm64.Encode
import Refines.JamRecompArm64.TemplatesMem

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

section alu_placeholder
theorem alu_len_ok (ins : jam_pvm.instr.Instr) (near : Bool) :
    ∃ n, templates.alu.len ins near = ok n ∧ n.val ≤ maxLen :=
  ⟨1#usize, rfl, by simp [maxLen]⟩
theorem alu_emit_len (ins : jam_pvm.instr.Instr) (cx : module.EmitCtx) (n : Usize)
    (hn : templates.alu.len ins cx.near = ok n) :
    templates.alu.emit ins cx ⦃ xs => xs.val.length = n.val ⦄ := by
  simp only [templates.alu.len] at hn
  obtain rfl := Result.ok_injective hn
  unfold templates.alu.emit
  apply spec_mono (alloc.vec.Vec.push_spec _ _ (by simp; scalar_tac))
  intro v hv; simp [hv]
end alu_placeholder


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

section charge_stubs_placeholder
theorem charge_len_ok (near : Bool) :
    ∃ n, templates.misc.charge_len near = ok n ∧ n.val ≤ maxLen :=
  ⟨1#usize, rfl, by simp [maxLen]⟩
theorem charge_emit_len (cost : U64) (cx : module.EmitCtx) (n : Usize)
    (hn : templates.misc.charge_len cx.near = ok n) :
    templates.misc.emit_charge cost cx ⦃ xs => xs.val.length = n.val ⦄ := by
  simp only [templates.misc.charge_len] at hn
  obtain rfl := Result.ok_injective hn
  unfold templates.misc.emit_charge
  apply spec_mono (alloc.vec.Vec.push_spec _ _ (by simp; scalar_tac))
  intro v hv; simp [hv]
theorem stubs_len_ok : ∃ n, templates.misc.stubs_len = ok n ∧ n.val ≤ maxLen :=
  ⟨4#usize, rfl, by simp [maxLen]⟩
theorem stub_offsets_ok : ∃ s, templates.misc.stub_offsets = ok s := ⟨_, rfl⟩
theorem stubs_emit_len (near : Bool) (n : Usize) (hn : templates.misc.stubs_len = ok n) :
    templates.misc.emit_stubs near ⦃ xs => xs.val.length = n.val ⦄ := by
  simp only [templates.misc.stubs_len] at hn
  obtain rfl := Result.ok_injective hn
  unfold templates.misc.emit_stubs
  step as ⟨v1, h1⟩
  step as ⟨v2, h2⟩
  step as ⟨v3, h3⟩
  step as ⟨v4, h4⟩
  simp_all
end charge_stubs_placeholder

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

theorem charge_len_ok' (near : Bool) :
    ∃ n, templates.charge_len near = ok n ∧ n.val ≤ maxLen := charge_len_ok near

end Refines.JamRecompArm64
