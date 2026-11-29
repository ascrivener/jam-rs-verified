import Generated.JamRecompArm64.Funs
import Refines.JamPvm.ExecMem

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

open Aeneas Aeneas.Std jam_recomp_arm64 WP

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
  cases hn
  unfold templates.alu.emit
  apply spec_mono (alloc.vec.Vec.push_spec _ _ (by simp; scalar_tac))
  intro v hv; simp [hv]
end alu_placeholder

section mem_placeholder
theorem mem_len_ok (ins : jam_pvm.instr.Instr) (near : Bool) :
    ∃ n, templates.mem.len ins near = ok n ∧ n.val ≤ maxLen :=
  ⟨1#usize, rfl, by simp [maxLen]⟩
theorem mem_emit_len (ins : jam_pvm.instr.Instr) (cx : module.EmitCtx) (n : Usize)
    (hn : templates.mem.len ins cx.near = ok n) :
    templates.mem.emit ins cx ⦃ xs => xs.val.length = n.val ⦄ := by
  simp only [templates.mem.len] at hn
  cases hn
  unfold templates.mem.emit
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
  cases hn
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
  cases hn
  unfold templates.misc.emit
  apply spec_mono (alloc.vec.Vec.push_spec _ _ (by simp; scalar_tac))
  intro v hv; simp [hv]
end misc_placeholder

end Refines.JamRecompArm64
