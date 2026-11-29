import Generated.JamRecompArm64.Funs
import Refines.JamPvm.ExecMem
import Refines.JamRecompArm64.Encode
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
theorem mem_len_mono (ins : jam_pvm.instr.Instr) (a b : Usize)
    (ha : templates.mem.len ins true = ok a) (hb : templates.mem.len ins false = ok b) :
    a.val ≤ b.val := by
  simp only [templates.mem.len] at ha hb
  rw [← Result.ok_injective ha, ← Result.ok_injective hb]
theorem mem_len_pos (ins : jam_pvm.instr.Instr) (near : Bool) (n : Usize)
    (hn : templates.mem.len ins near = ok n) : 1 ≤ n.val := by
  simp only [templates.mem.len] at hn
  rw [← Result.ok_injective hn]; simp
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
theorem control_len_mono (ins : jam_pvm.instr.Instr) (a b : Usize)
    (ha : templates.control.len ins true = ok a) (hb : templates.control.len ins false = ok b) :
    a.val ≤ b.val := by
  simp only [templates.control.len] at ha hb
  rw [← Result.ok_injective ha, ← Result.ok_injective hb]
theorem control_len_pos (ins : jam_pvm.instr.Instr) (near : Bool) (n : Usize)
    (hn : templates.control.len ins near = ok n) : 1 ≤ n.val := by
  simp only [templates.control.len] at hn
  rw [← Result.ok_injective hn]; simp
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
theorem charge_len_mono (a b : Usize) (ha : templates.misc.charge_len true = ok a)
    (hb : templates.misc.charge_len false = ok b) : a.val ≤ b.val := by
  simp only [templates.misc.charge_len] at ha hb
  rw [← Result.ok_injective ha, ← Result.ok_injective hb]
theorem charge_len_pos (near : Bool) (n : Usize) (hn : templates.misc.charge_len near = ok n) :
    1 ≤ n.val := by
  simp only [templates.misc.charge_len] at hn
  rw [← Result.ok_injective hn]; simp
/-- The entry stub is first; the panic and exit stubs are 4-aligned and inside the stubs. -/
theorem stub_offsets_in_range (s : module.StubOffsets) (n : Usize)
    (hs : templates.misc.stub_offsets = ok s) (hn : templates.misc.stubs_len = ok n) :
    s.call.val = 0 ∧ s.panic.val < 4 * n.val ∧ s.panic.val % 4 = 0 ∧
      s.exit.val < 4 * n.val ∧ s.exit.val % 4 = 0 := by
  simp only [templates.misc.stub_offsets, templates.misc.stubs_len] at hs hn
  rw [← Result.ok_injective hs, ← Result.ok_injective hn]; simp
end charge_stubs_placeholder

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
