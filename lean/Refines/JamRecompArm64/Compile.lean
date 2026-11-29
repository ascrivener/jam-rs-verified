import Refines.JamRecompArm64.Ctx

/-! # `compile`: the two cases

A blob that does not parse or fails 𝔳_blob compiles to the stubs only; otherwise `compile` lays
the program out (near first, far if the code exceeds 2^20 bytes) and emits it. -/

namespace Refines.JamRecompArm64.Lay

open Aeneas Aeneas.Std Result WP jam_recomp_arm64 Bridge.Pvm RecompilerCore

theorem stubs_only_spec (hU : Usize.max = 2 ^ 64 - 1) :
    compile.stubs_only ⦃ m =>
      m.code.val.map (·.bv) = bytesOf (okOr (templates.emit_stubs true) emptyVec) ∧
      m.entry_l.val = [] ∧ m.entry_c.val = [] ∧ m.djump.val = [] ∧ m.stubs = stubsR ⦄ := by
  obtain ⟨xs, hxs, a, b, -, -, hx, hal, hbl⟩ := spec_eq_ok (emit_stubs_spec true)
  unfold compile.stubs_only
  rw [hxs, stubsR_eq]; simp only [bind_ok]
  step with push_insts_spec (alloc.vec.Vec.new U8) xs
    (by rw [hU]; simp only [alloc.vec.Vec.length, maxLen] at *; rw [hx]; simp; omega)
    as ⟨c, hc⟩
  rw [hc, okOr_ok]; simp

end Refines.JamRecompArm64.Lay
