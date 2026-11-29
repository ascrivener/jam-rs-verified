import RecompArm64.Step

/-!
# Installed code contains its 4-aligned sub-ranges (ARM64's `CodeSub`, group 2d)

`codeAt_sub`: if the code is installed at `cb` and `bs` sits in it at a 4-aligned offset with a
whole number of words, then `bs` is installed at its address. This is the core's `CodeSub` for the
ARM64 target once `Layout.CodeHas` carries the alignment (#84). Kernel-only.
-/

namespace Recomp.Arm64.Misc

open Recomp.Arm64

theorem codeAt_sub {s : ArmState} {cb : BitVec 64} {code bs : List (BitVec 8)} {off : Nat}
    (hc : CodeAt s cb code) (h4 : off % 4 = 0) (hl : bs.length % 4 = 0)
    (hle : off + bs.length ≤ code.length) (hbs : (code.drop off).take bs.length = bs) :
    CodeAt s (cb + BitVec.ofNat 64 off) bs := by
  refine ⟨hl, fun k hk => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, off = 4 * m := ⟨off / 4, by omega⟩
  have hf := hc.2 (m + k) (by omega)
  rw [show cb + BitVec.ofNat 64 (4 * m) + BitVec.ofNat 64 (4 * k) = cb + BitVec.ofNat 64 (4 * (m + k)) by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega, hf]
  congr 1
  have hb : ∀ j, j < 4 → code.getD (4 * (m + k) + j) 0 = bs.getD (4 * k + j) 0 := by
    intro j hj
    rw [← hbs]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop]
    rw [if_pos (by omega)]
    congr 2; omega
  simp only [leWord]
  rw [show 4 * (m + k) = 4 * (m + k) + 0 from rfl, hb 0 (by decide), hb 1 (by decide),
    hb 2 (by decide), hb 3 (by decide)]
  rfl

end Recomp.Arm64.Misc
