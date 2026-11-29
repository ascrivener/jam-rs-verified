import PVM.Exec

/-! What the proofs use of jam-lean: one characterisation lemma for `add_64` (GP §A.5.13), stated
once so the template proof does not unfold jam-lean's definitions. -/

namespace Rv64Spike.Spec

open PVM

/-- `add_64` (opcode 200): $\varphi'_D = (\varphi_A + \varphi_B) \bmod 2^{64}$, every other register unchanged;
    as `UInt64` arithmetic, $\varphi' = \varphi[D \mapsto \varphi_A + \varphi_B]$. -/
theorem exec_add64_regs (P : Program) (i : Nat) (a b d : RegIdx) (ω : Regs) (μ : Memory) :
    (P.exec i (.threeReg .add64 a b d) ω μ).regs = ω.set d (ω.get a + ω.get b) := by
  simp only [Program.exec, Exec.threeRegAlu, two64]
  congr 1
  apply UInt64.toNat_inj.mp
  simp [UInt64.toNat_add, Regs.get]

end Rv64Spike.Spec
