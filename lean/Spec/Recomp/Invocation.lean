import PVM.Invocation

/-! # R of Ψ_M depends on memory only through GP's 𝕄 (docs/recompiler-core.md §6.2, item 6)

The native region represents μ only up to `RecompilerCore.Equiv32`: the access modes of the 2^20
pages of $\mathbb{N}_{2^{32}}$ and the octet at every index. R (`PVM.invocationResult`) reads memory only
through `Memory.rangeReadable` (asked only when a + n ≤ 2^32, so only about pages below 2^20) and
`Memory.readN` (through `Memory.read`). So R gives the same result on two memories that agree on
those. The hypotheses are `Equiv32`'s two halves, spelled out so that `Spec` does not import
`Recomp`. -/

namespace Spec.Recomp

open PVM

theorem readN_congr {μ ν : Memory} (hr : ∀ i, μ.read i = ν.read i) (a n : Nat) :
    μ.readN a n = ν.readN a n := by
  simp only [Memory.readN, hr]

theorem rangeReadable_congr {μ ν : Memory}
    (hp : ∀ k, k < 2 ^ 20 → μ.pages.get? k = ν.pages.get? k) (a n : Nat) :
    μ.rangeReadable a n = ν.rangeReadable a n := by
  unfold Memory.rangeReadable
  by_cases hn : n = 0
  · simp [hn]
  by_cases ha : a + n ≤ 2 ^ 32
  · have hpg : pageSize = 2 ^ 12 := rfl
    have hlast : (a + n - 1) / pageSize < 2 ^ 20 := by
      rw [hpg]; omega
    congr 1
    simp only [ha, decide_true, Bool.true_and]
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, List.mem_range]
    have key : ∀ k, k < (a + n - 1) / pageSize + 1 - a / pageSize →
        μ.readable ((a / pageSize + k) * pageSize) = ν.readable ((a / pageSize + k) * pageSize) := by
      intro k hk
      simp only [Memory.readable]
      rw [Nat.mul_div_cancel _ (by decide : 0 < pageSize), hp _ (by omega)]
    exact ⟨fun H k hk => (key k hk) ▸ H k hk, fun H k hk => (key k hk).symm ▸ H k hk⟩
  · simp [ha]

/-- **R respects GP's equality of RAM.** -/
theorem invocationResult_congr32 {X : Type} (gas : UInt64) (r r' : HostRunResult X)
    (hs : r.status = r'.status) (hg : r.gas = r'.gas) (hφ : r.regs = r'.regs)
    (hx : r.ctx = r'.ctx)
    (hp : ∀ k, k < 2 ^ 20 → r.mem.pages.get? k = r'.mem.pages.get? k)
    (hr : ∀ i, r.mem.read i = r'.mem.read i) :
    invocationResult gas r = invocationResult gas r' := by
  unfold invocationResult
  rw [hs, hg, hφ, hx]
  simp only [rangeReadable_congr hp, readN_congr hr]

end Spec.Recomp
