import Spec.JamAccumulate.Accumulate

/-! # Characterisations of jam-lean's privileged accumulate host functions (GP v0.8.1 Appendix B)

`bless`, `assign` and `designate`, restated so the refinement proofs in
`Refines/JamAccumulate/Privileged.lean` never unfold jam-lean's definitions. -/

namespace Spec.Acc

open JAM PVM AccHost

/-- Chunks of `k` octets: the `i`-th is `xs` from `k·i`, `k` long. -/
theorem chunks_eq (k : Nat) (xs : List UInt8) (n : Nat) :
    chunks k xs n = (List.range n).map fun i => (xs.drop (k * i)).take k := rfl

/-- $\mathbb{V}$, the valid validator key-set sizes. -/
theorem validKeyCount_eq (C z : Nat) :
    validKeyCount C z = (z % 3 == 0 && 2 ≤ z / 3 && z / 3 ≤ C) := rfl

/-- The privileged gas constants. -/
theorem priv_consts : Constants.CgasA = 1818 ∧ Constants.CgasBconst = 422 ∧ Constants.CgasBlinear = 20 ∧
    Constants.CgasDconst = 1100 ∧ Constants.CgasDlinear = 302 := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem CORE_eq : Result.CORE = 2 ^ 64 - 6 := rfl

/-- $\Omega_D$, `designate`. -/
theorem designate_eq (env : AccEnv) (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) :
    designate env gas ω μ c =
      charged (1100 + reg ω 8 * 302) gas ω μ c fun out =>
        if !μ.rangeReadable (reg ω 7) (336 * reg ω 8) then panic out
        else if !validKeyCount env.params.coreCount (reg ω 8) || c.1.id ≠ c.1.state.delegator then
          r7 out Result.HUH
        else
          let ks := chunks 336 (μ.readN (reg ω 7) (336 * reg ω 8)) (reg ω 8)
          let st := { c.1.state with staging := ks }
          { out with regs := setR7 out.regs Result.OK, ctx := ({ c.1 with state := st }, out.ctx.2) } := by
  unfold designate
  simp only [readMem]
  by_cases h : μ.rangeReadable (reg ω 7) (336 * reg ω 8) <;>
    simp [h, r7, updX, charged, Constants.CgasDconst, Constants.CgasDlinear]

/-- $\Omega_A$, `assign`. -/
theorem assign_eq (env : AccEnv) (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) :
    assign env gas ω μ c =
      charged 1818 gas ω μ c fun out =>
        if !μ.rangeReadable (reg ω 8) (32 * env.params.authQueueSize) then panic out
        else if reg ω 7 ≥ env.params.coreCount then r7 out Result.CORE
        else if c.1.id ≠ c.1.state.assigners.getD (reg ω 7) 0 then r7 out Result.HUH
        else if reg ω 9 ≥ 2 ^ 32 then r7 out Result.WHO
        else
          let q := chunks 32 (μ.readN (reg ω 8) (32 * env.params.authQueueSize)) env.params.authQueueSize
          let st := { c.1.state with authQueue := c.1.state.authQueue.set (reg ω 7) q,
                                     assigners := c.1.state.assigners.set (reg ω 7) (reg ω 9) }
          { out with regs := setR7 out.regs Result.OK, ctx := ({ c.1 with state := st }, out.ctx.2) } := by
  unfold assign
  simp only [readMem]
  by_cases h : μ.rangeReadable (reg ω 8) (32 * env.params.authQueueSize) <;>
    simp [h, r7, updX, charged, Constants.CgasA]

end Spec.Acc
