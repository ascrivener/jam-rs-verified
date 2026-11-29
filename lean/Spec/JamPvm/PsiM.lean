import PVM.Invocation

/-! # Characterisation of jam-lean's argument invocation $\Psi_M$ (GP v0.8.1 §A.8)

`Refines/JamPvm/PsiM.lean` uses jam-lean's `psiM`, `invocationResult` and `Memory.rangeReadable`
only through these lemmas. -/

namespace Spec.Pvm.PsiM

open PVM

/-- $\Psi_M$ (GP v0.8.1 §A.8): $Y$, then $\Psi_H$ and $R$; $(0, \text{☇}, x)$ if $Y$ fails. -/
theorem psiM_eq {X : Type} (b : ByteArray) (i : Nat) (gas : UInt64) (a : ByteArray) (f : HostFn X)
    (x : X) : psiM b i gas a f x =
      match standardInit b a with
      | none => (0, .panic, x)
      | some (p, ω, μ) => invocationResult gas (psiH p i gas ω μ f x) := rfl

/-- $R$ of $\Psi_M$ (GP v0.8.1 §A.8), with $u = \varrho - \varrho'$: on $\infty$ the output is $\infty$; on $\blacksquare$ it is
    $\mu'[\varphi'_7 \dots+\varphi'_8]$ if that range is readable and the empty blob otherwise; on every other exit ☇. -/
theorem invocationResult_eq {X : Type} (gas : UInt64) (r : HostRunResult X) :
    invocationResult gas r =
      match r.status with
      | .oog => (gas.toNat - r.gas.toNat, .oog, r.ctx)
      | .halt =>
        if r.mem.rangeReadable (r.regs.get 7).toNat (r.regs.get 8).toNat then
          (gas.toNat - r.gas.toNat,
            .ok ⟨(r.mem.readN (r.regs.get 7).toNat (r.regs.get 8).toNat).toArray⟩, r.ctx)
        else (gas.toNat - r.gas.toNat, .ok ByteArray.empty, r.ctx)
      | _ => (gas.toNat - r.gas.toNat, .panic, r.ctx) := rfl

/-- $\mathbb{N}_{a \dots+n} \subseteq \mathbb{V}_\mu$, page by page. -/
theorem rangeReadable_eq (μ : Memory) (a n : Nat) :
    μ.rangeReadable a n = (n == 0 || (decide (a + n ≤ 2 ^ 32) &&
      (List.range ((a + n - 1) / 4096 + 1 - a / 4096)).all
        fun k => μ.readable ((a / 4096 + k) * 4096))) := by
  simp [Memory.rangeReadable, pageSize]

end Spec.Pvm.PsiM
