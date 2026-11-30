import JAM.Accumulate

/-! # `JAM.AccHost.dispatch` case by case

One equation per host-call id, so the handler proof never unfolds `dispatch`. -/

namespace Spec.Acc

open JAM PVM AccHost

theorem dispatch_0 (env : AccEnv) (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) :
    dispatch env 0 gas ω μ c = hostGas gas ω μ c := rfl

theorem dispatch_1 (env : AccEnv) (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) :
    dispatch env 1 gas ω μ c = hostGrowHeap gas ω μ env.code c := rfl

theorem dispatch_2 (env : AccEnv) (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) :
    dispatch env 2 gas ω μ c = hostFetch gas ω μ { params := env.params, entropy := some env.entropy, accInputs := some env.inputs } c := rfl

theorem dispatch_3 (env : AccEnv) (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) :
    dispatch env 3 gas ω μ c = hostLookup gas ω μ c.1.self c.1.state.accounts c := rfl

theorem dispatch_4 (env : AccEnv) (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) :
    dispatch env 4 gas ω μ c = hostRead gas ω μ c.1.self c.1.state.accounts c := rfl

theorem dispatch_5 (env : AccEnv) (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) :
    dispatch env 5 gas ω μ c = write gas ω μ c := rfl

theorem dispatch_6 (env : AccEnv) (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) :
    dispatch env 6 gas ω μ c = hostInfo gas ω μ c.1.self c.1.state.accounts c := rfl

theorem dispatch_16 (env : AccEnv) (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) :
    dispatch env 16 gas ω μ c = bless env gas ω μ c := rfl

theorem dispatch_17 (env : AccEnv) (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) :
    dispatch env 17 gas ω μ c = assign env gas ω μ c := rfl

theorem dispatch_18 (env : AccEnv) (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) :
    dispatch env 18 gas ω μ c = designate env gas ω μ c := rfl

theorem dispatch_19 (env : AccEnv) (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) :
    dispatch env 19 gas ω μ c = checkpoint gas ω μ c := rfl

theorem dispatch_20 (env : AccEnv) (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) :
    dispatch env 20 gas ω μ c = new env gas ω μ c := rfl

theorem dispatch_21 (env : AccEnv) (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) :
    dispatch env 21 gas ω μ c = upgrade gas ω μ c := rfl

theorem dispatch_22 (env : AccEnv) (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) :
    dispatch env 22 gas ω μ c = transfer env gas ω μ c := rfl

theorem dispatch_23 (env : AccEnv) (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) :
    dispatch env 23 gas ω μ c = eject env gas ω μ c := rfl

theorem dispatch_24 (env : AccEnv) (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) :
    dispatch env 24 gas ω μ c = query gas ω μ c := rfl

theorem dispatch_25 (env : AccEnv) (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) :
    dispatch env 25 gas ω μ c = solicit env gas ω μ c := rfl

theorem dispatch_26 (env : AccEnv) (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) :
    dispatch env 26 gas ω μ c = forget env gas ω μ c := rfl

theorem dispatch_27 (env : AccEnv) (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) :
    dispatch env 27 gas ω μ c = yield gas ω μ c := rfl

theorem dispatch_28 (env : AccEnv) (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) :
    dispatch env 28 gas ω μ c = provide gas ω μ c := rfl

theorem dispatch_29 (env : AccEnv) (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) :
    dispatch env 29 gas ω μ c = supervisor gas ω μ c := rfl

/-- An unknown id: charge $\mathsf{M}_\emptyset = 1000$, $\varphi'_7 = $ WHAT. -/
theorem dispatch_other (env : AccEnv) (n gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx)
    (hn : n ∉ [0, 1, 2, 3, 4, 5, 6, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]) :
    dispatch env n gas ω μ c =
      if gas < 1000 then ⟨.oog, 0, setR7 ω Result.WHAT, μ, c⟩
      else ⟨.cont, gas - 1000, setR7 ω Result.WHAT, μ, c⟩ := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29⟩ := hn
  unfold dispatch
  split <;> first | omega | rfl

end Spec.Acc

namespace Spec.Acc
open JAM PVM

/-- `gas` touches no memory. -/
theorem hostGas_mem {X : Type} (gas : Nat) (ω : Regs) (μ : Memory) (x : X) : (hostGas gas ω μ x).mem = μ := by
  unfold hostGas charged; split <;> rfl

end Spec.Acc
