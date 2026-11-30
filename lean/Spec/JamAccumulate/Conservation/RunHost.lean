import Spec.JamAccumulate.Conservation.RunPut
import Spec.JamAccumulate.Dispatch

/-! # Conservation: the per-run invariant across the host calls that change no balance -/

namespace Spec.Acc

open JAM PVM AccHost

variable {e : PartialState} {j : Nat} {b : Accounts}

theorem runInv2_write (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) (h : RunInv2 e j b c.1) :
    RunInv2 e j b (write gas ω μ c).ctx.1 := by
  rw [write_eq]; unfold charged
  split
  · exact h
  · dsimp only
    split
    · exact h
    · exact runInv2_writeStep h _ _ _

theorem runInv2_checkpoint (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) (h : RunInv2 e j b c.1) :
    RunInv2 e j b (checkpoint gas ω μ c).ctx.1 := by
  rw [checkpoint_eq]; unfold charged
  split <;> exact h

theorem runInv2_yield (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) (h : RunInv2 e j b c.1) :
    RunInv2 e j b (yield gas ω μ c).ctx.1 := by
  rw [yield_eq]; unfold charged
  split
  · exact h
  · dsimp only
    split
    · exact h
    · exact runInv2_same h rfl rfl rfl rfl rfl

theorem runInv2_designate (env : AccEnv) (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) (h : RunInv2 e j b c.1) :
    RunInv2 e j b (designate env gas ω μ c).ctx.1 := by
  rw [designate_eq]; unfold charged
  split
  · exact h
  · dsimp only
    split
    · exact h
    · split
      · exact h
      · exact runInv2_same h rfl rfl rfl rfl rfl

theorem runInv2_assign (env : AccEnv) (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) (h : RunInv2 e j b c.1) :
    RunInv2 e j b (assign env gas ω μ c).ctx.1 := by
  rw [assign_eq]; unfold charged
  split
  · exact h
  · dsimp only
    split
    · exact h
    · split
      · exact h
      · split
        · exact h
        · split
          · exact h
          · exact runInv2_same h rfl rfl rfl rfl rfl

theorem runInv2_bless (env : AccEnv) (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) (h : RunInv2 e j b c.1) :
    RunInv2 e j b (bless env gas ω μ c).ctx.1 := by
  rw [bless_eq]; unfold charged
  split
  · exact h
  · dsimp only
    split
    · exact runInv2_blessStep h _ _ _ _ _ _ _ _
    · exact h

theorem runInv2_upgrade (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) (h : RunInv2 e j b c.1) :
    RunInv2 e j b (upgrade gas ω μ c).ctx.1 := by
  rw [upgrade_eq]; unfold charged
  split
  · exact h
  · cases readMem μ (reg ω 8) 32 with
    | none => exact h
    | some hh => exact runInv2_upgradeStep h _ _ _ _

theorem runInv2_query (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) (h : RunInv2 e j b c.1) :
    RunInv2 e j b (query gas ω μ c).ctx.1 := by
  rw [query_eq]; unfold charged
  split
  · exact h
  · dsimp only
    split
    · exact h
    · cases readMem μ (reg ω 8) 32 with
      | none => exact h
      | some hh =>
        dsimp only
        cases namedAccount c.1.self c.1.state.accounts (reg ω 7) with
        | none => exact h
        | some _ => exact h

theorem runInv2_solicit (env : AccEnv) (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) (h : RunInv2 e j b c.1) :
    RunInv2 e j b (solicit env gas ω μ c).ctx.1 := by
  rw [solicit_eq]; unfold charged
  split
  · exact h
  · dsimp only
    split
    · exact h
    · cases readMem μ (reg ω 8) 32 with
      | none => exact h
      | some hh => exact runInv2_solicitStep h _ _ _ _

theorem runInv2_forget (env : AccEnv) (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) (h : RunInv2 e j b c.1) :
    RunInv2 e j b (forget env gas ω μ c).ctx.1 := by
  rw [forget_eq]; unfold charged
  split
  · exact h
  · dsimp only
    split
    · exact h
    · cases readMem μ (reg ω 8) 32 with
      | none => exact h
      | some hh => exact runInv2_forgetStep h _ _ _ _ _

theorem runInv2_provide (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) (h : RunInv2 e j b c.1) :
    RunInv2 e j b (provide gas ω μ c).ctx.1 := by
  rw [provide_eq]; unfold charged
  split
  · exact h
  · dsimp only
    split
    · exact h
    · cases readMem μ (reg ω 8) (reg ω 9) with
      | none => exact h
      | some i => exact runInv2_provideStep h _ i _

end Spec.Acc
