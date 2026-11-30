import Spec.JamAccumulate.Conservation.RunHost
import Spec.JamAccumulate.Conservation.RunNew
import Spec.JamAccumulate.Conservation.RunEject
import Spec.JamAccumulate.Conservation.Run

/-! # Conservation: every host call keeps the per-run invariant (`stepOK`) -/

namespace Spec.Acc

open JAM PVM AccHost

variable {e : PartialState} {j : Nat} {b : Accounts}

theorem runInv2_supervisor (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) (h : RunInv2 e j b c.1) :
    RunInv2 e j b (supervisor gas ω μ c).ctx.1 := by
  rw [supervisor_eq]; unfold charged
  split
  · exact h
  · exact runInv2_supervisorStep h _ _

theorem runInv2_new (env : AccEnv) (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) (h : RunInv2 e j b c.1)
    (hr : IdRoom c.1.state.accounts) : RunInv2 e j b (new env gas ω μ c).ctx.1 := by
  rw [new_eq]; unfold charged
  split
  · exact h
  · cases readMem μ (reg ω 10) 60 with
    | none => exact h
    | some bs => exact runInv2_newStep h hr _ _ _ _ bs

theorem runInv2_eject (env : AccEnv) (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) (h : RunInv2 e j b c.1)
    (hr : IdRoom c.1.state.accounts) : RunInv2 e j b (eject env gas ω μ c).ctx.1 := by
  rw [eject_eq]; unfold charged
  split
  · exact h
  · exact runInv2_ejectStep h hr _ _

theorem runInv2_transferHost (env : AccEnv) (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx) (h : RunInv2 e j b c.1) :
    RunInv2 e j b (transfer env gas ω μ c).ctx.1 := by
  rw [transfer_eq]
  dsimp only
  generalize (if reg ω 12 = 0 then some [] else readMem μ (reg ω 12) env.params.memoSize) = mo
  cases mo with
  | none =>
    unfold charged
    by_cases hg : gas < 575 <;> simp only [hg, ↓reduceIte, AccHost.panic] <;> exact h
  | some memo =>
    dsimp only
    cases hT : transferCode c.1 (tgt (reg ω 7) c.1.id) (tgt (reg ω 8) c.1.id) (reg ω 9) (reg ω 10)
        (reg ω 11) (reg ω 12) with
    | error e' =>
      dsimp only; unfold charged
      by_cases hg : gas < 575 <;> simp only [hg, ↓reduceIte, r7] <;> exact h
    | ok d' =>
      dsimp only; unfold charged
      by_cases hg : gas < 575 + if reg ω 12 = 0 then 0 else reg ω 11
      · simp only [hg, ↓reduceIte]; exact h
      · simp only [hg, ↓reduceIte, r7, updX]
        exact runInv2_transfer h hT memo

/-- **Every host call keeps the per-run invariant** at contexts with room for `new`'s ids. -/
theorem stepOK (e : PartialState) (j : Nat) (b : Accounts) : StepOK e j b := by
  intro env n gas ω μ c h hr
  unfold dispatch
  split
  · rw [hostGas_ctx]; exact h
  · rw [hostGrowHeap_ctx]; exact h
  · rw [hostFetch_ctx]; exact h
  · rw [hostLookup_ctx]; exact h
  · rw [hostRead_ctx]; exact h
  · exact runInv2_write gas ω μ c h
  · rw [hostInfo_ctx]; exact h
  · exact runInv2_bless env gas ω μ c h
  · exact runInv2_assign env gas ω μ c h
  · exact runInv2_designate env gas ω μ c h
  · exact runInv2_checkpoint gas ω μ c h
  · exact runInv2_new env gas ω μ c h hr
  · exact runInv2_upgrade gas ω μ c h
  · exact runInv2_transferHost env gas ω μ c h
  · exact runInv2_eject env gas ω μ c h hr
  · exact runInv2_query gas ω μ c h
  · exact runInv2_solicit env gas ω μ c h
  · exact runInv2_forget env gas ω μ c h
  · exact runInv2_yield gas ω μ c h
  · exact runInv2_provide gas ω μ c h
  · exact runInv2_supervisor gas ω μ c h
  · split <;> exact h

/-- **Each run's outcome meets `RunOut`**, given room for `new`'s ids (`AccRoom`, findings F8). -/
theorem accOne_runOut (params : Params) (entropy : List UInt8) (slot : Nat) (e : PartialState)
    (t : List DeferredTransfer) (r : List WorkReport) (f : Std.ExtTreeMap Nat Nat) (s : Nat)
    (hroom : AccRoom params entropy slot e t r f s) :
    RunOut e t s (accOne params entropy slot e t r f s) :=
  runOut_accOne params entropy slot e t r f s (fun _ _ => stepOK _ _ _) hroom

/-- **accPar never creates value**, given room for `new`'s ids in every run (findings F8). -/
theorem accPar_supply_le (params : Params) (entropy : List UInt8) (slot : Nat) (e : PartialState)
    (t : List DeferredTransfer) (r : List WorkReport) (f : Std.ExtTreeMap Nat Nat)
    (hroom : ∀ s, AccRoom params entropy slot e t r f s)
    (eStar : PartialState) (tStar : List DeferredTransfer) (bStar : List (Nat × List UInt8))
    (uStar : List (Nat × Nat))
    (h : accPar params entropy slot e t r f = .ok (eStar, tStar, bStar, uStar)) :
    supply eStar.accounts tStar ≤ supply e.accounts t :=
  accPar_supply_le_of params entropy slot e t r f (fun s => accOne_runOut params entropy slot e t r f s (hroom s))
    eStar tStar bStar uStar h

end Spec.Acc
