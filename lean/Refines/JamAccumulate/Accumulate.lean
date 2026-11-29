import Refines.JamAccumulate.General
import Refines.JamAccumulate.Ctx
import Bridge.JamAccumulate
import Spec.JamAccumulate.Accumulate

/-! # The accumulate host functions `write`, `checkpoint`, `yield` refine jam-lean's

Each host function of `crates/jam-accumulate/src/host/accumulate.rs` takes the accumulation context
`(x, y)` (`ctx.AccCtx`, read through `Bridge.Acc.ctxOf`). Each theorem holds for every memory
instance meeting `MemOK`, and returns the context invariant `CtxInv`. The proofs use jam-lean only
through `Spec/JamAccumulate/*.lean` and `Spec/JamAccount.lean`. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamAccumulate

open jam_accumulate Bridge Bridge.Pvm Bridge.Acc Bridge.JamCollections Refines.JamCollections

/-- A Rust accumulate host-call result agrees with jam-lean's `HostOut AccCtx`: exit reason, gas,
    registers, memory (through `R`) and context (through `ctxOf`). -/
def AgreesAcc {M : Type} (R : M → PVM.Memory → Prop)
    (r : (jam_pvm.psi_h.HostStatus × U64) × Std.Array U64 13#usize × M × ctx.AccCtx)
    (o : JAM.HostOut JAM.AccCtx) : Prop :=
  hostStatusOf r.1.1 = o.status ∧ r.1.2.val = o.gas ∧ regsOf r.2.1 = o.regs ∧ R r.2.2.1 o.mem ∧
    ctxOf r.2.2.2 = o.ctx

/-- $\Omega_C$, `checkpoint`. It touches no memory: jam-lean's memory is returned unchanged. -/
theorem host_checkpoint_spec (gas : U64) (regs : Std.Array U64 13#usize) (μ : PVM.Memory)
    (c : ctx.AccCtx) (hc : CtxInv c) :
    host.accumulate.host_checkpoint gas regs c ⦃ r =>
      let o := JAM.AccHost.checkpoint gas.val (regsOf regs) μ (ctxOf c)
      hostStatusOf r.1.1 = o.status ∧ r.1.2.val = o.gas ∧ regsOf r.2.1 = o.regs ∧ o.mem = μ ∧
        ctxOf r.2.2 = o.ctx ∧ CtxInv r.2.2 ⦄ := by
  unfold host.accumulate.host_checkpoint
  step with charge_spec gas (some 103#u64) 103 (by simp [GasIs]) as ⟨g, hg⟩
  rw [Spec.Acc.checkpoint_eq, charged_of_charge hg]
  cases g with
  | none => simp [hostStatusOf, hc]
  | some left =>
    dsimp only
    have hcl := cloneId_implications c.x
    simp only [ctx.Implications.Insts.CoreCloneClone] at hcl
    rw [hcl]
    simp only [bind_tc_ok]
    step as ⟨regs1, hregs1⟩
    simp only [WP.spec_ok, hostStatusOf, true_and]
    refine ⟨by rw [hregs1, regsOf_set7], ?_, ⟨hc.1, hc.1⟩⟩
    simp [ctxOf]

/-- `yield`'s copy of the 32 hash octets. -/
@[step] theorem host_yield_loop_spec (hv : alloc.vec.Vec U8) (h : Std.Array U8 32#usize) (i : Usize)
    (hl : hv.val.length = 32) (hi : i.val ≤ 32) :
    host.accumulate.host_yield_loop hv h i ⦃ r => r.val = h.val.take i.val ++ hv.val.drop i.val ⦄ := by
  unfold host.accumulate.host_yield_loop
  split
  · step*
    rw [r_post, i2_post, a_post]
    apply List.ext_getElem
    · simp [hl]; omega
    · intro j h1 h2
      simp only [Std.Array.set_val_eq, List.getElem_append, List.length_take, List.length_set,
        List.getElem_take, List.getElem_set, List.getElem_drop, i1_post]
      simp at h1 h2 ⊢
      split <;> split <;> (try split) <;> first | rfl | omega | (congr 1; omega)
  · have : i.val = 32 := by scalar_tac
    simp [this, hl]
termination_by 32 - i.val
decreasing_by scalar_tac

/-- $\Omega_{\text{♉}}$, `yield`. -/
theorem host_yield_spec {M : Type} (inst : jam_pvm.mem.Mem M) (R : M → PVM.Memory → Prop)
    (hok : MemOK inst R) (gas : U64) (regs : Std.Array U64 13#usize) (m : M) (μ : PVM.Memory)
    (hR : R m μ) (c : ctx.AccCtx) (hc : CtxInv c) (h64 : 2 ^ 32 < Usize.max) :
    host.accumulate.host_yield inst gas regs m c ⦃ r =>
      AgreesAcc R r (JAM.AccHost.yield gas.val (regsOf regs) μ (ctxOf c)) ∧ CtxInv r.2.2.2 ⦄ := by
  unfold host.accumulate.host_yield
  step with charge_spec gas (some 98#u64) 98 (by simp [GasIs]) as ⟨g, hg⟩
  rw [Spec.Acc.yield_eq, charged_of_charge hg]
  cases g with
  | none => simp [AgreesAcc, hostStatusOf, hR, hc]
  | some left =>
    dsimp only
    step as ⟨o, ho⟩
    rw [reg7, ← ho]
    step with read_mem_spec inst R hok m μ hR o 32#u64 h64 as ⟨o1, ho1⟩
    rw [Spec.Acc.readMem_eq] at ho1
    rw [Spec.Acc.accReadMem_eq]
    cases o1 with
    | none =>
      simp only [Option.map_none] at ho1
      split at ho1
      · simp at ho1
      · rename_i hnr
        simp [hnr, Spec.Acc.panic_eq, AgreesAcc, hostStatusOf, hR, hc]
    | some hv =>
      simp only [Option.map_some] at ho1
      split at ho1
      · rename_i hrd
        simp only [Option.some.injEq] at ho1
        have hl : hv.val.length = 32 := by
          have := congrArg List.length ho1
          simpa [bytes, Spec.Pvm.length_readN] using this
        step as ⟨h1, hh1⟩
        have hk : octets32 h1 = μ.readN o.val 32 := by
          rw [← ho1]; simp [octets32, bytes, hh1]
        step as ⟨regs1, hregs1⟩
        simp only [hrd, ↓reduceIte, Spec.Acc.r7_eq, Spec.Acc.updX_eq, WP.spec_ok, AgreesAcc,
          hostStatusOf, true_and]
        refine ⟨⟨by rw [hregs1, regsOf_set7]; simp [Spec.Acc.OK_eq, host.general.OK], hR, ?_⟩, ?_⟩
        · simp [ctxOf, implicationsOf, hk]
        · exact ⟨⟨hc.1.1, hc.1.2.1, hc.1.2.2⟩, hc.2⟩
      · simp at ho1

end Refines.JamAccumulate
