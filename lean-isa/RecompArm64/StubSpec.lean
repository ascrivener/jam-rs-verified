import RecompArm64.Step

/-!
# The shared stubs' contracts (agreed by groups 2b and 2c; implemented and proved by 2d)

* `PanicOK L p`: the panic stub, entered from any state holding (ϱ, φ, μ) with the fixed part
  intact, exits ☇ with ı = 0, ϱ̃ = ⊥.
* `ExitOK L e`: the common exit takes kind and payload (`statusWords`) in X13/X14 and ı in X15,
  writes the context block and returns, with ϱ̃ derived from the status (`exitCharged`).

Templates take these as hypotheses. Group 2d proves them for its stubs
(`Recomp.Arm64.Misc.panicOK_holds`, `Recomp.Arm64.Misc.exitOK_holds`).
-/

namespace Recomp.Arm64

open RecompilerCore

/-- The exits a template raises: ϱ̃ is ⊤ exactly for F and ħ (docs/recompiler-core.md §2.7), so
    the exit stub derives it from the status kind and takes no ϱ̃ argument. -/
def exitCharged : PVM.Status → Bool
  | .fault _ => true
  | .host _ => true
  | _ => false

/-- **PanicOK**: the panic stub at `p`, entered from *any* state holding φ, μ and ϱ with the
    fixed part intact (not only as some index's entry), exits ☇ with ı = 0, ϱ̃ = ⊥ and φ, μ, ϱ
    unchanged. -/
def PanicOK (L : Layout) (p : BitVec 64) : Prop :=
  ∀ (s : ArmState) (gas : UInt64) (φ : PVM.Regs) (μ : PVM.Memory),
    read_pc s = p → Fixed target L s → RegsRel target s φ → MemRel target L s μ →
    read_gpr 64 gasReg s = gas.toBitVec →
    ∃ m, 0 < m ∧ Segment target L s m ∧
      AtExit target L (target.isa.run m s) ⟨.panic, 0, gas, false, φ, μ⟩

/-- **ExitOK**: the common exit at `e`. Inputs: X13 = kind, X14 = payload (`statusWords`),
    X15 = ı; φ in X0–X12, ϱ in X19, μ in the region. It writes the context block and reaches the
    return address representing r, with ϱ̃ = `exitCharged r.status`. -/
def ExitOK (L : Layout) (e : BitVec 64) : Prop :=
  ∀ (s : ArmState) (r : PVM.Result),
    read_pc s = e → Fixed target L s → RegsRel target s r.regs → MemRel target L s r.mem →
    read_gpr 64 gasReg s = r.gas.toBitVec →
    read_gpr 64 (X 13) s = (statusWords r.status).1 →
    read_gpr 64 (X 14) s = (statusWords r.status).2 →
    read_gpr 64 (X 15) s = BitVec.ofNat 64 r.pc →
    r.charged = exitCharged r.status →
    ∃ m, 0 < m ∧ Segment target L s m ∧ AtExit target L (target.isa.run m s) r

end Recomp.Arm64
