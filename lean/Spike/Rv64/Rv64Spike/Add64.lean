import Rv64Spike.Decode
import Rv64Spike.Spec

/-! # `add_64` compiled to one RV64 `add`

Under a register mapping `m` (PVM register `ω_i` lives in RV64 register `x(m i + 1)`), executing the
emitted word `add x(m d + 1), x(m a + 1), x(m b + 1)` with the Sail RISC-V model (decode, then
`execute`, under lean-sail's sequential interpreter) from a state that agrees with `ω` gives a state
that agrees with jam-lean's `add_64` result. Registers only: the PVM's ı′ and gas and the model's
`PC`/`nextPC` are not covered. -/

namespace Rv64Spike

open LeanRV64D LeanRV64D.Functions Sail Sail.ArchSem PreSail

/-- `FreeM.liftM` is a monad morphism on `bind`. -/
theorem liftM_bind {m : Type → Type} [Monad m] [LawfulMonad m] {E : Type} [Effect E]
    (interp : (e : E) → m (Effect.ret e)) {α β : Type} (x : FreeM E α) (f : α → FreeM E β) :
    FreeM.liftM interp (x >>= f) = FreeM.liftM interp x >>= fun a => FreeM.liftM interp (f a) := by
  induction x with
  | pure a => simp [bind, FreeM.bind, FreeM.liftM]
  | impure eff cont ih =>
    show FreeM.liftM interp (FreeM.impure eff fun r => FreeM.bind (cont r) f) = _
    simp only [FreeM.liftM, bind_assoc]
    congr 1; funext r; exact ih r

theorem interp_bind {α β : Type} (x : SailM α) (f : α → SailM β) :
    interpretSailEffects (x >>= f) = interpretSailEffects x >>= fun a => interpretSailEffects (f a) :=
  liftM_bind _ x f

theorem interp_pure {α : Type} (a : α) : interpretSailEffects (pure a : SailM α) = pure a := rfl

/-- `execute` on `add rd, rs1, rs2`: `x(rd) := x(rs1) + x(rs2)` (mod 2⁶⁴), nothing else changes. -/
theorem execute_add (s : State) (a b d : Fin 31) (va vb : BitVec 64)
    (ha : getX s a = some va) (hb : getX s b = some vb) :
    interpretSailEffects (execute (.Make_instruction_R (.RTYPE (ridx b, ridx a, ridx d, .ADD)))) s =
      .ok RETIRE_SUCCESS (setX s d (va + vb)) := by
  simp only [execute, execute_Make_instruction_R, interp_bind, interp_pure]
  simp only [EStateM.bind, bind, interp_rX, ha, hb, interp_wX]
  rfl

/-- The register relation: PVM register `ω_i` is held in `x(m i + 1)`. -/
def Agrees (m : Fin 13 → Fin 31) (ω : PVM.Regs) (s : State) : Prop :=
  ∀ i, getX s (m i) = some (ω.get i).toBitVec

/-- What decoding `encAdd` gives: the effect tree of the Sail decoder on the word is "read the
    Zicfilp landing-pad guard, discard it, return `RTYPE (rs2, rs1, rd, ADD)`", for `rd ≠ 0`
    (`add x0, x0, x2..x5` are Zihintntl hints). **Not proved in this spike** (docs/spike-rv64.md,
    "The decode stall"): `simp` reduces the 31k-line decoder to exactly this right-hand side, but
    elaboration then runs out of memory. It is a hypothesis of `add64_template`, so that theorem
    proves the `execute` half and the composition, conditional on decoding. -/
def DecodeAddSpec : Prop :=
  ∀ rd rs1 rs2 : BitVec 5, rd ≠ 0 →
    ext_decode (encAdd rd rs1 rs2) =
      (do let _ ← currentlyEnabled .Ext_Zicfilp
          pure (.Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, .ADD))))

/-- The decoder's one state read on the way to `add` (the Zicfilp landing-pad guard reads the
    privilege level and an envcfg/seccfg CSR) succeeds and changes nothing. -/
def LpadReadable (s : State) : Prop :=
  ∃ b, interpretSailEffects (currentlyEnabled .Ext_Zicfilp) s = .ok b s

/-- The 5-bit register field for `x(k+1)`. -/
def rbits (k : Fin 31) : BitVec 5 := BitVec.ofNat 5 (k.val + 1)

theorem rbits_ne_zero (k : Fin 31) : rbits k ≠ 0 := by
  have hk := k.isLt
  intro h
  have := congrArg BitVec.toNat h
  simp [rbits] at this
  omega

theorem ridx_eq (k : Fin 31) : ridx k = .Regidx (rbits k) := rfl

/-- **The `add_64` template.** For an injective mapping `m`, any PVM instruction
    `add_64 ω_D = ω_A + ω_B`, and any model state `s` agreeing with `ω` whose landing-pad read
    succeeds, and assuming `DecodeAddSpec`: decoding and executing `encAdd` on the mapped registers succeeds with
    `RETIRE_SUCCESS`, its only effect is to set `x(m d + 1)` to `ω_A + ω_B` (mod 2⁶⁴), and the
    result agrees with jam-lean's `PVM.Program.exec` registers. -/
theorem add64_template (m : Fin 13 → Fin 31) (hm : Function.Injective m)
    (P : PVM.Program) (pc : Nat) (μ : PVM.Memory) (ω : PVM.Regs) (a b d : PVM.RegIdx)
    (s : State) (h : Agrees m ω s) (hlp : LpadReadable s) (hdec : DecodeAddSpec) :
    let s' := setX s (m d) (ω.get a + ω.get b).toBitVec
    interpretSailEffects (ext_decode (encAdd (rbits (m d)) (rbits (m a)) (rbits (m b))) >>= execute) s
        = .ok RETIRE_SUCCESS s'
      ∧ Agrees m (P.exec pc (.threeReg .add64 a b d) ω μ).regs s' := by
  intro s'
  refine ⟨?_, ?_⟩
  · obtain ⟨c, hc⟩ := hlp
    rw [interp_bind, hdec _ _ _ (rbits_ne_zero _), interp_bind]
    simp only [EStateM.bind, bind, hc]
    change interpretSailEffects
      (execute (.Make_instruction_R (.RTYPE (ridx (m b), ridx (m a), ridx (m d), .ADD)))) s = _
    rw [execute_add s (m a) (m b) (m d) _ _ (h a) (h b)]
    simp [s', UInt64.toBitVec_add]
  · intro i
    rw [Spec.exec_add64_regs, getX_setX]
    by_cases hi : i = d
    · subst hi; simp [PVM.Regs.get, UInt64.toBitVec_add]
    · have : m i ≠ m d := fun e => hi (hm e)
      have hv : (d : Nat) ≠ i := fun e => hi (Fin.ext e).symm
      simp [this, PVM.Regs.get, hv, h i]

/-- The spike's fixed mapping: `ω_0 … ω_12` in `x5 … x17` (`t0`–`t2`, `s0`, `s1`, `a0`–`a7`). -/
def pvmReg (i : Fin 13) : Fin 31 := ⟨i.val + 4, by omega⟩

theorem pvmReg_injective : Function.Injective pvmReg := fun a b h => by
  simp [pvmReg, Fin.ext_iff] at h; exact Fin.ext h

/-- `add64_template` under the fixed mapping. -/
theorem add64_fixed (P : PVM.Program) (pc : Nat) (μ : PVM.Memory) (ω : PVM.Regs)
    (a b d : PVM.RegIdx) (s : State) (h : Agrees pvmReg ω s) (hlp : LpadReadable s)
    (hdec : DecodeAddSpec) :
    let s' := setX s (pvmReg d) (ω.get a + ω.get b).toBitVec
    interpretSailEffects
        (ext_decode (encAdd (rbits (pvmReg d)) (rbits (pvmReg a)) (rbits (pvmReg b))) >>= execute) s
        = .ok RETIRE_SUCCESS s'
      ∧ Agrees pvmReg (P.exec pc (.threeReg .add64 a b d) ω μ).regs s' :=
  add64_template pvmReg pvmReg_injective P pc μ ω a b d s h hlp hdec

end Rv64Spike
