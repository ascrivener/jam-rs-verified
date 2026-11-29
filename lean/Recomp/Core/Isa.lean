import PVM.Invocation
import PVM.Logic.Free

/-!
# The abstract ISA interface (docs/recompiler-core.md §2.1)

The core theorem is stated once, against this interface. Each target (ARM64 with LNSym first)
instantiates `Isa` and `Target` with its model and register assignment, and discharges the
obligations of `RecompilerCore.Obligations` for its templates.

Everything an obligation or relation reads from a machine state goes through the fields below,
so the target-neutral proof never unfolds an ISA model.
-/

namespace RecompilerCore

/-- An abstract deterministic, sequential machine model.

* `step` is the model's single-instruction step (LNSym's `stepi`; Sail RV64's `try_step` under
  the sequential interpreter). It is total: an error state is a state (see `Target.Cfg`).
* `gpr`, `readByte` and `pc` are the only observations the relations use.
* `CodeAt s a bs`: from address `a`, the bytes `bs` are what the model fetches as instructions.
  On LNSym that is its separate program map; on Sail RV64 it is ordinary memory. It is a
  predicate, not a function, so that both shapes fit. -/
structure Isa where
  State : Type
  Reg : Type
  step : State → State
  pc : State → BitVec 64
  gpr : State → Reg → BitVec 64
  readByte : State → BitVec 64 → BitVec 8
  CodeAt : State → BitVec 64 → List (BitVec 8) → Prop

/-- `n` steps of the model. -/
def Isa.run (M : Isa) : Nat → M.State → M.State
  | 0, s => s
  | n + 1, s => M.run n (M.step s)

/-- Little-endian 64-bit word at `a` (8 consecutive bytes, addresses mod 2^64). -/
def Isa.readWord (M : Isa) (s : M.State) (a : BitVec 64) : BitVec 64 :=
  (List.range 8).foldr
    (fun k acc => (acc <<< 8) ||| (M.readByte s (a + BitVec.ofNat 64 k)).zeroExtend 64) 0

/-- A target: an ISA plus the fixed register assignment the templates use.

* `regMap k` holds PVM register φ_k (it must be injective and disjoint from the reserved
  registers: `Target.WellFormed`).
* `gasReg` holds ϱ.
* `memBaseReg`, `permBaseReg`, `djumpBaseReg`, `ctxBaseReg` hold the bases B, T, the djump table
  and the context block (`Layout`); `exitReg` holds the return address `exitAddr`.
* `Cfg s`: the configuration every template assumes and preserves (LNSym: no error recorded;
  Sail RV64: user mode, bare addressing, the extensions used enabled, …). It is per-target and
  is one of the hypotheses listed in docs/recompiler-core.md §4. -/
structure Target where
  isa : Isa
  regMap : Fin 13 → isa.Reg
  gasReg : isa.Reg
  memBaseReg : isa.Reg
  permBaseReg : isa.Reg
  djumpBaseReg : isa.Reg
  ctxBaseReg : isa.Reg
  /-- holds the return address `exitAddr` (set by the runtime's trampoline, `NativeCall`) -/
  exitReg : isa.Reg
  Cfg : isa.State → Prop

/-- The register assignment is a projection: injective, and no PVM register shares a native
    register with ϱ or a base, and ϱ and the bases are distinct. A proof obligation of each
    target, not a hypothesis of the core theorem. -/
def Target.WellFormed (T : Target) : Prop :=
  Function.Injective T.regMap ∧
  (∀ k, T.regMap k ≠ T.gasReg ∧ T.regMap k ≠ T.memBaseReg ∧ T.regMap k ≠ T.permBaseReg ∧
    T.regMap k ≠ T.djumpBaseReg ∧ T.regMap k ≠ T.ctxBaseReg ∧ T.regMap k ≠ T.exitReg) ∧
  T.gasReg ≠ T.memBaseReg ∧ T.gasReg ≠ T.permBaseReg ∧ T.gasReg ≠ T.djumpBaseReg ∧
  T.gasReg ≠ T.ctxBaseReg ∧ T.gasReg ≠ T.exitReg ∧
  T.memBaseReg ≠ T.permBaseReg ∧ T.memBaseReg ≠ T.djumpBaseReg ∧ T.memBaseReg ≠ T.ctxBaseReg ∧
  T.memBaseReg ≠ T.exitReg ∧
  T.permBaseReg ≠ T.djumpBaseReg ∧ T.permBaseReg ≠ T.ctxBaseReg ∧ T.permBaseReg ≠ T.exitReg ∧
  T.djumpBaseReg ≠ T.ctxBaseReg ∧ T.djumpBaseReg ≠ T.exitReg ∧ T.ctxBaseReg ≠ T.exitReg

end RecompilerCore
