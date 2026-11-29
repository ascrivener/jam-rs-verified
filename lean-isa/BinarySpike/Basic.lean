import Arm.Exec
import PVMLemmas.Memory
import PVMLemmas.Flags
import Aeneas

/-!
# Binary spike: the shape of a binary-level theorem

A function compiled by rustc is a list of machine words at an entry address `e`. The theorems in
`BinarySpike/` say: from an AAPCS64 entry state, LNSym's `run` reaches, in finitely many steps,

* a **return** (`Returns`) with the Aeneas function's result in `X0`, when the Aeneas function
  returns `ok v`; or
* the first instruction of one of the function's **panic blocks** (`Panics`), when the Aeneas
  function fails. Under `panic = "abort"` every panic block calls a `core::panicking` function that
  aborts, so the panic sites are not distinguished.

`Outcome` packages the two cases. Since it requires `ok` or `fail`, a theorem
`Reaches s (Outcome …(f args))` also proves that `f args` is neither `div` nor any other effect,
and that the machine run terminates.

Kernel-only: no SAT-backed or kernel-skipping tactics (see CLAUDE.md, Axioms).
-/

namespace BinarySpike

open BitVec Aeneas Aeneas.Std

/-! ## Code -/

/-- The words `ws` sit at `a, a + 4, …` in LNSym's program map. -/
def WordsAt (s : ArmState) (a : BitVec 64) (ws : List (BitVec 32)) : Prop :=
  ∀ k (h : k < ws.length), fetch_inst (a + BitVec.ofNat 64 (4 * k)) s = some ws[k]

/-- One step at word `k` of the code: LNSym executes the instruction the word decodes to. The code
    is stated about a base state `s₀` whose program map `s` shares. -/
theorem stepi_at {s s₀ : ArmState} {a : BitVec 64} {ws : List (BitVec 32)} (hc : WordsAt s₀ a ws)
    (k : Nat) (hk : k < ws.length) (hf : fetch_inst (a + BitVec.ofNat 64 (4 * k)) s =
      fetch_inst (a + BitVec.ofNat 64 (4 * k)) s₀)
    (herr : read_err s = StateError.None) (hpc : read_pc s = a + BitVec.ofNat 64 (4 * k))
    {i : ArmInst} (hd : decode_raw_inst ws[k] = some i) : stepi s = exec_inst i s := by
  unfold stepi
  rw [herr]
  simp only [hpc, hf, hc k hk, hd]

/-! ## Runs -/

/-- Some number of steps from `s` reach a state satisfying `P`. -/
def Reaches (s : ArmState) (P : ArmState → Prop) : Prop := ∃ n, P (run n s)

theorem Reaches.here {s : ArmState} {P : ArmState → Prop} (h : P s) : Reaches s P := ⟨0, h⟩

theorem Reaches.step {s : ArmState} {P : ArmState → Prop} (h : Reaches (stepi s) P) :
    Reaches s P := by
  obtain ⟨n, hn⟩ := h; exact ⟨n + 1, hn⟩

theorem Reaches.congr {s s' : ArmState} {P : ArmState → Prop} (e : s = s') (h : Reaches s' P) :
    Reaches s P := e ▸ h

theorem Reaches.mono {s : ArmState} {P Q : ArmState → Prop} (h : Reaches s P)
    (hPQ : ∀ s', P s' → Q s') : Reaches s Q := by
  obtain ⟨n, hn⟩ := h; exact ⟨n, hPQ _ hn⟩

/-! ## AAPCS64 return, panics, outcome -/

/-- Register `X n`. -/
abbrev X (n : Nat) : BitVec 5 := BitVec.ofNat 5 n

/-- The stack pointer (LNSym's `read_gpr 64 31`). -/
abbrev sp (s : ArmState) : BitVec 64 := read_gpr 64 31#5 s

/-- `s` is an AAPCS64 return from the call that started in `s₀`, for a function whose stack frame
    is the `frame` bytes below the entry stack pointer:
    * no error, and the pc is the entry link register `X30`;
    * the stack pointer and the callee-saved registers `X19`–`X29` are as at entry;
    * the program map is unchanged, and so is every memory byte outside `[sp₀ - frame, sp₀)`.
    Caller-saved registers (`X0`–`X18`, `X30`) and the flags are not constrained here. -/
structure Returns (s₀ s : ArmState) (frame : Nat) : Prop where
  err : read_err s = StateError.None
  pc : read_pc s = read_gpr 64 30#5 s₀
  sp_eq : sp s = sp s₀
  callee : ∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 29 → read_gpr 64 r s = read_gpr 64 r s₀
  code : ∀ a, fetch_inst a s = fetch_inst a s₀
  mem : ∀ a, frame ≤ (a - (sp s₀ - BitVec.ofNat 64 frame)).toNat → read_mem a s = read_mem a s₀

/-- `s` is at the first instruction of one of the panic blocks at offsets `offs` from the entry
    `e`, with no error. -/
def Panics (e : BitVec 64) (offs : List Nat) (s : ArmState) : Prop :=
  read_err s = StateError.None ∧ ∃ o ∈ offs, read_pc s = e + BitVec.ofNat 64 o

/-- The machine state `s` matches the Aeneas result `r`: a return carrying the result (`res s v`
    says how the result sits in registers), or a panic when `r` fails. -/
def Outcome {α : Type} (s₀ : ArmState) (frame : Nat) (e : BitVec 64) (offs : List Nat)
    (res : ArmState → α → Prop) (r : Result α) (s : ArmState) : Prop :=
  (∃ v, r = .ok v ∧ Returns s₀ s frame ∧ res s v) ∨ (∃ err, r = .fail err ∧ Panics e offs s)

/-! ## Aeneas's checked arithmetic, as cases -/

theorem tryMk_ok {ty : UScalarTy} {n : Nat} (h : n < 2 ^ ty.numBits) :
    ∃ z, UScalar.tryMk ty n = .ok z ∧ z.val = n := by
  have := UScalar.tryMkOpt_eq ty n
  cases hh : UScalar.tryMkOpt ty n with
  | none => simp [hh, UScalar.inBounds] at this; omega
  | some z => exact ⟨z, by simp [UScalar.tryMk, Result.ofOption, hh], by simp [hh] at this; exact this.1⟩

theorem tryMk_fail {ty : UScalarTy} {n : Nat} (h : 2 ^ ty.numBits ≤ n) :
    ∃ e, UScalar.tryMk ty n = .fail e := by
  have := UScalar.tryMkOpt_eq ty n
  cases hh : UScalar.tryMkOpt ty n with
  | none => exact ⟨.integerOverflow, by simp [UScalar.tryMk, Result.ofOption, hh]⟩
  | some z => simp [hh, UScalar.inBounds] at this; omega

/-- A leaf return (no stack frame): registers `X19`–`X31` (so `sp` and the callee-saved registers),
    code and memory as at entry. -/
theorem Returns.leaf {s₀ s : ArmState} (herr : read_err s = StateError.None)
    (hpc : read_pc s = read_gpr 64 30#5 s₀)
    (hgpr : ∀ k : BitVec 5, 19 ≤ k.toNat → read_gpr 64 k s = read_gpr 64 k s₀)
    (hcode : ∀ a, fetch_inst a s = fetch_inst a s₀) (hmem : ∀ a, read_mem a s = read_mem a s₀) :
    Returns s₀ s 0 :=
  ⟨herr, hpc, hgpr 31#5 (by decide), fun k hk _ => hgpr k hk, hcode, fun a _ => hmem a⟩

end BinarySpike
