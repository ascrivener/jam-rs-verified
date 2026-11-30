import RecompArm64.Templates.MiscEndToEnd
import RecompArm64.Templates.MemLink
import RecompArm64.Templates.ControlRust

/-!
# The end-to-end ARM64 theorem, with no hypotheses but `h64` (docs/recompiler-core.md §10)

`arm64_compile_correct'`: for every blob, on a 64-bit target, the Rust compiler returns a module
which, placed by `place` at any bases `BasesOK` accepts and entered through the entry stub
(`Called`), runs to its first return in a state related to jam-lean's Ψ result, with memory up to
GP's equality of RAM (`Equiv32`, decision D1). Every per-target obligation is discharged:

* ALU rows: `alu_templateOK` (group 2a);
* memory rows: `mem_templateOK_closed` (group 2b);
* control rows: `ControlRust.control_templateOKOn` (group 2c), whose stub hypothesis is discharged
  here (`control_stub_facts`) from group 2d's `panicOK_holds` and `exitOK_holds`, plus the stub
  offsets 64 (panic) and 76 (exit);
* `CodeSub`, `ChargeTemplateOK`, `StubsOK`: group 2d.

**Not proved here** (proved elsewhere: the host loop Ψ_H, `Refines.JamRecompRt.psi_h_native_spec`;
the Rust relocation equals `place`, `Refines.JamRecompRt.place_spec`; Ψ_M and accumulation's `Invoke`,
`psi_m_native_spec`, `invokeRefines_recomp`, with ARM64 instances in `Runtime.lean`):
* LNSym's fidelity to the CPU, the OS, the loader and the call boundary (trusted, H6:
  `NativeCallAt`, `NativeRuntime′`).
-/

namespace Recomp.Arm64

open Aeneas Aeneas.Std WP jam_recomp_arm64 Refines.JamRecompArm64 RecompilerCore Bridge.Recomp

/-- The stub blob sits at offset 0 of the code: a `CodeHas` at `codeBase` of the (nonempty) stubs
    has offset 0, so the code is at least as long as the stubs. -/
theorem stubs_code_len {L : Layout} (hst : L.CodeHas L.codeBase (arm64Backend.stubs L))
    (hx : ExitOutsideCode L) : 156 ≤ L.code.length := by
  obtain ⟨off, hoff, -, -, hle, -⟩ := hst
  have h156 := MiscRust.stubs_length_ge L
  omega

/-- A stub offset `o` with `o % 4 = 0` and `o < 156` is a code address, once the stubs are in. -/
theorem inCode_stub {L : Layout} (hst : L.CodeHas L.codeBase (arm64Backend.stubs L))
    (hx : ExitOutsideCode L) (o : Nat) (ho : o < 156) (h4 : o % 4 = 0) :
    L.InCode (L.codeBase + BitVec.ofNat 64 o) := by
  have hlen := stubs_code_len hst hx
  have e : L.codeBase + BitVec.ofNat 64 o - L.codeBase = BitVec.ofNat 64 o := by bv_omega
  have hv : (BitVec.ofNat 64 o).toNat = o := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  exact ⟨by rw [e, hv]; omega, by rw [e, hv]; exact h4⟩

theorem exitStubOf_eq (L : Layout) : ControlRust.exitStubOf L = L.codeBase + 76#64 := by
  simp only [ControlRust.exitStubOf, stubsConst, MiscRust.stub_offsets_dispatch, AluRust.okOr_ok]
  rfl

/-- **The control group's stub hypothesis holds** for the ARM64 backend (group 2d's stub theorems
    and the stub offsets). -/
theorem control_stub_facts : ∀ L : Layout, L.CodeHas (arm64Backend.stubBase L) (arm64Backend.stubs L) →
    ExitOutsideCode L → LayoutDisjoint L → L.InCode (arm64Backend.stubBase L) →
    PanicOK L (arm64Backend.panicStub L) ∧ ExitOK L (ControlRust.exitStubOf L) ∧
    Control.ControlCtxOK L (arm64Backend.panicStub L) (ControlRust.exitStubOf L) := by
  intro L hst hx hd _
  have hst' : L.CodeHas L.codeBase (arm64Backend.stubs L) := hst
  rw [MiscRust.panicStub_eq, exitStubOf_eq]
  exact ⟨MiscRust.panicOK_holds L hst' hx hd, MiscRust.exitOK_holds L hst' hx hd,
    inCode_stub hst' hx 64 (by omega) (by omega), inCode_stub hst' hx 76 (by omega) (by omega)⟩

/-- **`arm64_compile_correct'`**: for every blob, on a 64-bit target, `compile` returns a module
    whose placement at any accepted bases simulates `PVM.psi` from the entry stub to the first
    return. Only hypothesis: `h64` (64-bit `usize`). -/
theorem arm64_compile_correct' (blob : Slice U8) (h64 : 2 ^ 32 < Usize.max) :
    compile.compile blob ⦃ m => ∀ b, BasesOK (moduleOf m) b →
      CallSimulation target (place (moduleOf m) b) (Bridge.Pvm.byteArray blob) ⦄ :=
  arm64_compile_correct_of_mem_ctl Mem.Link.mem_templateOK_closed
    (ControlRust.control_templateOKOn control_stub_facts) blob h64

end Recomp.Arm64
