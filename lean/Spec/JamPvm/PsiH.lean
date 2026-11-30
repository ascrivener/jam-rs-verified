import PVM.Invocation
import PVM.Theorems.Invocation
import Spec.JamPvm.Exec
import PVM.Theorems.BlobLimits
import PVM.Theorems.Termination

/-! # Characterisation of jam-lean's host-call invocation $\Psi_H$ (GP v0.8.1 §A.6)

`Refines/JamPvm/PsiH.lean` uses only these lemmas, never jam-lean's definitions directly. The
equation for $\Psi_H^{\ast}$ and the measure facts are jam-lean's own theorems
(`PVM.Theorems.Invocation`), restated. -/

namespace Spec.Pvm.PsiH

open PVM

/-- $\Psi_H^{\ast}$'s defining equation, for a handler that does not add gas (jam-lean's
    `PVM.psiHStar_eq`). -/
theorem psiHStar_eq {X : Type} (p : ByteArray) (i : Nat) (gas : UInt64) (ch : Bool) (ω : Regs)
    (μ : Memory) (f : HostFn X) (hf : f.GasNonIncreasing) (x : X) :
    psiHStar p i gas ch ω μ f x =
      match (psi p i gas ch ω μ).status with
      | .host h =>
        match (f h.toNat (psi p i gas ch ω μ).gas (psi p i gas ch ω μ).regs
            (psi p i gas ch ω μ).mem x).status with
        | .cont => psiHStar p (blobNext p (psi p i gas ch ω μ).pc)
            (f h.toNat (psi p i gas ch ω μ).gas (psi p i gas ch ω μ).regs (psi p i gas ch ω μ).mem x).gas
            (psi p i gas ch ω μ).charged
            (f h.toNat (psi p i gas ch ω μ).gas (psi p i gas ch ω μ).regs (psi p i gas ch ω μ).mem x).regs
            (f h.toNat (psi p i gas ch ω μ).gas (psi p i gas ch ω μ).regs (psi p i gas ch ω μ).mem x).mem f
            (f h.toNat (psi p i gas ch ω μ).gas (psi p i gas ch ω μ).regs (psi p i gas ch ω μ).mem x).ctx
        | s => { status := s.toStatus, pc := (psi p i gas ch ω μ).pc,
                 gas := (f h.toNat (psi p i gas ch ω μ).gas (psi p i gas ch ω μ).regs
                   (psi p i gas ch ω μ).mem x).gas,
                 charged := (psi p i gas ch ω μ).charged,
                 regs := (f h.toNat (psi p i gas ch ω μ).gas (psi p i gas ch ω μ).regs
                   (psi p i gas ch ω μ).mem x).regs,
                 mem := (f h.toNat (psi p i gas ch ω μ).gas (psi p i gas ch ω μ).regs
                   (psi p i gas ch ω μ).mem x).mem,
                 ctx := (f h.toNat (psi p i gas ch ω μ).gas (psi p i gas ch ω μ).regs
                   (psi p i gas ch ω μ).mem x).ctx }
      | _ => { status := (psi p i gas ch ω μ).status, pc := (psi p i gas ch ω μ).pc,
               gas := (psi p i gas ch ω μ).gas, charged := (psi p i gas ch ω μ).charged,
               regs := (psi p i gas ch ω μ).regs, mem := (psi p i gas ch ω μ).mem, ctx := x } :=
  PVM.psiHStar_eq p i gas ch ω μ f hf x

theorem psiH_eq {X : Type} (p : ByteArray) (i : Nat) (gas : UInt64) (ω : Regs) (μ : Memory)
    (f : HostFn X) (x : X) : psiH p i gas ω μ f x = psiHStar p i gas false ω μ f x := rfl

theorem blobNext_eq (p : ByteArray) (i : Nat) :
    blobNext p i = match Blob.parse? p with
      | some P => P.next i
      | none => i := rfl

theorem toStatus_cont : HostStatus.toStatus .cont = .cont := rfl
theorem toStatus_panic : HostStatus.toStatus .panic = .panic := rfl
theorem toStatus_oog : HostStatus.toStatus .oog = .oog := rfl

/-- After a host call that continues, the measure of the re-entry is below the measure of the
    call (jam-lean's `psi_host_measure` and `runMeasure_mono_gas`). -/
theorem host_measure_lt {p : ByteArray} {i : Nat} {gas : UInt64} {ch : Bool} {ω : Regs}
    {μ : Memory} {h : UInt64} (hs : (psi p i gas ch ω μ).status = .host h) {g' : UInt64}
    (hg : g'.toNat ≤ (psi p i gas ch ω μ).gas.toNat) :
    runMeasure p (blobNext p (psi p i gas ch ω μ).pc) g' (psi p i gas ch ω μ).charged <
      runMeasure p i gas ch :=
  Nat.lt_of_le_of_lt (runMeasure_mono_gas p _ _ hg) (psi_host_measure hs)

/-- A host call exits at an index inside $\mathbf{c}$: the `ecalli` decoded there. -/
theorem psi_host_pc_lt {p : ByteArray} {P : Program} (hp : Blob.parse? p = some P) :
    ∀ (n i : Nat) (gas : UInt64) (ch : Bool) (ω : Regs) (μ : Memory) (h : UInt64),
      runMeasure p i gas ch < n → (psi p i gas ch ω μ).status = .host h →
      (psi p i gas ch ω μ).pc < P.code.size := by
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro i gas ch ω μ h hm hs
    rw [Spec.Pvm.psi_eq] at hs ⊢
    cases hd : deblob p i with
    | none => rw [hd] at hs; simp at hs
    | some Q =>
      have hQ : Q = P := by
        have := (PVM.deblob_some hd).1; rw [hp] at this; exact (Option.some.inj this).symm
      subst hQ
      rw [hd] at hs
      dsimp only at hs ⊢
      cases hst : (Q.step i gas ch ω μ).status with
      | cont =>
        rw [hst] at hs
        dsimp only at hs ⊢
        exact ih _ _ _ _ _ h (by have := Spec.Pvm.step_measure_lt (hP := hd) (hs := hst); omega) hs
      | halt => rw [hst] at hs; simp at hs
      | panic => rw [hst] at hs; simp at hs
      | _ => exact Spec.Pvm.deblob_lt (h := hd)

/-- With the blob's program `P`, the index after a host call is `P.next` (the blob is constant). -/
theorem blobNext_of_parse {p : ByteArray} {P : Program} (hp : Blob.parse? p = some P) (i : Nat) :
    blobNext p i = P.next i := by
  rw [blobNext_eq, hp]

/-- A host call happens only for a blob that parses and passes $\mathfrak{v}_{\text{blob}}$. -/
theorem psi_host_parse {p : ByteArray} :
    ∀ (n i : Nat) (gas : UInt64) (ch : Bool) (ω : Regs) (μ : Memory) (h : UInt64),
      runMeasure p i gas ch < n → (psi p i gas ch ω μ).status = .host h →
      ∃ P, Blob.parse? p = some P ∧ P.vBlob = true := by
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro i gas ch ω μ h hm hs
    rw [Spec.Pvm.psi_eq] at hs
    cases hd : deblob p i with
    | none => rw [hd] at hs; simp at hs
    | some Q =>
      refine ⟨Q, (PVM.deblob_some hd).1, ?_⟩
      have hd' := hd
      unfold deblob at hd'
      rw [(PVM.deblob_some hd).1] at hd'
      simp only [Option.bind_eq_bind, Option.bind_some] at hd'
      split at hd'
      · rename_i hv; simp only [Bool.and_eq_true] at hv; exact hv.1
      · cases hd'

/-- Every blob that parses has at most $\mathsf{Z}_C = 2^{25}$ octets of code (jam-lean's `Blob.parse?_limits`). -/
theorem parse_code_le {p : ByteArray} {P : Program} (h : Blob.parse? p = some P) :
    P.code.size ≤ 2 ^ 25 := (Blob.parse?_limits h).1

/-- Every blob that parses has at most $\mathsf{Z}_J = 2^{24}$ jump-table entries (jam-lean's `Blob.parse?_limits`). -/
theorem parse_jump_le {p : ByteArray} {P : Program} (h : Blob.parse? p = some P) :
    P.jumpTable.size ≤ 2 ^ 24 := (Blob.parse?_limits h).2

/-- **Ψ never adds gas** (jam-lean's `PVM.psi_gas_le`, restated). -/
theorem psi_gas_le (p : ByteArray) (i : Nat) (gas : UInt64) (ch : Bool) (ω : Regs) (μ : Memory) :
    (psi p i gas ch ω μ).gas.toNat ≤ gas.toNat :=
  PVM.psi_gas_le p i gas ch ω μ

end Spec.Pvm.PsiH
