import Refines.JamAccumulate.Stf
import Refines.JamAccumulate.Models
import Refines.JamHash.Blake2b

/-! # The accumulation STF: the result bridge and the parameter witness

`outcomeOf` maps the Rust result to jam-lean's, constructor by constructor (`outcomeOf_injective` on
results whose state carries `AccStateInv`). `accumulate_spec'` states `accumulate_spec` through it, and
`accumulate_model` applies it at the interpreter, the page memory and the model hasher, so the parameter
hypotheses (`InvokeRefinesInv`, `MemOK`, `HashRefines`) are visibly satisfiable. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamAccumulate.Stf

open jam_accumulate Bridge Bridge.Acc Bridge.Work Bridge.Pvm Refines.JamPvm Refines.JamAccumulate
  Refines.JamAccumulate.Models

/-- The Rust STF's result as jam-lean's. -/
def outcomeOf : core.result.Result accumulation.AccResult accumulation.AccumulationError →
    Except JAM.AccumulationError JAM.AccResult
  | .Ok r => .ok (accResultOf r)
  | .Err e => .error (accErrorOf e)

/-- `outcomeOf` is injective on results whose state satisfies `AccStateInv`. -/
theorem outcomeOf_injective (x y : core.result.Result accumulation.AccResult accumulation.AccumulationError)
    (hx : ∀ r, x = .Ok r → AccStateInv r.state) (hy : ∀ r, y = .Ok r → AccStateInv r.state)
    (h : outcomeOf x = outcomeOf y) : x = y := by
  cases x with
  | Ok r =>
    cases y with
    | Ok s =>
      simp only [outcomeOf, Except.ok.injEq] at h
      rw [accResultOf_injective r s (hx r rfl) (hy s rfl) h]
    | Err e => simp [outcomeOf] at h
  | Err e =>
    cases y with
    | Ok s => simp [outcomeOf] at h
    | Err f =>
      simp only [outcomeOf, Except.error.injEq] at h
      rw [accErrorOf_injective h]

/-- **`accumulate_spec` through the result bridge.** -/
theorem accumulate_spec' {I M T : Type} (invI : invoke.Invoke I M) (memI : jam_pvm.mem.Mem M)
    (inst : jam_hash.Blake2b256 T) (Rm : M → PVM.Memory → Prop)
    (hinv : InvokeRefinesInv invI Rm) (hok : MemOK memI Rm) (hH : HashRefines inst.hash256)
    (h64 : 2 ^ 32 < Usize.max) (inv : I) (params : jam_work.Params) (pre : accumulation.AccState)
    (slot : U32) (reports : Slice jam_codec.WorkReport)
    (hpre : AccStateInv pre) (hrep : ∀ r ∈ reports.val, ReportSorted r)
    (hfit : Spec.Acc.AccFits (paramsOf params) (accStateOf pre) slot.val (reports.val.map workReport))
    (hseq : AccSeqOK (paramsOf params) (accStateOf pre) slot.val (reports.val.map workReport))
    (hcap : PrepCap pre reports ∧ AccRunCap (paramsOf params) (accStateOf pre) slot.val (reports.val.map workReport))
    (hst : AccStatsFit (paramsOf params) (accStateOf pre) slot.val (reports.val.map workReport)) :
    stf.accumulate invI memI inst inv params pre slot reports ⦃ x =>
      outcomeOf x.1 = JAM.accumulate (paramsOf params) (accStateOf pre) slot.val (reports.val.map workReport) ∧
      ∀ res, x.1 = .Ok res → AccStateInv res.state ∧ AscO res.outputs.val ⦄ := by
  apply WP.spec_mono (accumulate_spec invI memI inst Rm hinv hok hH h64 inv params pre slot reports
    hpre hrep hfit hseq hcap hst)
  rintro ⟨r, inv'⟩ h
  cases r with
  | Ok res =>
    obtain ⟨h1, h2, h3⟩ := h
    exact ⟨h1.symm, fun r' hr' => by cases hr'; exact ⟨h2, h3⟩⟩
  | Err e => exact ⟨h.symm, fun r' hr' => by cases hr'⟩

/-- **Witness**: `accumulate_spec'` at the interpreter, the page memory and the model hasher. -/
theorem accumulate_model (h64 : 2 ^ 32 < Usize.max) (inv : _) (params : jam_work.Params)
    (pre : accumulation.AccState) (slot : U32) (reports : Slice jam_codec.WorkReport)
    (hpre : AccStateInv pre) (hrep : ∀ r ∈ reports.val, ReportSorted r)
    (hfit : Spec.Acc.AccFits (paramsOf params) (accStateOf pre) slot.val (reports.val.map workReport))
    (hseq : AccSeqOK (paramsOf params) (accStateOf pre) slot.val (reports.val.map workReport))
    (hcap : PrepCap pre reports ∧ AccRunCap (paramsOf params) (accStateOf pre) slot.val (reports.val.map workReport))
    (hst : AccStatsFit (paramsOf params) (accStateOf pre) slot.val (reports.val.map workReport)) :
    stf.accumulate invoke.Interp.Insts.Jam_accumulateInvokeInvokeMemory jam_pvm.memory.Memory.Insts.Jam_pvmMemMem
        Refines.JamAccount.modelHasher inv params pre slot reports ⦃ x =>
      outcomeOf x.1 = JAM.accumulate (paramsOf params) (accStateOf pre) slot.val (reports.val.map workReport) ∧
      ∀ res, x.1 = .Ok res → AccStateInv res.state ∧ AscO res.outputs.val ⦄ :=
  accumulate_spec' _ _ _ memRel (invokeRefinesInv_interp h64) memory_memOK hashRefines_model h64 inv params pre
    slot reports hpre hrep hfit hseq hcap hst


/-- `accumulate_model` with the proved `jam_hash::Blake2b` in place of jam-lean's Blake2b: the
    Blake2b-256 hypothesis is discharged by `Refines.JamHash.Blake2b.blake2b_hashRefines`. -/
theorem accumulate_blake2b (h64 : 2 ^ 32 < Usize.max) (inv : _) (params : jam_work.Params)
    (pre : accumulation.AccState) (slot : U32) (reports : Slice jam_codec.WorkReport)
    (hpre : AccStateInv pre) (hrep : ∀ r ∈ reports.val, ReportSorted r)
    (hfit : Spec.Acc.AccFits (paramsOf params) (accStateOf pre) slot.val (reports.val.map workReport))
    (hseq : AccSeqOK (paramsOf params) (accStateOf pre) slot.val (reports.val.map workReport))
    (hcap : PrepCap pre reports ∧ AccRunCap (paramsOf params) (accStateOf pre) slot.val (reports.val.map workReport))
    (hst : AccStatsFit (paramsOf params) (accStateOf pre) slot.val (reports.val.map workReport)) :
    stf.accumulate invoke.Interp.Insts.Jam_accumulateInvokeInvokeMemory jam_pvm.memory.Memory.Insts.Jam_pvmMemMem
        jam_hash.blake2b.Blake2b.Insts.Jam_hashBlake2b256 inv params pre slot reports ⦃ x =>
      outcomeOf x.1 = JAM.accumulate (paramsOf params) (accStateOf pre) slot.val (reports.val.map workReport) ∧
      ∀ res, x.1 = .Ok res → AccStateInv res.state ∧ AscO res.outputs.val ⦄ :=
  accumulate_spec' _ _ _ memRel (invokeRefinesInv_interp h64) memory_memOK Refines.JamHash.Blake2b.blake2b_hashRefines h64 inv params pre
    slot reports hpre hrep hfit hseq hcap hst
end Refines.JamAccumulate.Stf
