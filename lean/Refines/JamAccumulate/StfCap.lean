import Refines.JamAccumulate.Stf
import Refines.JamAccumulate.SeqCap

/-! # `AccSeqOK` and `AccRunCap` from block limits

At the accumulation STF's arguments, `seqOK_of` reduces `AccSeqOK` to `AllRes` (the conditions that
block limits do not bound) under the block's bounds: `AccGasBound` ($g < 2^{32}$), ω's and the reports'
bounds (`ReadyBound`, `ReportsBound`), the parameters' $I \cdot C \cdot (E+1) < 2^{32}$ and
$C \cdot (E+1) < 2^{32}$, every digest's gas limit a `u64`, and fewer than $2^{32}$ free-gas services.
`AccRunCap` follows from the same bounds with nothing left over. -/

open Aeneas.Std

namespace Refines.JamAccumulate.StfCap

open JAM Spec.Acc Spec.AccGas Spec.AccCap Spec.AccTop Refines.JamAccumulate.SeqCap
open Refines.JamAccumulate.Stf (AccSeqOK AccRunCap AccGasBound)

section
variable (P : JAM.Params) (A : JAM.AccState) (slot : Nat) (R : List JAM.WorkReport)

/-- A report the setup chooses comes from the block's reports or from ω. -/
theorem mem_rStar {w : WorkReport} (hw : w ∈ (accPrep P A slot R).1) :
    w ∈ R ∨ w ∈ A.ready.flatten.map (·.1) := by
  have h := accPrep_wsum_le (fun x => if x = w then 1 else 0) P A slot R
  have hpos : ∀ {l : List WorkReport}, w ∈ l → 1 ≤ wsum (fun x => if x = w then 1 else 0) l := by
    intro l hl
    induction l with
    | nil => cases hl
    | cons a l ih =>
      simp only [wsum, List.map_cons, List.sum_cons] at ih ⊢
      rcases List.mem_cons.mp hl with h1 | h1
      · subst h1; simp
      · have := ih h1; omega
  have hzero : ∀ {l : List WorkReport}, w ∉ l → wsum (fun x => if x = w then 1 else 0) l = 0 := by
    intro l hl
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [wsum, List.map_cons, List.sum_cons] at ih ⊢
      have ha : a ≠ w := fun e => hl (e ▸ List.mem_cons_self)
      rw [ih (fun h => hl (List.mem_cons_of_mem _ h))]
      simp [ha]
  have h1 := hpos hw
  by_contra hn
  rw [not_or] at hn
  rw [hzero hn.1, hzero hn.2] at h
  omega

/-- The setup's reports number at most $C \cdot (E+1)$. -/
theorem rStar_length_le (hA : ReadyBound P A) (hR : ReportsBound P R) :
    (accPrep P A slot R).1.length ≤ P.coreCount * (P.epochLen + 1) := by
  have h := accPrep_wsum_le (fun _ => 1) P A slot R
  have hw : ∀ l : List WorkReport, wsum (fun _ => 1) l = l.length := by
    intro l; simp [wsum]
  rw [hw, hw, hw, List.length_map] at h
  obtain ⟨hlen, hq⟩ := hA
  have h2 := flatten_length_le A.ready P.coreCount fun q hq' => (hq q hq').1
  rw [hlen] at h2
  have h3 := hR.1
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm]
  omega

/-- The setup's reports carry fewer digests than the reports and ω together. -/
theorem rStar_digcount_le : digcount (accPrep P A slot R).1 ≤
    wsum (·.digests.length) R + wsum (·.digests.length) (A.ready.flatten.map (·.1)) := by
  have h := accPrep_wsum_le (·.digests.length) P A slot R
  rw [digcount_eq_sum]
  exact h

/-- $\Delta_+$'s budget covers the free gas: $\sum \chi_Z \le g$. -/
theorem alwaysAcc_le_g : A.pstate.alwaysAcc.values.sum ≤ (accPrep P A slot R).2.1 := by
  simp only [accPrep]
  omega

/-- The block-limit hypotheses shared by `accSeqOK_of` and `accRunCap_of`. -/
structure Limits : Prop where
  gas : AccGasBound P A slot R
  ready : ReadyBound P A
  reports : ReportsBound P R
  params : P.maxPackageItems * P.coreCount * (P.epochLen + 1) < 2 ^ 32 ∧ P.coreCount * (P.epochLen + 1) < 2 ^ 32
  digestGas : ∀ w, (w ∈ R ∨ w ∈ A.ready.flatten.map (·.1)) → ∀ d ∈ w.digests, d.gasLimit < 2 ^ 64
  free : A.pstate.alwaysAcc.size < 2 ^ 32

theorem limits_digcount (hL : Limits P A slot R) : digcount (accPrep P A slot R).1 < 2 ^ 32 :=
  Nat.lt_of_le_of_lt (rStar_digcount_le P A slot R)
    (Nat.lt_of_le_of_lt (digests_le_of_bounds P A R hL.ready hL.reports) hL.params.1)

/-- **`AccSeqOK` from block limits**, leaving only `AllRes` (the per-round conditions block limits do
    not bound). -/
theorem accSeqOK_of (h64 : 2 ^ 32 < Usize.max) (hP : PsiAGasOK P A.entropy slot) (hL : Limits P A slot R)
    (hres : AllRes P A.entropy slot (accPrep P A slot R).2.2 (accPrep P A slot R).2.1 []
      (accPrep P A slot R).1 A.pstate A.pstate.alwaysAcc) :
    AccSeqOK P A slot R := by
  have hg := hL.gas
  simp only [AccGasBound] at hg
  have hf := alwaysAcc_le_g P A slot R
  refine seqOK_of P A.entropy slot h64 hP ((accPrep P A slot R).2.1 / 575) (by omega) _ _ _ _ _ _
    (by exact_mod_cast hg) ?_ ?_ ?_ (limits_digcount P A slot R hL) ?_ hL.free hres
  · simp only [tgas, List.map_nil, List.sum_nil, Nat.zero_add]; exact_mod_cast hf
  · simp
  · have := rStar_length_le P A slot R hL.ready hL.reports
    have := hL.params.2
    omega
  · intro w hw; exact hL.digestGas w (mem_rStar P A slot R hw)

/-- **`AccRunCap` from block limits.** -/
theorem accRunCap_of (h64 : 2 ^ 32 < Usize.max) (hP : PsiAGasOK P A.entropy slot) (hL : Limits P A slot R) :
    AccRunCap P A slot R := by
  have hU := usize_max_eq h64
  have hg := hL.gas
  simp only [AccGasBound] at hg
  have hf := alwaysAcc_le_g P A slot R
  have hdc := limits_digcount P A slot R hL
  intro res hres
  obtain ⟨h1, h2⟩ := accSeq_out_len P A.entropy slot _ _ _ _ _ _ res hres
  obtain ⟨c, hc1, hc2, -⟩ := accSeq_gas P A.entropy slot (roundGasOK_of P A.entropy slot hP) _ _ _ _ _ _ res
    hres (by simp only [tgas, List.map_nil, List.sum_nil, Nat.zero_add]; exact_mod_cast hf)
  have htake : (((accPrep P A slot R).1.take res.1).map (·.digests.length)).sum ≤ digcount (accPrep P A slot R).1 := by
    rw [← digcount_eq_sum]
    have := digcount_take_drop (accPrep P A slot R).1 res.1
    omega
  have hfree := hL.free
  simp only [List.length_nil] at hc2 h1 h2
  rw [hU]
  constructor <;> omega

end

end Refines.JamAccumulate.StfCap

/-! ## The Rust accumulation STF under block limits -/

namespace Refines.JamAccumulate.StfCap

open Aeneas Result
open jam_accumulate Refines.JamAccumulate.Stf Bridge

/-- Every digest gas limit of a bridged report is a `u64`. -/
theorem workReport_gas_lt (r : jam_codec.WorkReport) : ∀ d ∈ (workReport r).digests, d.gasLimit < 2 ^ 64 := by
  intro d hd
  simp only [workReport, List.mem_map] at hd
  obtain ⟨x, -, rfl⟩ := hd
  simp only [workDigest]
  exact x.gas_limit.hBounds

/-- The reports and ω of a bridged accumulation state carry only `u64` gas limits. -/
theorem digestGas_bridged (pre : accumulation.AccState) (reports : Slice jam_codec.WorkReport) :
    ∀ w, (w ∈ reports.val.map workReport ∨ w ∈ (Acc.accStateOf pre).ready.flatten.map (·.1)) →
      ∀ d ∈ w.digests, d.gasLimit < 2 ^ 64 := by
  intro w hw
  rcases hw with hw | hw
  · obtain ⟨r, -, rfl⟩ := List.mem_map.mp hw
    exact workReport_gas_lt r
  · simp only [Acc.accStateOf, List.mem_map, List.mem_flatten] at hw
    obtain ⟨e, ⟨q, ⟨q', -, rfl⟩, he⟩, rfl⟩ := hw
    obtain ⟨e', -, rfl⟩ := List.mem_map.mp he
    exact workReport_gas_lt e'.report

/-- **`accumulate_spec` under block limits.** `accumulate_spec_gas` with `hseq`, the `AccRunCap` half
    of `hcap` and `hN` discharged: the Rust `accumulate` returns jam-lean's `accumulate` when, besides
    `accumulate_spec`'s state hypotheses (`hpre`, `hrep`, `hfit`, `PrepCap`) and the handler facts
    (`hP`), the block's gas is below $2^{32}$ (`hg`), ω and the reports meet their slot and core
    bounds (`hA`, `hR`), $I \cdot C \cdot (E+1) < 2^{32}$ with $I > 0$ (`hpar`), χ_Z has
    fewer than $2^{32}$ entries (`hfree`), and every round meets `RoundRes` (`hres`: the conditions
    block limits do not bound). -/
theorem accumulate_spec_cap {I M T : Type} (invI : invoke.Invoke I M) (memI : jam_pvm.mem.Mem M)
    (inst : jam_shuffle.Hasher T) (Rm : M → PVM.Memory → Prop)
    (hinv : Refines.JamAccumulate.InvokeRefinesInv invI Rm) (hok : Bridge.Pvm.MemOK memI Rm)
    (hH : HashRefines inst.hash256)
    (h64 : 2 ^ 32 < Usize.max) (inv : I) (params : jam_work.Params) (pre : accumulation.AccState)
    (slot : U32) (reports : Slice jam_codec.WorkReport)
    (hpre : Bridge.Acc.AccStateInv pre) (hrep : ∀ r ∈ reports.val, ReportSorted r)
    (hfit : Spec.Acc.AccFits (Bridge.Work.paramsOf params) (Bridge.Acc.accStateOf pre) slot.val
      (reports.val.map workReport))
    (hprep : PrepCap pre reports)
    (hP : Spec.AccGas.PsiAGasOK (Bridge.Work.paramsOf params) (Bridge.Acc.accStateOf pre).entropy slot.val)
    (hg : AccGasBound (Bridge.Work.paramsOf params) (Bridge.Acc.accStateOf pre) slot.val
      (reports.val.map workReport))
    (hA : Spec.AccTop.ReadyBound (Bridge.Work.paramsOf params) (Bridge.Acc.accStateOf pre))
    (hR : Spec.AccTop.ReportsBound (Bridge.Work.paramsOf params) (reports.val.map workReport))
    (hpar : (Bridge.Work.paramsOf params).maxPackageItems * (Bridge.Work.paramsOf params).coreCount *
        ((Bridge.Work.paramsOf params).epochLen + 1) < 2 ^ 32 ∧
      0 < (Bridge.Work.paramsOf params).maxPackageItems)
    (hfree : (Bridge.Acc.accStateOf pre).pstate.alwaysAcc.size < 2 ^ 32)
    (hres : SeqCap.AllRes (Bridge.Work.paramsOf params) (Bridge.Acc.accStateOf pre).entropy slot.val
      (Spec.Acc.accPrep (Bridge.Work.paramsOf params) (Bridge.Acc.accStateOf pre) slot.val
        (reports.val.map workReport)).2.2
      (Spec.Acc.accPrep (Bridge.Work.paramsOf params) (Bridge.Acc.accStateOf pre) slot.val
        (reports.val.map workReport)).2.1 []
      (Spec.Acc.accPrep (Bridge.Work.paramsOf params) (Bridge.Acc.accStateOf pre) slot.val
        (reports.val.map workReport)).1
      (Bridge.Acc.accStateOf pre).pstate (Bridge.Acc.accStateOf pre).pstate.alwaysAcc) :
    stf.accumulate invI memI inst inv params pre slot reports ⦃ x =>
      match x.1 with
      | .Ok res => JAM.accumulate (Bridge.Work.paramsOf params) (Bridge.Acc.accStateOf pre) slot.val
            (reports.val.map workReport) = .ok (Bridge.Acc.accResultOf res) ∧
          Bridge.Acc.AccStateInv res.state ∧ AscO res.outputs.val
      | .Err err => JAM.accumulate (Bridge.Work.paramsOf params) (Bridge.Acc.accStateOf pre) slot.val
            (reports.val.map workReport) = .error (Bridge.Acc.accErrorOf err) ⦄ :=
  have hL : Limits _ _ _ _ := ⟨hg, hA, hR, ⟨hpar.1, Nat.lt_of_le_of_lt
    (by rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ hpar.2) hpar.1⟩, digestGas_bridged pre reports, hfree⟩
  accumulate_spec_gas invI memI inst Rm hinv hok hH h64 inv params pre slot reports hpre hrep hfit
    (accSeqOK_of _ _ _ _ h64 hP hL hres) ⟨hprep, accRunCap_of _ _ _ _ h64 hP hL⟩
    (accDigestsFit_of _ _ _ hA hR hpar.1) hP hg

end Refines.JamAccumulate.StfCap
