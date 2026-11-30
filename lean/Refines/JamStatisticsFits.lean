import Spec.JamStatistics
import Spec.Reports
import Bridge.JamStatistics

/-! # The core statistics of an accepted block fit in `u64` (STF audit M2)

`coreStats_fits`: every record of jam-lean's $\pi'_C$ satisfies `CFits`, so `core_stats_spec`
returns `some` on an accepted block. The incoming reports' fields are bounded by the work-package
limits (`Spec.Reports.guarantees_ok_load`, one report per core); the availability load by
$|\mathbf{R}| \leq \mathsf{C} < 2^{16}$ and the Rust field widths; the popularity by the number of
bitfields. -/

namespace Refines.JamStatistics

open JAM Spec.Statistics

/-- In a list strictly ascending by key, at most one element has a given key. -/
theorem filter_key_length_le_one {α : Type} (key : α → Nat) (l : List α) (c : Nat)
    (h : (l.map key).Pairwise (· < ·)) : (l.filter (fun x => key x == c)).length ≤ 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.pairwise_cons, List.mem_map] at h
    obtain ⟨h1, h2⟩ := h
    by_cases hc : key a = c
    · have hnone : l.filter (fun x => key x == c) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        have := h1 _ ⟨x, hx, rfl⟩
        simp; omega
      simp [List.filter_cons, hc, hnone]
    · simp only [List.filter_cons, beq_iff_eq, hc, ↓reduceIte]
      exact ih h2

/-- A sum over at most one report is bounded by that report's bound. -/
theorem sum_le_of_length_le_one {β : Type} (l : List WorkReport) (f : WorkReport → List β) (g : β → Nat)
    (B : Nat) (hl : l.length ≤ 1) (hb : ∀ r ∈ l, ((f r).map g).sum ≤ B) :
    ((l.flatMap f).map g).sum ≤ B := by
  match l, hl with
  | [], _ => simp
  | [r], _ => simpa using hb r (by simp)

theorem sum_map_le_of_length_le_one (l : List WorkReport) (g : WorkReport → Nat) (B : Nat)
    (hl : l.length ≤ 1) (hb : ∀ r ∈ l, g r ≤ B) : (l.map g).sum ≤ B := by
  match l, hl with
  | [], _ => simp
  | [r], _ => simpa using hb r (by simp)

theorem sum_map_mono {α : Type} (l : List α) (f g : α → Nat) (h : ∀ x, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons]; have := h a; omega

theorem sum_map_le_length_mul {α : Type} (l : List α) (g : α → Nat) (B : Nat) (hb : ∀ x ∈ l, g x ≤ B) :
    (l.map g).sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := hb a (by simp)
    have h2 := ih (fun x hx => hb x (by simp [hx]))
    rw [Nat.succ_mul]; omega

/-- **The core statistics of an accepted block fit in `u64`.** Hypotheses:
    * the incoming reports $\mathbf{I}$ are strictly ascending by core and each meets `LoadOK`
      (both from `Spec.Reports.guarantees_ok_load` on the accepted guarantees extrinsic);
    * the work-package limits are below $2^{64}$ (they are `u64`/`u32` fields of the Rust `Params`);
    * the available reports number at most $\mathsf{C} < 2^{16}$, with `u32` bundle lengths and `u16`
      segment counts (the Rust field widths);
    * fewer than $2^{64}$ bitfields. -/
theorem coreStats_fits (params : Params) (I R : List WorkReport) (bits : List (List Bool))
    (hI : orderedUniqByNat (·.core) I = true) (hL : ∀ r ∈ I, Spec.Reports.LoadOK params r)
    (hgas : params.packageRefGas < 2 ^ 64) (himp : params.maxPackageImports < 2 ^ 64)
    (hexp : params.maxPackageExports < 2 ^ 64) (hxts : params.maxPackageXts < 2 ^ 64)
    (hin : params.maxInputSize < 2 ^ 64)
    (hR : R.length ≤ params.coreCount) (hC : params.coreCount < 2 ^ 16)
    (hRf : ∀ r ∈ R, r.spec.bundleLength < 2 ^ 32 ∧ r.spec.segmentCount < 2 ^ 16)
    (hB : bits.length < 2 ^ 64) :
    ∀ x ∈ coreStats params I R bits, Bridge.CFits x := by
  rw [coreStats_eq]
  intro x hx
  simp only [List.mem_map, List.mem_range] at hx
  obtain ⟨c, _, rfl⟩ := hx
  have h1 := filter_key_length_le_one (·.core) I c (Spec.Reports.orderedUniqByNat_pairwise _ _ hI)
  have hLf : ∀ r ∈ I.filter (·.core == c), Spec.Reports.LoadOK params r :=
    fun r hr => hL r (List.mem_of_mem_filter hr)
  -- the per-report bounds
  have bgas := sum_le_of_length_le_one _ (·.digests) (·.gasUsed) _ h1 (fun r hr => (hLf r hr).1)
  have bimp := sum_le_of_length_le_one _ (·.digests) (·.importCount) _ h1 (fun r hr => (hLf r hr).2.1)
  have bexp := sum_le_of_length_le_one _ (·.digests) (·.exportCount) _ h1 (fun r hr => (hLf r hr).2.2.1)
  have bxts := sum_le_of_length_le_one _ (·.digests) (·.extrinsicCount) _ h1
    (fun r hr => (hLf r hr).2.2.2.1)
  have bsz := sum_le_of_length_le_one _ (·.digests) (·.extrinsicSize) params.maxInputSize h1
    (fun r hr => le_trans (sum_map_mono _ _ _ (fun d => Nat.le_add_right _ _)) (hLf r hr).2.2.2.2.1)
  have bbl := sum_map_le_of_length_le_one _ (·.spec.bundleLength) Constants.Cmaxbundlesize h1
    (fun r hr => (hLf r hr).2.2.2.2.2)
  have hfR : (R.filter (·.core == c)).length ≤ R.length := List.length_filter_le _ _
  have bda := sum_map_le_length_mul (R.filter (·.core == c))
    (fun r => r.spec.bundleLength + Constants.Csegmentsize * ((r.spec.segmentCount * 65 + 63) / 64))
    (2 ^ 32 + 4104 * 66560) (fun r hr => by
      obtain ⟨hb, hs⟩ := hRf r (List.mem_of_mem_filter hr)
      rw [segmentsize_eq]
      have : (r.spec.segmentCount * 65 + 63) / 64 ≤ 66560 := by omega
      have := Nat.mul_le_mul_left 4104 this
      omega)
  have bpop := sum_map_le_length_mul bits (fun f => if f.getD c false then 1 else 0) 1
    (fun f _ => by split <;> omega)
  rw [Spec.Reports.maxbundlesize_eq] at bbl
  have hmul : (R.filter (·.core == c)).length * (2 ^ 32 + 4104 * 66560) < 2 ^ 64 := by
    have : (R.filter (·.core == c)).length < 2 ^ 16 := by omega
    have := Nat.mul_le_mul_right (2 ^ 32 + 4104 * 66560) (Nat.le_of_lt_succ (Nat.lt_succ_of_lt this))
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact lt_of_le_of_lt bda hmul
  · exact lt_of_le_of_lt (by simpa using bpop) hB
  · exact lt_of_le_of_lt bimp himp
  · exact lt_of_le_of_lt bxts hxts
  · exact lt_of_le_of_lt bsz hin
  · exact lt_of_le_of_lt bexp hexp
  · exact lt_of_le_of_lt bbl (by norm_num)
  · exact lt_of_le_of_lt bgas hgas

/-- `coreStats_fits` with the available reports' field-width hypothesis discharged: for Rust reports
    `av` (bundle length `u32`, segment count `u16`), read through `Bridge.workReport`. -/
theorem coreStats_fits_bridged (params : Params) (I : List WorkReport) (av : List jam_codec.WorkReport)
    (bits : List (List Bool))
    (hI : orderedUniqByNat (·.core) I = true) (hL : ∀ r ∈ I, Spec.Reports.LoadOK params r)
    (hgas : params.packageRefGas < 2 ^ 64) (himp : params.maxPackageImports < 2 ^ 64)
    (hexp : params.maxPackageExports < 2 ^ 64) (hxts : params.maxPackageXts < 2 ^ 64)
    (hin : params.maxInputSize < 2 ^ 64)
    (hR : av.length ≤ params.coreCount) (hC : params.coreCount < 2 ^ 16)
    (hB : bits.length < 2 ^ 64) :
    ∀ x ∈ coreStats params I (av.map Bridge.workReport) bits, Bridge.CFits x :=
  coreStats_fits params I (av.map Bridge.workReport) bits hI hL hgas himp hexp hxts hin
    (by simpa using hR) hC
    (by
      intro r hr
      simp only [List.mem_map] at hr
      obtain ⟨r0, _, rfl⟩ := hr
      exact ⟨r0.spec.bundle_length.hBounds, r0.spec.segment_count.hBounds⟩)
    hB

end Refines.JamStatistics
