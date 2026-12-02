import Refines.JamAccumulate.SeqOK
import Spec.AccCap
import Spec.AccCap.RunOut

/-! # `SeqOK` from block limits

`acc_seq_spec`'s hypothesis `SeqOK` collects, round by round, the conditions under which the Rust run's
arithmetic and vectors fit. Most are bounded by the block: the gas $g < 2^{63}$ (`AccGasBound`), the
reports and their digests (fewer than $2^{32}$), every digest's gas limit a `u64`, and the transfers,
which each cost at least 575 of the gas (`Spec.AccCap.ss_xfers_le`), and the provisions, each charged
gas (`Spec.AccCap.ss_prov_le`). `seqOK_of` proves those parts
on a 64-bit target, leaving only `RoundRes`: the conditions that block limits do not bound. -/

open Aeneas.Std

namespace Refines.JamAccumulate.SeqCap

open JAM Spec.Acc Spec.AccGas Spec.AccCap Refines.JamAccumulate.Seq

/-- On a 64-bit target (`h64`, as in the README's preconditions table) `usize::MAX` is $2^{64} - 1$. -/
theorem usize_max_eq (h64 : 2 ^ 32 < Usize.max) : Usize.max = 2 ^ 64 - 1 := by
  have hb : Usize.numBits = 32 ∨ Usize.numBits = 64 := by
    rw [Usize.numBits_eq]; exact System.Platform.numBits_eq
  simp only [Usize.max] at *
  generalize Usize.numBits = k at *
  rcases hb with h1 | h1 <;> subst h1 <;> simp at *

section
variable (params : Params) (entropy : List UInt8) (slot : Nat)

/-- **`RoundRes`**: the parts of `RoundOK` on a round $\Delta_*(E, \mathbf{t}, \mathbf{r}, \mathbf{f})$ that
    block limits do not bound: (2) each needed service's inputs encoding fits (`OneOKJ`); (3)
    `EntriesFit E` (the `AcctCap` row); (6) the merged accounts' dictionaries have room for the
    provisions (the preimage count, option B). `RoundOK`'s (5), the provisions number, is bounded by the
    round's gas (`Spec.AccCap.ss_prov_le`) and proved in `seqOK_of`. -/
def RoundRes (E : PartialState) (T : List DeferredTransfer) (Rr : List WorkReport) (F : Std.ExtTreeMap Nat Nat) :
    Prop :=
  (∀ s ∈ neededOf E (ssOf T Rr F), OneOKJ T Rr s) ∧
  EntriesFit E ∧
  ∀ n, collectNew E.accounts ((ssOf T Rr F).map fun s => (accOf params entropy slot E T Rr F s).state.accounts) = .ok n →
    ∀ k a, (mergedOf params entropy slot E T Rr F n).get? k = some a →
      a.entries.size < Usize.max ∧ a.preimages.size + (provsOf params entropy slot E T Rr F).size < Usize.max

/-- **`AllRes`**: `RoundRes` at every round of jam-lean's `accSeq` run from these arguments. -/
def AllRes : Nat → Int → List DeferredTransfer → List WorkReport → PartialState → Std.ExtTreeMap Nat Nat → Prop
  | 0, _, _, _, _, _ => True
  | fuel + 1, g, t, r, e, f =>
    match roundSplit g t r e f with
    | (i, tBang, tQ, n) =>
      n = 0 ∨
        (RoundRes params entropy slot e tBang (r.take i) f ∧
          match accPar params entropy slot e tBang (r.take i) f with
          | .ok (eStar, tStar, _, uStar) =>
            AllRes fuel (g + ((tStar.map (·.gas)).sum : Nat) - ((uStar.map (·.2)).sum : Nat))
              (tQ ++ tStar) (r.drop i) eStar ∅
          | .error _ => True)

theorem sum_le_length_mul {α : Type} (l : List α) (w : α → Nat) (k : Nat) (h : ∀ x ∈ l, w x ≤ k) :
    (l.map w).sum ≤ l.length * k := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := h a List.mem_cons_self
    have h2 := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    rw [Nat.succ_mul]; omega

theorem dgas_le (r : List WorkReport) (h : ∀ w ∈ r, ∀ d ∈ w.digests, d.gasLimit < 2 ^ 64) :
    dgas r ≤ digcount r * 2 ^ 64 := by
  rw [dgas_eq, digcount]
  refine sum_le_length_mul _ _ _ fun d hd => ?_
  obtain ⟨w, hw, hd⟩ := List.mem_flatMap.mp hd
  exact Nat.le_of_lt (h w hw d hd)

/-- **`SeqOK` from block limits and `AllRes`.** Along jam-lean's run from a budget $0 \le g < 2^{63}$
    that covers the pending transfers and the free gas, with $|\mathbf{t}| + \lfloor g/575 \rfloor \le K
    < 2^{62}$, fewer than $2^{32}$ reports and digests, every digest's gas limit a `u64` and fewer than
    $2^{32}$ free-gas services: every `SeqOK` conjunct except `RoundRes` holds. -/
theorem seqOK_of (h64 : 2 ^ 32 < Usize.max) (K : Nat) (hK : K < 2 ^ 62) :
    ∀ (fuel : Nat) (g : Int) (t : List DeferredTransfer) (r : List WorkReport) (e : PartialState)
      (f : Std.ExtTreeMap Nat Nat),
      g < 2 ^ 63 → ((tgas t + f.values.sum : Nat) : Int) ≤ g → t.length + g.toNat / 575 ≤ K →
      r.length < 2 ^ 32 → digcount r < 2 ^ 32 → (∀ w ∈ r, ∀ d ∈ w.digests, d.gasLimit < 2 ^ 64) →
      f.size < 2 ^ 32 →
      AllRes params entropy slot fuel g t r e f →
      SeqOK params entropy slot fuel g t r e f := by
  have hU := usize_max_eq h64
  have hP := Spec.AccGas.psiAGasOK_holds params entropy slot
  have hR := roundGasOK_of params entropy slot hP
  intro fuel
  induction fuel with
  | zero => intro g t r e f _ _ _ _ _ _ _ _; simp [SeqOK]
  | succ fuel ih =>
    intro g t r e f hg hinv hK' hrl hdc hdg hfs hres
    have hg0 : (0 : Int) ≤ g := Int.le_trans (Int.natCast_nonneg _) hinv
    have hdg' := dgas_le r hdg
    simp only [SeqOK]
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- GasFit
      show g.natAbs + (t.map (·.gas)).sum + f.values.sum + (r.flatMap fun w => w.digests.map (·.gasLimit)).sum < 2 ^ 126
      have : (r.flatMap fun w => w.digests.map (·.gasLimit)).sum = dgas r := rfl
      rw [this]
      simp only [tgas] at hinv
      omega
    · -- the round's counts
      rw [← digcount_eq]
      rw [hU]; omega
    · -- the outputs of the run's completed rounds, including those before a failing round
      have hx := runOut_xfers_le params entropy slot (fuel + 1) g t r e f K hinv hK'
      obtain ⟨h1, h2⟩ := runOut_le params entropy slot (fuel + 1) g t r e f K hinv hK'
      rw [hU]
      refine ⟨by omega, by omega, by omega⟩
    · -- the round
      simp only [AllRes] at hres
      generalize hrs : roundSplit g t r e f = q at hres ⊢
      obtain ⟨i, tB, tQ, n⟩ := q
      obtain ⟨hfit, hpg, hpl⟩ := roundSplit_gas g t r e f i tB tQ n hrs hinv
      simp only [] at hres ⊢
      rcases hres with hn | ⟨⟨h2, h3, h6⟩, hrest⟩
      · exact Or.inl hn
      right
      have hdci := digcount_take_drop r i
      have hX := ss_xfers_le params entropy slot hP e tB (r.take i) f
      have hPv := ss_prov_le params entropy slot e tB (r.take i) f
      refine ⟨⟨?_, h2, h3, ?_, ?_, h6⟩, ?_⟩
      · rw [← digcount_eq_sum, hU]; omega
      · rw [hU]; omega
      · rw [hU]; omega
      · cases hpar : accPar params entropy slot e tB (r.take i) f with
        | error err => trivial
        | ok x =>
          rw [hpar] at hrest
          obtain ⟨eS, tS, bS, uS⟩ := x
          obtain ⟨hXS, hUS⟩ := accPar_xfers_le params entropy slot hR e tB (r.take i) f hpar
          simp only [] at hrest hXS hUS ⊢
          have eS : (tS.map (·.gas)).sum = tgas tS := rfl
          rw [eS] at hrest ⊢
          refine ⟨by omega, by rw [hU]; simp only [List.length_append]; omega, ?_⟩
          refine ih _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hrest
          · omega
          · have ht : tgas (tQ ++ tS) = tgas tQ + tgas tS := by simp [tgas]
            rw [ht, values_sum_empty]
            omega
          · simp only [List.length_append]; omega
          · simp only [List.length_drop]; omega
          · have := digcount_drop_le r i; omega
          · intro w hw d hd; exact hdg w (List.mem_of_mem_drop hw) d hd
          · simp
end

end Refines.JamAccumulate.SeqCap
