import Refines.JamPvm.Decode
import Refines.JamPvm.Terminator
import Bridge.JamPvm.Exec
import Spec.JamPvm.Control

/-! # Rust control flow refines jam-lean's (GP v0.8.1 §A.3–A.4)

`P := Bridge.Pvm.programOf prog` throughout. Hypotheses: `hc : prog.code.length + 25 ≤ Usize.max`
(and `hi : i + 25 ≤ Usize.max` for `next`, `branch`), both discharged at Ψ (deblob's
$|\mathbf{c}| \le 2^{25}$, a valid index `i < |c|`). -/

open Aeneas Aeneas.Std Result

namespace Refines.JamPvm

open jam_pvm Bridge.Pvm

theorem code_size (prog : program.Program) : (programOf prog).code.size = prog.code.length := by
  simp

theorem mask_size (prog : program.Program) : (programOf prog).mask.size = prog.mask.length := by
  simp [Slice.length]

/-- $\imath + 1 + \text{skip}(\imath)$. -/
theorem next_spec (prog : program.Program) (i : Usize) (hi : i.val + 25 ≤ Usize.max) :
    control.next prog i ⦃ r => r.val = (programOf prog).next i.val ⦄ := by
  unfold control.next
  rw [Spec.Pvm.next_eq]
  have hs := skip_spec (programOf prog) prog.mask (programOf_mask prog) i
  step as ⟨i1, hi1⟩
  step with hs as ⟨s, hs'⟩
  have : s.val ≤ 24 := by rw [hs']; exact Spec.Pvm.skip_le _ _
  step as ⟨r, hr⟩
  rw [hr, hi1, hs']

theorem mask_at_spec (prog : program.Program) (n : Usize) :
    control.mask_at prog n ⦃ r => r = (programOf prog).maskAt n.val ⦄ := by
  unfold control.mask_at
  rw [Spec.Pvm.maskAt_eq]
  have hs := mask_size prog
  by_cases h : n.val < prog.mask.length
  · have h' : n.val < (programOf prog).mask.size := by rw [hs]; exact h
    have hlt : n < prog.mask.len := by scalar_tac
    simp only [h', ↓reduceDIte, hlt, ite_true]
    step*
    simp [programOf, *]
  · have h' : ¬ n.val < (programOf prog).mask.size := by rw [hs]; exact h
    have hlt : ¬ n < prog.mask.len := by scalar_tac
    simp only [h', ↓reduceDIte, hlt, ite_false, WP.spec_ok]

/-- The octet of $\mathbf{c}$ at an in-range index is $\zeta$ there. -/
theorem code_index_zeta (prog : program.Program) (m : Usize) (hm : m.val < prog.code.length) (b : U8)
    (hb : b = prog.code.val[m.val]) : b.val = (programOf prog).zeta m.val := by
  have h' : m.val < (programOf prog).code.size := by rw [code_size]; exact hm
  rw [Spec.Pvm.zeta_eq]
  simp only [h', ↓reduceDIte]
  simp only [programOf_code] at h' ⊢
  rw [byteArray_getElem_toNat, hb]

/-- `n` starts a valid instruction. -/
theorem is_instr_start_spec (prog : program.Program) (n : Usize) :
    control.is_instr_start prog n ⦃ r => r = (programOf prog).isInstrStart n.val ⦄ := by
  unfold control.is_instr_start
  rw [Spec.Pvm.isInstrStart_eq]
  by_cases h : n.val < prog.code.length
  · have h' : n.val < (programOf prog).code.size := by rw [code_size]; exact h
    have hlt : n < prog.code.len := by scalar_tac
    simp only [h', decide_true, Bool.true_and, hlt, ite_true]
    step with mask_at_spec as ⟨b, hb⟩
    split
    · rename_i hb1
      step as ⟨c, hc⟩
      step with format_of_spec as ⟨f, hf⟩
      have hz := code_index_zeta prog n h c hc
      rw [← hz, ← hf, ← hb, hb1]
      cases f <;> simp
    · rename_i hb1
      simp [← hb, hb1]
  · have h' : ¬ n.val < (programOf prog).code.size := by rw [code_size]; exact h
    have hlt : ¬ n < prog.code.len := by scalar_tac
    simp only [h', decide_false, Bool.false_and, hlt, ite_false, WP.spec_ok]

/-- The window condition of `followsTerminator` at distance `d`. -/
def ftCond (P : PVM.Program) (n d : Nat) : Prop :=
  d + 1 ≤ n ∧ n - 1 - d < P.code.size ∧ P.maskAt (n - 1 - d) = true ∧
    PVM.isTerminator (P.zeta (n - 1 - d)) = true ∧ P.next (n - 1 - d) = n

theorem ft_extend (P : PVM.Program) (n d : Nat) (hbefore : ∀ d' < d, ¬ ftCond P n d')
    (hd : ¬ ftCond P n d) : ∀ d' < d + 1, ¬ ftCond P n d' := by
  intro d' hd'
  rcases Nat.lt_or_ge d' d with h | h
  · exact hbefore d' h
  · have : d' = d := by omega
    subst this; exact hd

theorem follows_terminator_loop_spec (prog : program.Program) (n d : Usize)
    (hc : prog.code.length + 25 ≤ Usize.max) (hd : d.val ≤ 25)
    (hbefore : ∀ d' < d.val, ¬ ftCond (programOf prog) n.val d') :
    control.follows_terminator_loop prog.code prog.mask prog.jump_table n d ⦃ r =>
      r = (programOf prog).followsTerminator n.val ⦄ := by
  have hsize := code_size prog
  unfold control.follows_terminator_loop
  split
  · have hd25 : d.val < 25 := by scalar_tac
    split
    · have hdn : d.val + 1 ≤ n.val := by scalar_tac
      step as ⟨i1, hi1⟩
      step as ⟨m, hm⟩
      have hmv : m.val = n.val - 1 - d.val := by scalar_tac
      split
      · rename_i hlt
        have hml : m.val < prog.code.length := by scalar_tac
        step with mask_at_spec as ⟨b, hb⟩
        split
        · rename_i hb1
          step as ⟨c, hc'⟩
          step with is_terminator_spec as ⟨t, ht⟩
          have hz := code_index_zeta prog m (by scalar_tac) c hc'
          split
          · rename_i ht1
            step with next_spec as ⟨k, hk⟩
            split
            · rename_i hkn
              simp only [WP.spec_ok]
              symm; rw [Spec.Pvm.followsTerminator_iff]
              have hkn' : k.val = n.val := by rw [hkn]
              refine ⟨d.val, hd25, hdn, ?_, ?_, ?_, ?_⟩
              · rw [← hmv, hsize]; exact hml
              · rw [← hmv]; rw [hb1] at hb; exact hb.symm
              · rw [← hmv, ← hz]; rw [ht1] at ht; exact ht.symm
              · rw [← hmv]; rw [← hk, hkn']
            · rename_i hkn
              step as ⟨d1, hd1⟩
              apply follows_terminator_loop_spec prog n d1 hc (by scalar_tac)
              rw [hd1]
              refine ft_extend _ _ _ hbefore ?_
              intro ⟨_, _, _, _, hn⟩
              apply hkn; rw [← hmv] at hn; scalar_tac
          · rename_i ht1
            step as ⟨d1, hd1⟩
            apply follows_terminator_loop_spec prog n d1 hc (by scalar_tac)
            rw [hd1]
            refine ft_extend _ _ _ hbefore ?_
            intro ⟨_, _, _, ht2, _⟩
            apply ht1; rw [← hmv, ← hz] at ht2; rw [ht]; exact ht2
        · rename_i hb1
          step as ⟨d1, hd1⟩
          apply follows_terminator_loop_spec prog n d1 hc (by scalar_tac)
          rw [hd1]
          refine ft_extend _ _ _ hbefore ?_
          intro ⟨_, _, hm2, _, _⟩
          apply hb1; rw [← hmv] at hm2; rw [hb]; exact hm2
      · rename_i hlt
        step as ⟨d1, hd1⟩
        apply follows_terminator_loop_spec prog n d1 hc (by scalar_tac)
        rw [hd1]
        refine ft_extend _ _ _ hbefore ?_
        intro ⟨_, hm2, _, _, _⟩
        apply hlt; rw [hsize, ← hmv] at hm2; scalar_tac
    · rename_i hdn
      step as ⟨d1, hd1⟩
      apply follows_terminator_loop_spec prog n d1 hc (by scalar_tac)
      rw [hd1]
      refine ft_extend _ _ _ hbefore ?_
      intro ⟨h1, _⟩
      apply hdn; scalar_tac
  · simp only [WP.spec_ok]
    symm
    rw [Bool.eq_false_iff]
    intro h
    rw [Spec.Pvm.followsTerminator_iff] at h
    obtain ⟨d', hd', hw⟩ := h
    exact hbefore d' (by scalar_tac) hw
termination_by 25 - d.val
decreasing_by all_goals scalar_decr_tac

theorem follows_terminator_spec (prog : program.Program) (n : Usize)
    (hc : prog.code.length + 25 ≤ Usize.max) :
    control.follows_terminator prog n ⦃ r => r = (programOf prog).followsTerminator n.val ⦄ :=
  follows_terminator_loop_spec prog n 0#usize hc (by simp) (by simp)

/-- $n \in \varpi$. -/
theorem is_block_start_spec (prog : program.Program) (n : Usize)
    (hc : prog.code.length + 25 ≤ Usize.max) :
    control.is_block_start prog n ⦃ r => r = (programOf prog).isBlockStart n.val ⦄ := by
  unfold control.is_block_start
  rw [Spec.Pvm.isBlockStart_eq]
  split
  · rename_i h
    have h0 : n.val = 0 := by scalar_tac
    simp only [h0, beq_self_eq_true, Bool.true_or, Bool.true_and]
    rw [← h0]
    exact is_instr_start_spec prog n
  · rename_i h
    have hn : (n.val == 0) = false := by simp only [beq_eq_false_iff_ne]; scalar_tac
    simp only [hn, Bool.false_or]
    step with follows_terminator_spec as ⟨b, hb⟩
    split
    · rename_i hb1
      rw [← hb, hb1, Bool.true_and]
      exact is_instr_start_spec prog n
    · rename_i hb1
      simp only [← hb, hb1, Bool.false_and, WP.spec_ok]

/-- An integer target is in $\varpi$. -/
theorem is_block_start_int_spec (prog : program.Program) (b : I128)
    (hc : prog.code.length + 25 ≤ Usize.max) :
    control.is_block_start_int prog b ⦃ r => r = (programOf prog).isBlockStartInt b.val ⦄ := by
  unfold control.is_block_start_int
  rw [Spec.Pvm.isBlockStartInt_eq]
  split
  · rename_i h
    have h0 : b.val < 0 := by scalar_tac
    simp only [h0, ite_true, WP.spec_ok]
  · rename_i h
    have h0 : ¬ b.val < 0 := by scalar_tac
    simp only [h0, ite_false]
    have hmax : core.num.Usize.MAX.val ≤ I128.max := by
      simp only [core.num.Usize.MAX, UScalar.ofNatCore_val_eq]
      rcases Usize.bounds_eq with h | h <;> rw [h] <;> scalar_tac
    step with UScalar.hcast_inBounds_spec as ⟨m, hm⟩
    split
    · rename_i hgt
      simp only [WP.spec_ok]
      symm
      apply Spec.Pvm.isBlockStart_of_ge
      rw [code_size]
      scalar_tac
    · rename_i hgt
      step with IScalar.hcast_inBounds_spec as ⟨i1, hi1⟩
      have : i1.val = b.val.toNat := by scalar_tac
      rw [← this]
      exact is_block_start_spec prog i1 hc

theorem block_start_of_loop_spec (prog : program.Program) (n : Usize)
    (hc : prog.code.length + 25 ≤ Usize.max) :
    control.block_start_of_loop prog.code prog.mask prog.jump_table n ⦃ r =>
      r.val = (programOf prog).blockStartOf n.val ⦄ := by
  unfold control.block_start_of_loop
  have hp : ({ code := prog.code, mask := prog.mask, jump_table := prog.jump_table } :
      program.Program) = prog := rfl
  rw [hp]
  split
  · obtain ⟨m, hm⟩ : ∃ m, n.val = m + 1 := ⟨n.val - 1, by scalar_tac⟩
    rw [hm, Spec.Pvm.blockStartOf_succ, ← hm]
    step with is_block_start_spec as ⟨b, hb⟩
    split
    · rename_i hb1
      simp only [← hb, hb1, ite_true, WP.spec_ok]
    · rename_i hb1
      have hf : (programOf prog).isBlockStart n.val = false := by rw [← hb]; simpa using hb1
      rw [hf]
      simp only [Bool.false_eq_true, ite_false]
      step as ⟨n1, hn1⟩
      have : m = n1.val := by scalar_tac
      rw [this]
      exact block_start_of_loop_spec prog n1 hc
  · rename_i h
    have h0 : n.val = 0 := by scalar_tac
    simp only [h0, Spec.Pvm.blockStartOf_zero, WP.spec_ok]
    rfl
termination_by n.val
decreasing_by
  have _ : (1#usize).val = 1 := rfl
  omega

/-- $\mathfrak{L}(\imath)$. -/
theorem block_start_of_spec (prog : program.Program) (i : Usize)
    (hc : prog.code.length + 25 ≤ Usize.max) :
    control.block_start_of prog i ⦃ r => r.val = (programOf prog).blockStartOf i.val ⦄ := by
  unfold control.block_start_of
  by_cases hi : i < Slice.len prog.code
  · simp only [hi, ↓reduceIte]
    exact WP.spec_bind (Pₘ := fun n => n = i) (by simp)
      (fun n hn => hn ▸ block_start_of_loop_spec prog i hc)
  · simp only [hi, ↓reduceIte]
    have h := block_start_of_loop_spec prog (Slice.len prog.code) hc
    have e : (programOf prog).blockStartOf (Slice.len prog.code).val
        = (programOf prog).blockStartOf i.val := by
      rw [← Spec.Pvm.blockStartOf_min_size (programOf prog) i.val, code_size]
      congr 1
      simp only [Slice.len_val]
      scalar_tac
    rw [e] at h
    exact WP.spec_bind (Pₘ := fun n => n = Slice.len prog.code) (by simp) (fun n hn => hn ▸ h)

/-- A block-start target is a nonnegative index into $\mathbf{c}$. -/
theorem bsi_bounds (prog : program.Program) (b : Int)
    (h : (programOf prog).isBlockStartInt b = true) : 0 ≤ b ∧ b.toNat < prog.code.length := by
  rw [Spec.Pvm.isBlockStartInt_eq] at h
  split at h
  · simp at h
  · refine ⟨by omega, ?_⟩
    by_contra hge
    rw [Spec.Pvm.isBlockStart_of_ge _ _ (by rw [code_size]; omega)] at h
    simp at h

/-- Static jump (GP §A.4). -/
theorem sjump_spec (prog : program.Program) (i : Usize) (b : I128)
    (hc : prog.code.length + 25 ≤ Usize.max) :
    control.sjump prog i b ⦃ r => statusOf r.1 = ((programOf prog).sjump i.val b.val).1 ∧
      r.2.val = ((programOf prog).sjump i.val b.val).2 ⦄ := by
  unfold control.sjump
  rw [Spec.Pvm.sjump_eq]
  step with is_block_start_int_spec as ⟨t, ht⟩
  split
  · rename_i ht1
    have ⟨hnn, hlt⟩ := bsi_bounds prog b.val (by rw [← ht, ht1])
    step with IScalar.hcast_inBounds_spec as ⟨i1, hi1⟩
    simp only [← ht, ht1, ite_true, statusOf, true_and]
    scalar_tac
  · rename_i ht1
    simp only [← ht, ht1, Bool.false_eq_true, ite_false, statusOf, and_self, WP.spec_ok]

/-- Conditional branch (GP §A.4). -/
theorem branch_spec (prog : program.Program) (i : Usize) (b : I128) (c : Bool)
    (hc : prog.code.length + 25 ≤ Usize.max) (hi : i.val + 25 ≤ Usize.max) :
    control.branch prog i b c ⦃ r => statusOf r.1 = ((programOf prog).branch i.val b.val c).1 ∧
      r.2.val = ((programOf prog).branch i.val b.val c).2 ⦄ := by
  unfold control.branch
  rw [Spec.Pvm.branch_eq]
  step with next_spec as ⟨n, hn⟩
  step with is_block_start_int_spec as ⟨t, ht⟩
  split
  · rename_i ht1
    step with is_block_start_spec as ⟨u, hu⟩
    split
    · rename_i hu1
      have hbs : ((!(programOf prog).isBlockStartInt b.val) ||
          !(programOf prog).isBlockStart ((programOf prog).next i.val)) = false := by
        rw [← ht, ht1, ← hn, ← hu, hu1]; rfl
      simp only [hbs, Bool.false_eq_true, ite_false]
      split
      · rename_i hc1
        have ⟨hnn, hlt⟩ := bsi_bounds prog b.val (by rw [← ht, ht1])
        step with IScalar.hcast_inBounds_spec as ⟨i1, hi1⟩
        simp only [hc1, Bool.not_true, Bool.false_eq_true, ite_false, statusOf, true_and]
        scalar_tac
      · rename_i hc1
        simp only [hc1, Bool.not_false, ite_true, statusOf, true_and, WP.spec_ok]
        exact hn
    · rename_i hu1
      have hbs : ((!(programOf prog).isBlockStartInt b.val) ||
          !(programOf prog).isBlockStart ((programOf prog).next i.val)) = true := by
        rw [← hn, ← hu]; simp [hu1]
      simp only [hbs, ite_true, statusOf, and_self, WP.spec_ok]
  · rename_i ht1
    have hbs : ((!(programOf prog).isBlockStartInt b.val) ||
        !(programOf prog).isBlockStart ((programOf prog).next i.val)) = true := by
      rw [← ht]; simp [ht1]
    simp only [hbs, ite_true, statusOf, and_self, WP.spec_ok]

/-- Dynamic jump (GP eq. `jumptablealignment`). -/
theorem djump_spec (prog : program.Program) (i : Usize) (a : U64)
    (hc : prog.code.length + 25 ≤ Usize.max) :
    control.djump prog i a ⦃ r => statusOf r.1 = ((programOf prog).djump i.val a.val).1 ∧
      r.2.val = ((programOf prog).djump i.val a.val).2 ⦄ := by
  unfold control.djump
  rw [Spec.Pvm.djump_eq]
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  have h3 : i3.val = 2 ^ 32 - 2 ^ 16 := by
    rw [hi3, hi1, hi2]; simp [U64.size, U64.numBits]
  have hjs : (programOf prog).jumpTable.size = prog.jump_table.length := by
    simp [programOf, Slice.length]
  by_cases ha : a.val = 2 ^ 32 - 2 ^ 16
  · have : a = i3 := by scalar_tac
    simp only [this, ite_true, ← h3, statusOf, and_self, WP.spec_ok]
  · have hne : ¬ a = i3 := by intro h; apply ha; rw [h, h3]
    simp only [hne, ha, ite_false]
    by_cases h0 : a.val = 0
    · have : a = 0#u64 := by scalar_tac
      simp only [this, ite_true, statusOf, WP.spec_ok]
      simp
    · have h0' : ¬ a = 0#u64 := by intro h; apply h0; rw [h]; rfl
      simp only [h0', ite_false]
      step as ⟨i4, hi4⟩
      split
      · rename_i hodd
        have : a.val % 2 ≠ 0 := by simp at hodd; scalar_tac
        simp only [this, ne_eq, not_false_eq_true, or_true, ite_true, statusOf, and_self,
          WP.spec_ok]
      · rename_i hev
        have hev' : a.val % 2 = 0 := by simp at hev; scalar_tac
        step as ⟨i5, hi5⟩
        have hlen : prog.jump_table.len.val ≤ U64.max := by
          rcases Usize.bounds_eq with h | h <;> scalar_tac
        step with UScalar.cast_inBounds_spec as ⟨i7, hi7⟩
        split
        · rename_i hgt
          have : a.val > (programOf prog).jumpTable.size * 2 := by
            rw [hjs]; scalar_tac
          simp only [this, true_or, or_true, ite_true, statusOf, and_self, WP.spec_ok]
        · rename_i hgt
          have hcond : ¬ (a.val = 0 ∨ a.val > (programOf prog).jumpTable.size * 2 ∨ a.val % 2 ≠ 0) := by
            rw [hjs]; scalar_tac
          simp only [hcond, ite_false]
          step as ⟨i8, hi8⟩
          step with UScalar.cast_inBounds_spec as ⟨i9, hi9⟩
          step as ⟨i10, hi10⟩
          step with UScalar.cast_inBounds_spec as ⟨t, ht⟩
          have hget : t.val = (programOf prog).jumpTable.getD (a.val / 2 - 1) 0 := by
            have hidx : a.val / 2 - 1 < prog.jump_table.val.length := by scalar_tac
            have h9 : i9.val = a.val / 2 - 1 := by scalar_tac
            rw [ht, hi10]
            simp [programOf, Array.getD, hidx, h9]
          step with is_block_start_spec as ⟨u, hu⟩
          rw [← hget, ← hu]
          split
          · simp only [statusOf, true_and, WP.spec_ok]
          · simp only [statusOf, and_self, WP.spec_ok]

end Refines.JamPvm
