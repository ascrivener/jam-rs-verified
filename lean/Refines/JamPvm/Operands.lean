import Generated.JamPvm.Funs
import Bridge.JamPvm.Program
import Spec.JamPvm.Operands

/-! # The Rust PVM operand helpers refine jam-lean's (GP v0.8.1 §A.2, §A.5)

The proofs use jam-lean only through the characterisation lemmas of `Spec/JamPvm.lean`.

Each theorem states that a function of `crates/jam-pvm`, as translated by Aeneas, returns without
panicking and computes jam-lean's value. Program data is related to jam-lean's `PVM.Program` by
`P.code = Bridge.Pvm.byteArray code` and `P.mask = mask.val.toArray`. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamPvm

open jam_pvm jam_pvm.operands Bridge.Pvm

/-! ## Operand helpers -/

/-- $\mathcal{X}_n$: `sext n x` is `PVM.Num.sext n x`. -/
theorem sext_spec (n : Usize) (x : U64) :
    sext n x ⦃ r => r.val = PVM.Num.sext n.val x.val ⦄ := by
  unfold sext
  split
  · simp_all [Spec.Pvm.sext_zero]
  · split
    · simp only [WP.spec_ok]; rw [Spec.Pvm.sext_of_ge _ _ (by scalar_tac) x.hBounds]
    · have hn0 : 0 < n.val := by scalar_tac
      have hn8 : n.val < 8 := by scalar_tac
      have hlt : 2 ^ (8 * n.val) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
      have hge : 256 ≤ 2 ^ (8 * n.val) := by
        have := Nat.pow_le_pow_right (n := 2) (by decide) (show 8 ≤ 8 * n.val by omega); simpa using this
      have hhalf : 2 ^ (8 * n.val) / 2 = 2 ^ (8 * n.val - 1) := by
        rw [show 8 * n.val = (8 * n.val - 1) + 1 by omega, Nat.pow_succ, Nat.mul_div_cancel _ (by decide)]
        congr 1
      step as ⟨i, hi⟩
      step as ⟨w, hw, hw1⟩
      have hw' : w.val = 2 ^ (8 * n.val) := by
        rw [hw, hi, Nat.one_shiftLeft]; exact Nat.mod_eq_of_lt (by simpa [U64.size, U64.numBits] using hlt)
      step as ⟨m, hm⟩
      step as ⟨i1, hi1⟩
      rw [Spec.Pvm.sext_pos _ _ hn0]
      rw [hw'] at hm
      rw [hw', hhalf] at hi1
      split
      · rename_i h
        simp only [WP.spec_ok]
        have : m.val < i1.val := by scalar_tac
        have h' : x.val % 2 ^ (8 * n.val) < 2 ^ (8 * n.val - 1) := by omega
        simp only [h', ite_true]; exact hm
      · rename_i h
        have : ¬ m.val < i1.val := by scalar_tac
        have hm2 : m.val < 2 ^ (8 * n.val) := hm ▸ Nat.mod_lt _ (Nat.two_pow_pos _)
        have h' : ¬ x.val % 2 ^ (8 * n.val) < 2 ^ (8 * n.val - 1) := by omega
        simp only [h', ite_false]
        have hMAX : core.num.U64.MAX.val = 2 ^ 64 - 1 := rfl
        have hr : U64.rMax = 2 ^ 64 - 1 := rfl
        have hx : U64.max = 2 ^ 64 - 1 := by simp [U64.max, U64.numBits]
        step*

/-- $\zeta_{i+\text{off}}$: `zeta code i off` is `P.zeta (i + off)`. -/
theorem zeta_spec (P : PVM.Program) (code : Slice U8) (hc : P.code = byteArray code)
    (i off : Usize) :
    zeta code i off ⦃ r => r.val = P.zeta (i.val + off.val) ⦄ := by
  unfold zeta
  rw [Spec.Pvm.zeta_eq]
  have hs : P.code.size = code.length := by simp [hc]
  by_cases h : i.val + off.val < P.code.size
  · simp only [h, ↓reduceDIte]
    have h1 : i < Slice.len code := by scalar_tac
    have h2 : off.val < code.length - i.val := by scalar_tac
    simp only [h1, ite_true]
    step*
    simp only [hc] at h ⊢
    rw [byteArray_getElem_toNat]; simp [*]
  · simp only [h, ↓reduceDIte]
    split
    · step*
    · simp

/-- $(\mathbf{k} \frown [1, 1, \dots])_{i+\text{off}}$: `mask_ext mask i off` is `P.maskExt (i + off)`. -/
theorem mask_ext_spec (P : PVM.Program) (mask : Slice Bool) (hk : P.mask = mask.val.toArray)
    (i off : Usize) :
    mask_ext mask i off ⦃ r => r = P.maskExt (i.val + off.val) ⦄ := by
  unfold mask_ext
  rw [Spec.Pvm.maskExt_eq]
  have hs : P.mask.size = mask.length := by simp [hk, Slice.length]
  by_cases h : i.val + off.val < P.mask.size
  · simp only [h, ↓reduceDIte]
    have h1 : i < Slice.len mask := by scalar_tac
    simp only [h1, ite_true]
    step*
    simp [*]
  · simp only [h, ↓reduceDIte]
    split
    · step*
    · simp

/-- Loop of `skip`: from counter `j ≤ 24`, with no set bit at `i + 1 + j'` for `j' < j`, the loop
    returns `skip(i)`. -/
theorem skip_loop_spec (P : PVM.Program) (mask : Slice Bool) (hk : P.mask = mask.val.toArray)
    (i j : Usize) (hj : j.val ≤ 24)
    (hbefore : ∀ j' < j.val, P.maskExt (i.val + 1 + j') = false) :
    skip_loop mask i j ⦃ r => r.val = P.skip i.val ⦄ := by
  unfold skip_loop
  split
  · step as ⟨j1, hj1⟩
    step with mask_ext_spec P mask hk as ⟨b, hb⟩
    split
    · simp only [WP.spec_ok]
      rw [Spec.Pvm.skip_eq_of P i.val j.val (by scalar_tac) hbefore]
      rw [show i.val + 1 + j.val = i.val + (j.val + 1) by omega]; simp_all
    · apply skip_loop_spec P mask hk i j1 (by scalar_tac)
      intro j' hj'
      rcases Nat.lt_or_ge j' j.val with h | h
      · exact hbefore j' h
      · have : j' = j.val := by scalar_tac
        subst this; rw [show i.val + 1 + j.val = i.val + (j.val + 1) by omega]; simp_all
  · simp only [WP.spec_ok]
    rw [Spec.Pvm.skip_eq_24 P i.val (fun j' hj' => hbefore j' (by scalar_tac))]
    rfl
termination_by 24 - j.val
decreasing_by scalar_decr_tac

/-- skip: `skip mask i` is `P.skip i`. -/
theorem skip_spec (P : PVM.Program) (mask : Slice Bool) (hk : P.mask = mask.val.toArray)
    (i : Usize) :
    skip mask i ⦃ r => r.val = P.skip i.val ⦄ :=
  skip_loop_spec P mask hk i 0#usize (by simp) (by simp)

/-- Loop of `read_le`: with `k` octets left to read (from the top) and `acc` holding
    $\mathcal{E}_{n-k}^{-1}(\zeta_{i+\text{off}+k \dots+(n-k)})$, the loop returns $\mathcal{E}_n^{-1}(\zeta_{i+\text{off} \dots+n})$. -/
theorem read_le_loop_spec (P : PVM.Program) (code : Slice U8) (hc : P.code = byteArray code)
    (i off : Usize) (n : Nat) (acc : U64) (k : Usize) (hk : k.val ≤ n) (hn : n ≤ 8)
    (hoff : off.val + n ≤ Usize.max)
    (hacc : acc.val = P.zetaLE (i.val + off.val + k.val) (n - k.val))
    (hbound : acc.val < 2 ^ (8 * (n - k.val))) :
    read_le_loop code i off acc k ⦃ r => r.val = P.zetaLE (i.val + off.val) n ⦄ := by
  unfold read_le_loop
  split
  · have hk0 : 0 < k.val := by scalar_tac
    have hb : acc.val * 256 < 2 ^ (8 * (n - k.val) + 8) := by
      rw [Nat.pow_add]; exact Nat.mul_lt_mul_of_pos_right hbound (by decide)
    have hb' : 2 ^ (8 * (n - k.val) + 8) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
    step as ⟨k1, hk1⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step with zeta_spec P code hc as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    have hi4' : i4.val = i3.val := by simp [hi4]
    step as ⟨acc1, hacc1⟩
    apply read_le_loop_spec P code hc i off n acc1 k1 (by scalar_tac) hn hoff
    · rw [hacc1, hi4', hi3, hi1, hacc, hi2, hk1,
        show n - (k.val - 1) = (n - k.val) + 1 by omega, Spec.Pvm.zetaLE_succ]
      rw [show i.val + off.val + (k.val - 1) + 1 = i.val + off.val + k.val by omega,
        show i.val + (off.val + (k.val - 1)) = i.val + off.val + (k.val - 1) by omega]
      ring
    · rw [hk1, show n - (k.val - 1) = (n - k.val) + 1 by omega]
      have : i3.val < 256 := i3.hBounds
      have h8 : 2 ^ (8 * (n - k.val + 1)) = 2 ^ (8 * (n - k.val)) * 256 := by
        rw [Nat.mul_add, Nat.pow_add]
      scalar_tac
  · have : k.val = 0 := by scalar_tac
    simp_all
termination_by k.val
decreasing_by scalar_decr_tac

/-- $\mathcal{E}_n^{-1}(\zeta_{i+\text{off} \dots+n})$: `read_le code i off n` is `P.zetaLE (i + off) n`, for `n ≤ 8`. -/
theorem read_le_spec (P : PVM.Program) (code : Slice U8) (hc : P.code = byteArray code)
    (i off n : Usize) (hn : n.val ≤ 8) (hoff : off.val + n.val ≤ Usize.max) :
    read_le code i off n ⦃ r => r.val = P.zetaLE (i.val + off.val) n.val ⦄ :=
  read_le_loop_spec P code hc i off n.val 0#u64 n le_rfl hn hoff
    (by simp [Spec.Pvm.zetaLE_zero]) (by simp)

/-- $\mathcal{X}_n(\mathcal{E}_n^{-1}(\zeta_{i+\text{off} \dots+n}))$: `imm_at code i off n` is `P.immAt (i + off) n`,
    for `n ≤ 8`. -/
theorem imm_at_spec (P : PVM.Program) (code : Slice U8) (hc : P.code = byteArray code)
    (i off n : Usize) (hn : n.val ≤ 8) (hoff : off.val + n.val ≤ Usize.max) :
    imm_at code i off n ⦃ r => UInt64.ofNat r.val = P.immAt (i.val + off.val) n.val ⦄ := by
  unfold imm_at
  step with read_le_spec P code hc i off n hn hoff as ⟨v, hv⟩
  step with sext_spec as ⟨r, hr⟩
  rw [Spec.Pvm.immAt_eq, hr, hv]

end Refines.JamPvm
