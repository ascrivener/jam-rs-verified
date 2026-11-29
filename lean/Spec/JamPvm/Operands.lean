import PVM.Instr

/-! # Characterisations of jam-lean's PVM operand helpers (GP v0.8.1 §A.2, §A.5)

The refinement proofs in `Refines/JamPvm/` use only the lemmas here, never jam-lean's
definitions directly. Each lemma is a paper-level statement of what a function computes. -/

namespace Spec.Pvm

open PVM

/-! ## Sign extension $\mathcal{X}_n$ (GP eq. `signedextension`) -/

/-- $\mathcal{X}_0(x) = 0$. -/
theorem sext_zero (x : Nat) : Num.sext 0 x = 0 := by simp [Num.sext, Nat.mod_one]

/-- For $1 \le n$, with $m = x \bmod 2^{8n}$: $\mathcal{X}_n(x) = m$ if $m < 2^{8n-1}$, otherwise
    $m + 2^{64} - 2^{8n}$. -/
theorem sext_pos (n x : Nat) (hn : 0 < n) :
    Num.sext n x =
      if x % 2 ^ (8 * n) < 2 ^ (8 * n - 1) then x % 2 ^ (8 * n)
      else x % 2 ^ (8 * n) + (2 ^ 64 - 2 ^ (8 * n)) := by
  have hpos : 0 < 2 ^ (8 * n - 1) := Nat.two_pow_pos _
  have h2 : 2 ^ (8 * n) = 2 * 2 ^ (8 * n - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  have hlt : x % 2 ^ (8 * n) < 2 * 2 ^ (8 * n - 1) := h2 ▸ Nat.mod_lt _ (Nat.two_pow_pos _)
  simp only [Num.sext, Nat.pos_iff_ne_zero.mp hn, ite_false]
  split
  · rename_i h; simp [Nat.div_eq_of_lt h]
  · rename_i h
    have : x % 2 ^ (8 * n) / 2 ^ (8 * n - 1) = 1 := by
      apply Nat.div_eq_of_lt_le <;> omega
    simp [this]

/-- For $n \ge 8$ and $x < 2^{64}$: $\mathcal{X}_n(x) = x$. -/
theorem sext_of_ge (n x : Nat) (hn : 8 ≤ n) (hx : x < 2 ^ 64) : Num.sext n x = x := by
  have hmod : x % 2 ^ (8 * n) = x :=
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
  have : 2 ^ 64 - 2 ^ (8 * n) = 0 :=
    Nat.sub_eq_zero_of_le (Nat.pow_le_pow_right (by decide) (by omega))
  simp [Num.sext, hmod, this]

/-! ## $\zeta$, the bitmask and skip (GP §A.2) -/

/-- $\zeta_j = \mathbf{c}_j$ for $j < |\mathbf{c}|$, and 0 past the end (GP eq. `instructions`). -/
theorem zeta_eq (P : Program) (j : Nat) :
    P.zeta j = if h : j < P.code.size then P.code[j].toNat else 0 := by
  unfold Program.zeta
  split
  · rename_i h; simp [h]
  · rename_i h; simp [h]

/-- $(\mathbf{k} \frown [1, 1, \dots])_j$ is $\mathbf{k}_j$ for $j < |\mathbf{k}|$, and 1 past the end. -/
theorem maskExt_eq (P : Program) (j : Nat) :
    P.maskExt j = if h : j < P.mask.size then P.mask[j] else true := by
  unfold Program.maskExt
  split <;> simp_all

/-- skip is the least $j < 24$ with $(\mathbf{k} \frown [1, 1, \dots])_{i+1+j} = 1$ … -/
theorem skip_eq_of (P : Program) (i j : Nat) (hj : j < 24)
    (hbefore : ∀ j' < j, P.maskExt (i + 1 + j') = false) (hat : P.maskExt (i + 1 + j) = true) :
    P.skip i = j := by
  unfold Program.skip
  suffices h : (List.range 24).find? (fun j => P.maskExt (i + 1 + j)) = some j by simp [h]
  rw [List.find?_eq_some_iff_getElem]
  refine ⟨hat, j, by simpa using hj, by simp, fun k hk => ?_⟩
  simpa using hbefore k (by simpa using hk)

/-- … and 24 if there is none. -/
theorem skip_eq_24 (P : Program) (i : Nat) (h : ∀ j < 24, P.maskExt (i + 1 + j) = false) :
    P.skip i = 24 := by
  unfold Program.skip
  suffices h : (List.range 24).find? (fun j => P.maskExt (i + 1 + j)) = none by simp [h]
  simpa [List.find?_eq_none] using h

/-- skip is at most 24. -/
theorem skip_le (P : Program) (i : Nat) : P.skip i ≤ 24 := by
  unfold Program.skip
  cases h : (List.range 24).find? (fun j => P.maskExt (i + 1 + j)) with
  | none => simp
  | some j =>
    have := List.mem_of_find?_eq_some h
    simp at this ⊢; omega

/-! ## Little-endian immediates (GP §A.5, operand definitions) -/

/-- $\mathcal{E}_0^{-1}(\zeta_{s \dots +0}) = 0$. -/
theorem zetaLE_zero (P : Program) (s : Nat) : P.zetaLE s 0 = 0 := rfl

/-- $\mathcal{E}_{n+1}^{-1}(\zeta_{s \dots+n+1}) = \zeta_s + 256 \cdot \mathcal{E}_n^{-1}(\zeta_{s+1 \dots+n})$. -/
theorem zetaLE_succ (P : Program) (s n : Nat) :
    P.zetaLE s (n + 1) = P.zeta s + 256 * P.zetaLE (s + 1) n := by
  simp only [Program.zetaLE, Program.zetaBytes, List.range_succ_eq_map, List.map_cons,
    List.map_map, Num.decodeLE]
  have hz : P.zeta s < 256 := by
    rw [zeta_eq]; split
    · exact UInt8.toNat_lt _
    · decide
  congr 2
  · simp [Nat.mod_eq_of_lt hz]
  · congr 1; apply List.map_congr_left; intro k _; simp [Function.comp, Nat.add_assoc, Nat.add_comm 1]

/-- A sign-extended immediate: $\mathcal{X}_n(\mathcal{E}_n^{-1}(\zeta_{s \dots+n}))$, reduced to 64 bits. -/
theorem immAt_eq (P : Program) (s n : Nat) :
    P.immAt s n = UInt64.ofNat (Num.sext n (P.zetaLE s n)) := rfl

end Spec.Pvm
