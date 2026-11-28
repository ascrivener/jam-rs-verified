import JAM.Codec

/-! # Characterisations of jam-lean's codec (GP v0.8.1 Appendix C)

The refinement proofs in `Refines/` use only the lemmas here, never jam-lean's definitions
directly. If jam-lean refactors a definition, only the lemma here needs re-proving. Each lemma is a
paper-level statement of what the function computes. -/

namespace Spec.Codec

/-- $\mathcal{E}_0(x) = []$. -/
theorem fixed_zero (x : Nat) : JAM.Codec.fixed 0 x = [] := rfl

/-- $\mathcal{E}_{l+1}(x) = [x \bmod 256] \frown \mathcal{E}_l(\lfloor x / 256 \rfloor)$: the low octet first. -/
theorem fixed_succ (l x : Nat) :
    JAM.Codec.fixed (l + 1) x = UInt8.ofNat (x % 256) :: JAM.Codec.fixed l (x / 256) := rfl

/-- $|\mathcal{E}_l(x)| = l$. -/
theorem length_fixed (l x : Nat) : (JAM.Codec.fixed l x).length = l := by
  induction l generalizing x with
  | zero => rfl
  | succ l ih => simp [fixed_succ, ih]

/-- The length-band predicate inside `PVM.Blob.encodeNat`. -/
private abbrev band (x l : Nat) : Bool := decide (2 ^ (7 * l) ≤ x) && decide (x < 2 ^ (7 * (l + 1)))

private theorem find_band_some (x l : Nat) (hl : l < 8) (hlo : 2 ^ (7 * l) ≤ x)
    (hhi : x < 2 ^ (7 * (l + 1))) : (List.range 8).find? (band x) = some l := by
  rw [List.find?_eq_some_iff_getElem]
  refine ⟨by simp [band, hlo, hhi], l, by simpa using hl, by simp, fun j hj => ?_⟩
  have : 2 ^ (7 * (j + 1)) ≤ 2 ^ (7 * l) := Nat.pow_le_pow_right (by decide) (by omega)
  simp [band]; omega

private theorem find_band_none (x : Nat) (h : 2 ^ 56 ≤ x) : (List.range 8).find? (band x) = none := by
  rw [List.find?_eq_none]
  intro k hk
  have hk : k < 8 := by simpa using hk
  have : 2 ^ (7 * (k + 1)) ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) (by omega)
  simp [band]; omega

/-- $\mathcal{E}(x)$ for $x < 2^{56}$: with `l < 8` the number of extra octets, $2^{7l} \le x < 2^{7(l+1)}$
    (or `l = 0`, covering `x = 0`), $\mathcal{E}(x) = [2^8 - 2^{8-l} + \lfloor x / 2^{8l} \rfloor] \frown \mathcal{E}_l(x \bmod 2^{8l})$. -/
theorem nat_of_lt (x l : Nat) (hl : l < 8) (hlo : l = 0 ∨ 2 ^ (7 * l) ≤ x)
    (hhi : x < 2 ^ (7 * (l + 1))) :
    JAM.Codec.nat x =
      UInt8.ofNat (2 ^ 8 - 2 ^ (8 - l) + x / 2 ^ (8 * l)) :: JAM.Codec.fixed l (x % 2 ^ (8 * l)) := by
  unfold JAM.Codec.nat PVM.Blob.encodeNat
  by_cases hx : x = 0
  · subst hx
    rcases hlo with rfl | h
    · rfl
    · have : 1 ≤ 2 ^ (7 * l) := Nat.one_le_two_pow; omega
  · have hlo' : 2 ^ (7 * l) ≤ x := by rcases hlo with rfl | h <;> simp_all; omega
    have := find_band_some x l hl hlo' hhi
    simp only [hx, ite_false, this, JAM.Codec.fixed]

/-- $\mathcal{E}(x) = [255] \frown \mathcal{E}_8(x)$ for $x \ge 2^{56}$. -/
theorem nat_of_ge (x : Nat) (h : 2 ^ 56 ≤ x) : JAM.Codec.nat x = 255 :: JAM.Codec.fixed 8 x := by
  unfold JAM.Codec.nat PVM.Blob.encodeNat
  have := find_band_none x h
  simp only [show x ≠ 0 by omega, ite_false, this, JAM.Codec.fixed]

/-- $|\mathcal{E}(x)| \le 9$. -/
theorem length_nat_le (x : Nat) : (JAM.Codec.nat x).length ≤ 9 := by
  unfold JAM.Codec.nat PVM.Blob.encodeNat
  split
  · simp
  · split
    · rename_i l hl
      have : l < 8 := by simpa using List.mem_of_find?_eq_some hl
      have := length_fixed l (x % 2 ^ (8 * l))
      simp only [JAM.Codec.fixed] at this
      simp [this]; omega
    · have := length_fixed 8 x
      simp only [JAM.Codec.fixed] at this
      simp [this]

/-- $\mathcal{E}(\updownarrow b) = \mathcal{E}(|b|) \frown b$. -/
theorem var_eq (b : ByteArray) : JAM.Codec.var b = JAM.Codec.nat b.size ++ b.toList := rfl

/-- $\mathcal{E}([]) = []$. -/
theorem seq_nil {α : Type} (e : α → List UInt8) : JAM.Codec.seq e [] = [] := rfl

/-- $\mathcal{E}([x] \frown xs) = \mathcal{E}(x) \frown \mathcal{E}(xs)$. -/
theorem seq_cons {α : Type} (e : α → List UInt8) (x : α) (xs : List α) :
    JAM.Codec.seq e (x :: xs) = e x ++ JAM.Codec.seq e xs := rfl

/-- $\mathcal{E}(\updownarrow xs) = \mathcal{E}(|xs|) \frown \mathcal{E}(xs)$. -/
theorem varSeq_eq {α : Type} (e : α → List UInt8) (xs : List α) :
    JAM.Codec.varSeq e xs = JAM.Codec.nat xs.length ++ JAM.Codec.seq e xs := rfl

end Spec.Codec
