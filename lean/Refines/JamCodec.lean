import Generated.JamCodec.Funs
import Bridge.Bytes
import Spec.JamCodec

/-! # The Rust codec refines jam-lean's (GP v0.8.1 Appendix C)

The proofs use jam-lean only through the characterisation lemmas of `Spec/JamCodec.lean`.

Each theorem states that a function of `crates/jam-codec`, as translated by Aeneas, terminates
without panicking and appends exactly jam-lean's encoding to its output vector. The hypotheses on
`out`'s length only rule out the vector growing past `usize::MAX`. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamCodec

open jam_codec Bridge

/-- Loop of `encode_fixed`: from counter `i` and remaining value `v`, the loop appends
    $\mathcal{E}_{l-i}(v)$. -/
theorem encode_fixed_loop_spec (l : Usize) (out : alloc.vec.Vec U8) (v : U64) (i : Usize)
    (hlen : out.val.length + (l.val - i.val) ≤ Usize.max) :
    encode_fixed_loop l out v i ⦃ out' =>
      bytes out' = bytes out ++ JAM.Codec.fixed (l.val - i.val) v.val ⦄ := by
  unfold encode_fixed_loop
  split
  · step*
    case hlen => simp only [out1_post, List.length_append, List.length_singleton]; scalar_tac
    have hn : l.val - i.val = (l.val - i3.val) + 1 := by scalar_tac
    have hi2 : i2.val = v.val % 256 := by
      rw [i2_post, UScalar.cast_val_eq, i1_post, UScalar.val_and]
      simp [Nat.and_two_pow_sub_one_eq_mod (n := 8)]
    have hv1 : v1.val = v.val / 256 := by rw [v1_post, Nat.shiftRight_eq_div_pow]
    rw [‹bytes _ = bytes out1 ++ _›, hn, hv1]
    simp [out1_post, Spec.Codec.fixed_succ, hi2]
  · simp_all [show l.val - i.val = 0 by scalar_tac, Spec.Codec.fixed_zero]
termination_by l.val - i.val
decreasing_by scalar_decr_tac

/-- $\mathcal{E}_l$: the Rust `encode_fixed l x out` appends exactly `JAM.Codec.fixed l x` to `out`.
    (`x < 2^64` by its type; jam-lean's `fixed` is defined on all of `Nat`.) -/
@[step]
theorem encode_fixed_spec (l : Usize) (x : U64) (out : alloc.vec.Vec U8)
    (hlen : out.val.length + l.val ≤ Usize.max) :
    encode_fixed l x out ⦃ out' => bytes out' = bytes out ++ JAM.Codec.fixed l.val x.val ⦄ := by
  unfold encode_fixed
  have := encode_fixed_loop_spec l out x 0#usize (by simpa using hlen)
  simpa using this

/-- The band search of `encode_nat`: from `l` (with every band below `l` already ruled out), the loop
    returns the `l' ≤ 8` with $2^{7l'} \le x$ (or `l' = 0`) and, when `l' < 8`, $x < 2^{7(l'+1)}$. -/
@[step]
theorem encode_nat_loop_spec (x : U64) (l : Usize) (hl : l.val ≤ 8)
    (hlo : l.val = 0 ∨ 2 ^ (7 * l.val) ≤ x.val) :
    encode_nat_loop x l ⦃ l' =>
      l'.val ≤ 8 ∧ (l'.val = 0 ∨ 2 ^ (7 * l'.val) ≤ x.val) ∧
      (l'.val < 8 → x.val < 2 ^ (7 * (l'.val + 1))) ⦄ := by
  unfold encode_nat_loop
  split
  · step*
    all_goals
      have hpow : (2 : Nat) ^ (7 * (l.val + 1)) < U64.size := by
        rw [U64.size, U64.numBits]
        exact Nat.pow_lt_pow_right (by decide) (by scalar_tac)
      have hi2 : i2.val = 2 ^ (7 * (l.val + 1)) := by
        rw [i2_post, i1_post, i_post, Nat.one_shiftLeft, Nat.mod_eq_of_lt hpow]
      first
      | (have : i2.val ≤ x.val := by scalar_tac
         right; rw [i_post]; omega)
      | (have : x.val < i2.val := by scalar_tac
         exact ⟨hl, hlo, fun _ => by omega⟩)
  · simp_all
termination_by 8 - l.val
decreasing_by scalar_decr_tac

/-- $\mathcal{E}$: the Rust `encode_nat x out` appends exactly `JAM.Codec.nat x` to `out`. -/
@[step]
theorem encode_nat_spec (x : U64) (out : alloc.vec.Vec U8) (hlen : out.val.length + 9 ≤ Usize.max) :
    encode_nat x out ⦃ out' => bytes out' = bytes out ++ JAM.Codec.nat x.val ⦄ := by
  unfold encode_nat
  step with encode_nat_loop_spec as ⟨l, hl8', hlo, hhi⟩
  split
  · -- l = 8: x ≥ 2^56, and ℰ(x) = [255] ⌢ ℰ_8(x).
    have hl : l.val = 8 := by scalar_tac
    have hx : 2 ^ 56 ≤ x.val := by
      rcases hlo with h | h
      · simp_all
      · simpa [hl] using h
    step*
    · simp only [out1_post, List.length_append, List.length_singleton]; scalar_tac
    · rw [‹bytes _ = bytes out1 ++ _›, Spec.Codec.nat_of_ge _ hx]
      simp [out1_post]
  · -- l < 8: prefix octet, then ℰ_l(x mod 2^{8l}).
    have hl : l.val < 8 := by scalar_tac
    have hx := hhi hl
    have hpow : (2 : Nat) ^ (8 * l.val) < U64.size := by
      rw [U64.size, U64.numBits]; exact Nat.pow_lt_pow_right (by decide) (by scalar_tac)
    have hi5 : ∀ (i2 : Usize) (i5 : U64), i2.val = 8 * l.val → i5.val = 1 <<< i2.val % U64.size →
        i5.val = 2 ^ (8 * l.val) := by
      intro i2 i5 h2 h5; rw [h5, h2, Nat.one_shiftLeft, Nat.mod_eq_of_lt hpow]
    step*
    · simp [i_post, Nat.shiftRight_le]
    · have : i3.val ≤ x.val := by rw [i3_post]; exact Nat.shiftRight_le _ _
      have : x.val < 2 ^ 56 := lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega))
      scalar_tac
    · have := hi5 i2 i5 i2_post i5_post
      have : 1 ≤ 2 ^ (8 * l.val) := Nat.one_le_two_pow
      scalar_tac
    · simp only [out1_post, List.length_append, List.length_singleton]; scalar_tac
    · have h5 := hi5 i2 i5 i2_post i5_post
      have hi : i.val = 2 ^ (8 - l.val) := by
        rw [i_post, Nat.shiftRight_eq_div_pow, show (256 : Nat) = 2 ^ 8 from rfl,
          Nat.pow_div (by omega) (by decide)]
      have hi3 : i3.val = x.val / 2 ^ (8 * l.val) := by rw [i3_post, i2_post, Nat.shiftRight_eq_div_pow]
      have hi7 : i7.val = x.val % 2 ^ (8 * l.val) := by
        rw [i7_post, UScalar.val_and, i6_post, h5, Nat.and_two_pow_sub_one_eq_mod]
      have hi4 : i4.val = «prefix».val % 256 := by rw [i4_post, UScalar.cast_val_eq]; rfl
      rw [‹bytes _ = bytes out1 ++ _›, Spec.Codec.nat_of_lt _ _ hl hlo hx, hi7]
      simp only [bytes_def, out1_post, List.map_append, List.map_cons, List.map_nil,
        List.append_assoc, List.singleton_append, hi4, prefix_post, i1_post, hi, hi3]
      rw [show (256 : Nat) = 2 ^ 8 from rfl, UInt8.ofNat_mod_size]

end Refines.JamCodec
