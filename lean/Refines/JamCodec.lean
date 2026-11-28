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
theorem encode_fixed_spec (l : Usize) (x : U64) (out : alloc.vec.Vec U8)
    (hlen : out.val.length + l.val ≤ Usize.max) :
    encode_fixed l x out ⦃ out' => bytes out' = bytes out ++ JAM.Codec.fixed l.val x.val ⦄ := by
  unfold encode_fixed
  have := encode_fixed_loop_spec l out x 0#usize (by simpa using hlen)
  simpa using this

end Refines.JamCodec
