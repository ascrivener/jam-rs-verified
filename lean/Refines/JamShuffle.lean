import Generated.JamShuffle.Funs
import Spec.JamShuffle

/-! # The Rust shuffle refines jam-lean's (GP v0.8.1 Appendix F)

The proofs use jam-lean only through the characterisation lemmas of `Spec/JamShuffle.lean`.

`shuffle_spec` states that `crates/jam-shuffle`'s `shuffle`, as translated by Aeneas, returns
without panicking and equals jam-lean's $\mathcal{F}$, with no hypotheses. The Rust entropy is a
`u32` slice (what $\mathcal{Q}_l$ produces, GP eq. F.3), so the theorem covers jam-lean's
$\mathcal{F}(\mathbf{s}, \mathbf{r})$ for every $\mathbf{r}$ with entries below $2^{32}$. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamShuffle

open jam_shuffle

/-- The entropy sequence as jam-lean's `List Nat`. -/
abbrev nats (r : Slice U32) : List Nat := r.val.map (·.val)

/-- Reading $r_k$, with a missing value read as 0 (as jam-lean's `headD 0`). -/
theorem entropy_read_spec (r : Slice U32) (k : Usize) :
    (if k < r.len then r.index_usize k else ok 0#u32) ⦃ rk =>
      rk.val = ((nats r).drop k.val).headD 0 ⦄ := by
  split
  · step
    have hk : k.val < r.length := by scalar_tac
    simp [List.headD_eq_head?_getD, rk_post, List.getElem?_eq_getElem hk]
  · simp_all [List.headD_eq_head?_getD]

set_option maxHeartbeats 1000000 in
/-- Loop of `shuffle`: the first `m` places of `s` hold the elements not yet taken, and `k`
    entropy values have been used; the loop appends $\mathcal{F}$ of the former against the rest. -/
theorem shuffle_loop_spec {T : Type} (s : alloc.vec.Vec T) (r : Slice U32)
    (out : alloc.vec.Vec T) (m k : Usize)
    (hm : m.val ≤ s.length) (hk : k.val + m.val ≤ Usize.max)
    (hout : out.length + m.val ≤ Usize.max) :
    shuffle_loop s r out m k ⦃ out' =>
      out'.val = out.val ++ JAM.Shuffle.shuffle (s.val.take m.val) ((nats r).drop k.val) ⦄ := by
  unfold shuffle_loop
  split
  · step with entropy_read_spec r k as ⟨rk, hrk⟩
    step*
    case hm => simp [index_mut_back_post]; scalar_tac
    case hout => simp [out1_post]; scalar_tac
    have hlen : (s.val.take m.val).length = m.val := by simp; scalar_tac
    have hne : s.val.take m.val ≠ [] := by
      intro h; have := congrArg List.length h; rw [hlen] at this; simp at this; scalar_tac
    have hi1 : i1.val = rk.val := by
      rw [i1_post]; simp only [UScalar.cast_val_eq]
      apply Nat.mod_eq_of_lt
      rcases System.Platform.numBits_eq with h | h <;> rw [UScalarTy.Usize_numBits_eq, h] <;> scalar_tac
    have hi : ((nats r).drop k.val).headD 0 % (s.val.take m.val).length = i2.val := by
      rw [hlen, ← hrk, ← hi1, i2_post]
    rw [out'_post, out1_post, Spec.Shuffle.shuffle_of_ne_nil _ _ hne, List.append_assoc,
      List.singleton_append]
    congr 2
    · simp only [hi, t_post, List.getElem_take]
    · rw [hi]
      congr 1
      · rw [index_mut_back_post, List.getLast_eq_getElem]
        simp only [alloc.vec.Vec.set_val_eq, List.take_set, List.take_take, hlen, i3_post, t1_post,
          List.getElem_take]
        congr 2
        omega
      · rw [k1_post, List.tail_drop]
  · have : m.val = 0 := by scalar_tac
    simp [this, Spec.Shuffle.shuffle_nil]
termination_by m.val
decreasing_by scalar_decr_tac

/-- $\mathcal{F}$ (GP eq. F.1): the Rust `shuffle s r` returns exactly
    `JAM.Shuffle.shuffle s r`, for every `Copy` type of elements and every entropy sequence `r`
    (jam-lean reads a missing $r_k$ as 0, and so does the Rust). -/
theorem shuffle_spec {T : Type} (inst : core.marker.Copy T) (s : alloc.vec.Vec T)
    (r : Slice U32) :
    shuffle inst s r ⦃ out => out.val = JAM.Shuffle.shuffle s.val (nats r) ⦄ := by
  unfold shuffle
  have := shuffle_loop_spec s r (alloc.vec.Vec.new T) s.len 0#usize (by simp) (by scalar_tac)
    (by simp)
  simpa using this

end Refines.JamShuffle
