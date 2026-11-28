import JAM.Shuffle

/-! # Characterisations of jam-lean's shuffle (GP v0.8.1 Appendix F)

The refinement proofs in `Refines/` use only the lemmas here, never jam-lean's definitions
directly. Each lemma is a paper-level statement of what the function computes. -/

namespace Spec.Shuffle

/-- $\mathcal{F}([], \mathbf{r}) = []$. -/
theorem shuffle_nil {α : Type} (r : List Nat) : JAM.Shuffle.shuffle ([] : List α) r = [] := by
  rw [JAM.Shuffle.shuffle]

/-- GP eq. F.1 for a non-empty $\mathbf{s}$ of length $l$, with $i = r_0 \bmod l$ (a missing $r_0$
    read as 0): the first output is $\mathbf{s}_i$; the rest is $\mathcal{F}$ of $\mathbf{s}$ with
    $\mathbf{s}_{l-1}$ moved into place $i$ and cut to $l - 1$ elements, against
    $\mathbf{r}_{1\ldots}$. -/
theorem shuffle_of_ne_nil {α : Type} (s : List α) (r : List Nat) (h : s ≠ []) :
    JAM.Shuffle.shuffle s r =
      s[r.headD 0 % s.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr h)) ::
        JAM.Shuffle.shuffle ((s.set (r.headD 0 % s.length) (s.getLast h)).take (s.length - 1))
          r.tail := by
  match s, h with
  | x :: xs, _ =>
    rw [JAM.Shuffle.shuffle]
    simp only [List.headD_eq_head?_getD, List.length_cons, Nat.add_sub_cancel]
    congr 1
    have hi : r.head?.getD 0 % (xs.length + 1) < (x :: xs).length := Nat.mod_lt _ (Nat.succ_pos _)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rfl

end Spec.Shuffle
