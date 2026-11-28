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

/-- $\mathcal{E}_4(q)$: the four low octets of $q$, little-endian. -/
theorem encodeLE_four (q : Nat) :
    PVM.Num.encodeLE 4 q =
      [UInt8.ofNat (q % 256), UInt8.ofNat (q / 256 % 256), UInt8.ofNat (q / 65536 % 256),
        UInt8.ofNat (q / 16777216 % 256)] := by
  simp [PVM.Num.encodeLE, Nat.div_div_eq_div_mul]

/-- $\mathcal{E}_4^{-1}$ of four octets: $b_0 + 256 (b_1 + 256 (b_2 + 256 b_3))$. -/
theorem decodeLE_four (b₀ b₁ b₂ b₃ : UInt8) :
    PVM.Num.decodeLE [b₀, b₁, b₂, b₃] =
      b₀.toNat + 256 * (b₁.toNat + 256 * (b₂.toNat + 256 * b₃.toNat)) := by
  simp [PVM.Num.decodeLE]

/-- $\mathcal{Q}_l(h)$ (GP eq. F.3), element by element: element $i$ is $\mathcal{E}_4^{-1}$ of
    octets $4i \bmod 32 \ldots {+4}$ of $\mathcal{H}(h \frown \mathcal{E}_4(\lfloor i/8 \rfloor))$. -/
theorem seqFromHash_eq (l : Nat) (h : ByteArray) :
    JAM.Shuffle.seqFromHash l h = (List.range l).map fun i =>
      PVM.Num.decodeLE
        ((JAM.Blake2b.hash256 (h ++ ⟨(PVM.Num.encodeLE 4 (i / 8)).toArray⟩)).extract
          (4 * i % 32) (4 * i % 32 + 4)).toList := rfl

/-- $\mathcal{F}(\mathbf{s}, h) = \mathcal{F}(\mathbf{s}, \mathcal{Q}_{|\mathbf{s}|}(h))$
    (GP eq. F.3). -/
theorem shuffleHash_eq {α : Type} (s : List α) (h : ByteArray) :
    JAM.Shuffle.shuffleHash s h = JAM.Shuffle.shuffle s (JAM.Shuffle.seqFromHash s.length h) :=
  rfl

end Spec.Shuffle
