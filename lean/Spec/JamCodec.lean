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

end Spec.Codec
