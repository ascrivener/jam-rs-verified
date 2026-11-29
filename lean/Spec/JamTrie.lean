import JAM.Trie

/-! # Characterisations of jam-lean's state Merklization (GP v0.8.1 Appendix D)

The refinement proofs in `Refines/JamTrie.lean` use only the lemmas here, never jam-lean's
definitions directly. Each lemma is a paper-level statement of what the function computes. -/

namespace Spec.Trie

/-- $B(l, r)$: the first octet of $l$ with its top bit cleared, the rest of $l$, then $r$. -/
theorem branch_cons (b : UInt8) (rest r : List UInt8) :
    JAM.Trie.branch (b :: rest) r = (b &&& 0x7f) :: rest ++ r := rfl

/-- $L(k, v)$ for $|v| \le 32$: $0x80 + |v|$, $k$, then $v$ zero-padded to 32 octets. -/
theorem leaf_of_le (k v : List UInt8) (h : v.length ≤ 32) :
    JAM.Trie.leaf k v =
      UInt8.ofNat (0x80 + v.length) :: k ++ v ++ List.replicate (32 - v.length) 0 := by
  simp [JAM.Trie.leaf, h]

/-- $L(k, v)$ for $|v| > 32$: $0xc0$, $k$, then $\mathcal{H}(v)$ (Blake2b-256). -/
theorem leaf_of_gt (k v : List UInt8) (h : 32 < v.length) :
    JAM.Trie.leaf k v = 0xc0 :: k ++ (JAM.Blake2b.hash256 ⟨v.toArray⟩).toList := by
  simp [JAM.Trie.leaf, Nat.not_le.mpr h]

/-- Bit $i$ of $k$: bit $7 - (i \bmod 8)$ of octet $\lfloor i/8 \rfloor$, and 0 past the end. -/
theorem bit_of_lt (k : List UInt8) (i : Nat) (h : i / 8 < k.length) :
    JAM.Trie.bit k i = k[i / 8].toNat.testBit (7 - i % 8) := by
  simp [JAM.Trie.bit, List.getD_eq_getElem?_getD, h]

theorem bit_of_ge (k : List UInt8) (i : Nat) (h : k.length ≤ i / 8) :
    JAM.Trie.bit k i = false := by
  simp [JAM.Trie.bit, List.getD_eq_getElem?_getD, h]

end Spec.Trie
