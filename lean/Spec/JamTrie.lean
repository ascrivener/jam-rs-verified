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

/-- $\zerohash$: 32 zero octets. -/
theorem zeroHash_eq : JAM.zeroHash = List.replicate 32 0 := rfl

/-- The hash of a node is Blake2b-256 of its octets. -/
theorem hashNode_eq (n : List UInt8) :
    JAM.Trie.hashNode n = (JAM.Blake2b.hash256 ⟨n.toArray⟩).toList := rfl

/-- $M$ of no entries is $\zerohash$. -/
theorem merkle_nil (fuel depth : Nat) : JAM.Trie.merkle fuel depth [] = JAM.zeroHash := by
  cases fuel <;> rfl

/-- $M$ of one entry is the hash of its leaf. -/
theorem merkle_single (fuel depth : Nat) (k v : List UInt8) :
    JAM.Trie.merkle fuel depth [(k, v)] = JAM.Trie.hashNode (JAM.Trie.leaf k v) := by
  cases fuel <;> rfl

/-- Out of fuel on two or more entries, $M$ gives $\zerohash$. -/
theorem merkle_zero (depth : Nat) (d : List (List UInt8 × List UInt8)) (h : 2 ≤ d.length) :
    JAM.Trie.merkle 0 depth d = JAM.zeroHash := by
  match d, h with
  | _ :: _ :: _, _ => rfl

/-- On two or more entries, $M$ splits them by bit `depth` and hashes the branch node over the
    two halves. -/
theorem merkle_succ (fuel depth : Nat) (d : List (List UInt8 × List UInt8)) (h : 2 ≤ d.length) :
    JAM.Trie.merkle (fuel + 1) depth d =
      JAM.Trie.hashNode (JAM.Trie.branch
        (JAM.Trie.merkle fuel (depth + 1) (d.filter fun e => !JAM.Trie.bit e.1 depth))
        (JAM.Trie.merkle fuel (depth + 1) (d.filter fun e => JAM.Trie.bit e.1 depth))) := by
  match d, h with
  | _ :: _ :: _, _ => rfl

/-- $M(d)$ is `merkle` with fuel 248 from depth 0 over the dictionary's entries in key order. -/
theorem root_eq (d : JAM.OctetDict) : JAM.Trie.root d = JAM.Trie.merkle 248 0 d.toList := rfl

/-! ## Key order (Std's lexicographic `compare` on octet lists, not jam-lean) -/

theorem compare_nil_nil : compare ([] : List UInt8) [] = .eq := List.compareLex_nil_nil

theorem compare_cons_cons (x y : UInt8) (xs ys : List UInt8) :
    compare (x :: xs) (y :: ys) = (compare x y).then (compare xs ys) := List.compareLex_cons_cons

end Spec.Trie
