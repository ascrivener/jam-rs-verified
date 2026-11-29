import JAM.Merkle

/-! # Characterisations of jam-lean's binary Merkle trees (GP v0.8.1 Appendix E)

The refinement proofs in `Refines/JamMerkle.lean` use only the lemmas here, never jam-lean's
definitions directly. -/

namespace Spec.Merkle

open JAM.Merkle

/-- The prefix `$node` is the four octets of "node". -/
theorem nodePrefix_eq : nodePrefix = [110, 111, 100, 101] := by decide +kernel

/-- $N$ of no items is $\zerohash$, 32 zero octets. -/
theorem node_nil (H : ByteArray → ByteArray) (fuel : Nat) :
    node H fuel [] = List.replicate 32 0 := by
  cases fuel <;> rfl

/-- $N$ of one item is the item. -/
theorem node_single (H : ByteArray → ByteArray) (fuel : Nat) (x : List UInt8) :
    node H fuel [x] = x := by
  cases fuel <;> rfl

/-- Out of fuel on two or more items, $N$ gives $\zerohash$. -/
theorem node_zero (H : ByteArray → ByteArray) (v : List (List UInt8)) (h : 2 ≤ v.length) :
    node H 0 v = List.replicate 32 0 := by
  match v, h with
  | _ :: _ :: _, _ => rfl

/-- On two or more items, $N$ hashes `$node` with $N$ of the first $\lceil n/2 \rceil$ items and
    $N$ of the rest. -/
theorem node_succ (H : ByteArray → ByteArray) (fuel : Nat) (v : List (List UInt8))
    (h : 2 ≤ v.length) :
    node H (fuel + 1) v =
      (H ⟨(nodePrefix ++ node H fuel (v.take ((v.length + 1) / 2)) ++
        node H fuel (v.drop ((v.length + 1) / 2))).toArray⟩).toList := by
  match v, h with
  | _ :: _ :: _, _ => rfl

/-- $\mathcal{M}_B$ of one item is its hash. -/
theorem root_single (H : ByteArray → ByteArray) (x : List UInt8) :
    root H [x] = (H ⟨x.toArray⟩).toList := rfl

/-- $\mathcal{M}_B$ of any other number of items is $N$ with fuel the number of items. -/
theorem root_ne (H : ByteArray → ByteArray) (v : List (List UInt8)) (h : v.length ≠ 1) :
    root H v = node H v.length v := by
  match v, h with
  | [], _ => rfl
  | _ :: _ :: _, _ => rfl

end Spec.Merkle
