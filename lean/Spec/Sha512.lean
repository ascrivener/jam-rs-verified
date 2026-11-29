import JAM.Sha512

/-! # Characterisation of jam-lean's SHA-512 (`JAM.Sha512.hash`)

Only its output length is used: the hash parameter `Bridge.Sha512Refines` is witnessed by a model
that returns jam-lean's hash as a 64-octet array. -/

namespace Spec.Sha512

theorem flatMap_length_const {α β : Type} (l : List α) (f : α → List β) (n : Nat)
    (h : ∀ x, (f x).length = n) : (l.flatMap f).length = n * l.length := by
  induction l with
  | nil => simp
  | cons x l ih => simp [List.flatMap_cons, h, ih, Nat.mul_succ, Nat.add_comm]

/-- SHA-512 digests are 64 octets. -/
theorem hash_length (msg : List UInt8) : (JAM.Sha512.hash msg).length = 64 := by
  unfold JAM.Sha512.hash
  simp only [Id.run]
  generalize (forIn' (m := Id) (ρ := Std.Legacy.Range) (α := Nat) _ _ _ : Id (Vector UInt64 8)) = h
  show (List.flatMap _ (Vector.toList h)).length = 64
  rw [flatMap_length_const _ _ 8 (by intro x; simp)]
  simp

end Spec.Sha512
