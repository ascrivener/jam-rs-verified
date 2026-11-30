import JAM.State

/-! # Characterisation of jam-lean's state serialization $T(\sigma)$ (`JAM.State.serialize`)

The only facts about `JAM/State.lean` and the state keys of `JAM/Trie.lean` that
`lean/Refines/JamBlock/Serialize.lean` uses. -/

namespace Spec.StateSerialize

open JAM

theorem n4_eq (s : Nat) : Trie.n4 s =
    [UInt8.ofNat (s % 256), UInt8.ofNat (s / 256 % 256), UInt8.ofNat (s / 256 / 256 % 256),
     UInt8.ofNat (s / 256 / 256 / 256 % 256)] := rfl

theorem keyOfIndex_eq (i : Nat) : Trie.keyOfIndex i = UInt8.ofNat i :: List.replicate 30 0 := rfl

theorem keyOfService_eq (i s : Nat) : Trie.keyOfService i s =
    [UInt8.ofNat i, UInt8.ofNat (s % 256), 0, UInt8.ofNat (s / 256 % 256), 0,
      UInt8.ofNat (s / 256 / 256 % 256), 0, UInt8.ofNat (s / 256 / 256 / 256 % 256)] ++
      List.replicate 23 0 := rfl

theorem keyOfServiceHash_eq (s : Nat) (a : List UInt8) (ha : 4 ≤ a.length) : Trie.keyOfServiceHash s a =
    [UInt8.ofNat (s % 256), a[0], UInt8.ofNat (s / 256 % 256), a[1],
      UInt8.ofNat (s / 256 / 256 % 256), a[2], UInt8.ofNat (s / 256 / 256 / 256 % 256), a[3]] ++
      (a.drop 4).take 23 := by
  rw [Trie.keyOfServiceHash_eq s a ha]; rfl

theorem keyOfServiceData_eq (s : Nat) (h : List UInt8) :
    Trie.keyOfServiceData s h = Trie.keyOfServiceHash s (Blake2b.hash256 ⟨h.toArray⟩).toList := rfl

theorem keys_eq (k : List ValidatorKey) : Serialize.keys k = Codec.varSeq id k := rfl
theorem hashSet_eq (s : OctetSet) : Serialize.hashSet s = Codec.varSeq id s.toList := rfl
theorem avail_eq (ρ : AvailAssignments) : Serialize.avail ρ =
    Codec.seq (Codec.opt fun (a : AvailAssignment) => a.guarantee.encode ++ Codec.fixed 4 a.time) ρ := rfl
theorem accumulated_eq (ξ : List OctetSet) : Serialize.accumulated ξ = Codec.seq Serialize.hashSet ξ := rfl
theorem lastAccOut_eq (θ : List (Nat × List UInt8)) :
    Serialize.lastAccOut θ = Codec.varSeq (fun (s, h) => Codec.fixed 4 s ++ h) θ := rfl
theorem accountInfo_eq (a : ServiceAccount) : Serialize.accountInfo a =
    Codec.nat 0 ++ a.codeHash ++ Codec.fixed 4 a.supervisor ++ Codec.fixed 4 a.supervisorCreated ++
      Codec.fixed 8 a.balance ++ Codec.fixed 8 a.supervisorBalance ++ Codec.fixed 8 a.minAccGas ++
      Codec.fixed 8 a.minMemoGas ++ Codec.fixed 8 a.octets ++ Codec.fixed 8 a.gratis ++
      Codec.fixed 4 a.items ++ Codec.fixed 4 a.created ++ Codec.fixed 4 a.lastAcc ++
      Codec.fixed 4 a.parent := by
  simp [Serialize.accountInfo, List.append_assoc]

end Spec.StateSerialize
