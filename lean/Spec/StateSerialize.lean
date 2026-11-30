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

/-- `keyOfServiceHash` reads only the first 27 octets of its hash. -/
theorem keyOfServiceHash_take (s : Nat) (a : List UInt8) :
    Trie.keyOfServiceHash s (a.take 27) = Trie.keyOfServiceHash s a := by
  simp only [Trie.keyOfServiceHash, List.getD_eq_getElem?_getD, List.getElem?_take]
  simp [List.drop_take, List.take_take]

/-- A preimage key's hash part is the account state-key hash $\mathcal{H}(m)_{\dots 27}$. -/
theorem keyOfServiceData_stateKeyHash (s : Nat) (m : List UInt8) :
    Trie.keyOfServiceData s m = Trie.keyOfServiceHash s (ServiceAccount.stateKeyHash m) := by
  rw [keyOfServiceData_eq, ServiceAccount.stateKeyHash, keyOfServiceHash_take]

theorem seq_map_comp {α β : Type} (e : β → List UInt8) (f : α → β) (xs : List α) :
    Codec.seq e (xs.map f) = Codec.seq (fun x => e (f x)) xs := by
  simp [Codec.seq]; rfl

theorem seq_append {α : Type} (e : α → List UInt8) (xs ys : List α) :
    Codec.seq e (xs ++ ys) = Codec.seq e xs ++ Codec.seq e ys := by
  simp [Codec.seq]

theorem opt_none {α : Type} (e : α → List UInt8) : Codec.opt e none = [0] := rfl
theorem opt_some {α : Type} (e : α → List UInt8) (x : α) : Codec.opt e (some x) = 1 :: e x := rfl

theorem privileges_eq (s : State) : Serialize.privileges s =
    Codec.fixed 4 s.manager ++ Codec.seq (Codec.fixed 4) s.assigners ++ Codec.fixed 4 s.delegator ++
      Codec.fixed 4 s.registrar ++
      Codec.varSeq (fun (k, g) => Codec.fixed 4 k ++ Codec.fixed 8 g) s.alwaysAcc.toList := rfl

theorem valRecord_eq (r : ValidatorRecord) : Serialize.valRecord r =
    Codec.nat r.blocks ++ Codec.nat r.tickets ++ Codec.nat r.preimages ++ Codec.nat r.preimagesSize ++
      Codec.nat r.guarantees ++ Codec.nat r.assurances := by
  simp [Serialize.valRecord, List.append_assoc]

theorem coreRecord_eq (r : CoreRecord) : Serialize.coreRecord r =
    Codec.nat r.daLoad ++ Codec.nat r.popularity ++ Codec.nat r.imports ++ Codec.nat r.xtCount ++
      Codec.nat r.xtSize ++ Codec.nat r.exports ++ Codec.nat r.bundleLen ++ Codec.nat r.gasUsed := by
  simp [Serialize.coreRecord, List.append_assoc]

theorem recent_eq (r : Recent) : Serialize.recent r =
    Codec.varSeq (fun (b : RecentBlock) => b.headerHash ++ b.accRoot ++ b.stateRoot ++ Codec.fixed 4 b.slot ++
      Codec.varHashDict b.reported) r.history ++ MMR.encode r.belt := rfl

theorem disputes_eq (d : DisputesState) : Serialize.disputes d =
    Serialize.hashSet d.good ++ Serialize.hashSet d.bad ++ Serialize.hashSet d.wonky ++
      Serialize.hashSet d.offenders := rfl

theorem stats_eq (s : State) : Serialize.stats s =
    Codec.varSeq Serialize.valRecord s.valStats ++ Codec.varSeq Serialize.valRecord s.valStatsLast ++
      Codec.seq Serialize.coreRecord s.coreStats ++
      Codec.varSeq (fun (k, r) => Codec.fixed 4 k ++ Serialize.serviceRecord r) s.serviceStats.toList := rfl

theorem account_eq (s : Nat) (a : ServiceAccount) : Serialize.account s a =
    (Trie.keyOfService 255 s, Serialize.accountInfo a) ::
      ((a.entries.toList.map fun (k, v) => (Trie.keyOfServiceHash s k, v)) ++
      (a.preimages.toList.map fun (h, p) => (Trie.keyOfServiceData s (Codec.fixed 4 (2 ^ 32 - 2) ++ h), p))) := rfl

theorem ready_eq (ω : List (List ReadyEntry)) :
    Serialize.ready ω = Codec.seq (Codec.varSeq fun (r, d) => r.encode ++ Serialize.hashSet d) ω := rfl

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
