import JAM.History

/-! # StateInv S3: the accumulation-output belt grows by at most one peak per block

`MMR.append` (GP eq. `mmrappend`) adds at most one peak (`mmr_append_length`). With τ′ > τ on every
accepted block, `|β_B| ≤ τ + 1` is inductive (`beltBound_step`); it gives the history stage's `hbelt`
(`|β_B| < usize::MAX`). jam-lean side only. -/

namespace Spec.StateInv

open JAM

theorem mmr_place_length (H : ByteArray → ByteArray) (r : MMR) (l : List UInt8) (n : Nat) :
    (MMR.place H r l n).length ≤ r.length + 1 := by
  unfold MMR.place
  split
  · rename_i hn
    split
    · simp
    · rename_i p _
      have := mmr_place_length H (r.set n none) (H ⟨(p ++ l).toArray⟩).toList (n + 1)
      simpa using this
  · simp
termination_by r.length - n
decreasing_by simp only [List.length_set]; omega

/-- **`MMR.append` adds at most one peak.** -/
theorem mmr_append_length (H : ByteArray → ByteArray) (r : MMR) (l : List UInt8) :
    (MMR.append H r l).length ≤ r.length + 1 :=
  mmr_place_length H r l 0

/-- **S3**: $|\beta_B| \le \tau + 1$. -/
def BeltBound (belt : MMR) (tau : Nat) : Prop := belt.length ≤ tau + 1

/-- The recent-history transition's belt is the prior belt with the block's root appended. -/
theorem recentHistoryOf_belt (params : Params) (dagger : List RecentBlock) (beltPre : MMR)
    (i : HistoryInput) :
    (recentHistoryOf params dagger beltPre i).belt = MMR.append Keccak.keccak256 beltPre i.accRoot := rfl

/-- **S3 is kept** by one block whose slot exceeds the prior one. -/
theorem beltBound_step (params : Params) (dagger : List RecentBlock) (beltPre : MMR) (i : HistoryInput)
    (tau : Nat) (h : BeltBound beltPre tau) (hslot : tau < i.slot) :
    BeltBound (recentHistoryOf params dagger beltPre i).belt i.slot := by
  unfold BeltBound at *
  rw [recentHistoryOf_belt]
  have := mmr_append_length Keccak.keccak256 beltPre i.accRoot
  omega

end Spec.StateInv
