import Refines.JamBlock.Encode
import Refines.JamStatistics
import Bridge.JamBlockError
import Bridge.JamBlockState
import Bridge.JamBlockType
import Spec.BlockImport

/-! # Stage 1: `header_stage` is jam-lean's `headerStage`

$\mathbf{H}_P$ (the parent is the last retained header's hash), $\mathbf{H}_R$ (the prior state
root is $\mathcal{M}_\sigma(\sigma)$), $\mathbf{H}_X$ (the extrinsic hash). The Rust stage takes
$\mathcal{M}_\sigma(\sigma)$ and $\mathbf{H}_X$'s value as `root` and `xh`. The theorem assumes they
are jam-lean's (`hroot`, `hxh`), and the state-root and extrinsic-hash theorems discharge that. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamBlock.StageHeader

open jam_block Bridge Bridge.JamCollections Bridge.Block

/-- **Stage 1.** -/
theorem header_stage_spec {H : Type} (inst : jam_hash.Blake2b256 H) (hB : HashRefines inst.hash256)
    (chain : JAM.Chain) (ancestors : Slice jam_codec.Header)
    (hanc : chain.ancestors = ancestors.val.map header)
    (hfit : ∀ g ∈ ancestors.val, (header g).encode.length ≤ Usize.max)
    (root xh : Std.Array U8 32#usize) (s : state.State) (b : jam_codec.Block)
    (hroot : hashList root = (stateOf s).root) (hxh : hashList xh = (blockOf b).extrinsic.hash) :
    import.header_stage inst ancestors root xh b.header ⦃ r =>
      Lifts (fun _ => ()) r (Spec.BlockImport.headerStage chain (stateOf s) (blockOf b)) ⦄ := by
  unfold import.header_stage Spec.BlockImport.headerStage
  have hpr : (blockOf b).header.priorStateRoot.toList = hashList b.header.prior_state_root := rfl
  have hx : (blockOf b).header.extrinsicHash.toList = hashList b.header.extrinsic_hash := rfl
  have hp : (blockOf b).header.parent.toList = hashList b.header.parent := rfl
  rw [hpr, hx, hp, ← hroot, ← hxh, hanc]
  step with core.slice.Slice.is_empty_spec ancestors as ⟨e, he⟩
  split
  · rename_i hemp
    have hnil : ancestors.val = [] := List.length_eq_zero_iff.mp (by simpa [hemp] using he)
    rw [hnil]
    step with Refines.JamStatistics.hash_eq_spec as ⟨b1, hb1⟩
    split
    · step with Refines.JamStatistics.hash_eq_spec as ⟨b2, hb2⟩
      split <;> (simp_all [Lifts, Spec.BlockImport.hdr, blockErrorOf, headerMsg]; rfl)
    · (simp_all [Lifts, Spec.BlockImport.hdr, blockErrorOf, headerMsg]; rfl)
  · rename_i hne
    have hl : 0 < ancestors.val.length := by
      have h0 : ¬ ancestors.length = 0 := by rw [← he]; exact hne
      have : ancestors.length = ancestors.val.length := rfl
      omega
    step as ⟨i1, hi1⟩
    step as ⟨h1, hh1⟩
    step with Refines.JamBlock.header_hash_spec inst hB h1
      (hfit h1 (by rw [hh1]; exact List.getElem_mem (by scalar_tac))) as ⟨p, hp1⟩
    have hlast : (ancestors.val.map header).getLast? = some (header h1) := by
      rw [List.getLast?_map, List.getLast?_eq_getElem?, hh1]
      simp [hi1]
      exact ⟨_, List.getElem?_eq_getElem (by omega), rfl⟩
    rw [hlast]
    step with Refines.JamStatistics.hash_eq_spec as ⟨b1, hb1⟩
    have hpe : (header h1).hash = hashList p := by rw [← hp1, hashList_eq_octets32]
    split
    · step with Refines.JamStatistics.hash_eq_spec as ⟨b2, hb2⟩
      split
      · step with Refines.JamStatistics.hash_eq_spec as ⟨b3, hb3⟩
        split <;> (simp_all [Lifts, Spec.BlockImport.hdr, blockErrorOf, headerMsg]; rfl)
      · (simp_all [Lifts, Spec.BlockImport.hdr, blockErrorOf, headerMsg]; rfl)
    · (simp_all [Lifts, Spec.BlockImport.hdr, blockErrorOf, headerMsg]; rfl)

end Refines.JamBlock.StageHeader
