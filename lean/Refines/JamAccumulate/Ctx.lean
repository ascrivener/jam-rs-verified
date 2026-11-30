import Generated.JamAccumulate.Funs
import Refines.JamCollections

/-! # The accumulation context: cloning

`checkpoint` ($y' \equiv x$) clones the regular dimension. Every `Clone` on the way returns its
argument unchanged (`Refines.JamCollections.CloneId`), so the clone is $x$ itself. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamAccumulate

open jam_accumulate Refines.JamCollections

theorem cloneId_account : CloneId jam_account.ServiceAccount.Insts.CoreCloneClone := by
  intro a
  simp only [jam_account.ServiceAccount.Insts.CoreCloneClone,
    jam_account.ServiceAccount.Insts.CoreCloneClone.clone]
  have h1 := cloneId_sortedMap jam_account.Key27.Insts.Jam_collectionsKey (cloneId_vec cloneId_u8) a.entries
  have h2 := cloneId_sortedMap jam_collections.ArrayU832.Insts.Jam_collectionsKey
    (cloneId_vec cloneId_u8) a.preimages
  simp only [jam_collections.SortedMap.Insts.CoreCloneClone] at h1 h2
  rw [h1, h2]; simp

theorem cloneId_transfer : CloneId jam_work.DeferredTransfer.Insts.CoreCloneClone := by
  intro t
  simp only [jam_work.DeferredTransfer.Insts.CoreCloneClone,
    jam_work.DeferredTransfer.Insts.CoreCloneClone.clone]
  have := cloneId_vec cloneId_u8 t.memo
  simp only [core.clone.CloneallocvecVec] at this
  rw [this]; simp

theorem cloneId_partialState : CloneId ctx.PartialState.Insts.CoreCloneClone := by
  intro s
  simp only [ctx.PartialState.Insts.CoreCloneClone, ctx.PartialState.Insts.CoreCloneClone.clone]
  have h1 := cloneId_sortedMap jam_collections.U32.Insts.Jam_collectionsKey cloneId_account s.accounts
  have h2 := cloneId_vec (cloneId_array (n := 336#usize) cloneId_u8) s.staging
  have h3 := cloneId_vec (cloneId_vec (cloneId_array (n := 32#usize) cloneId_u8)) s.auth_queue
  have h4 := cloneId_vec cloneId_u32 s.assigners
  have h5 := cloneId_sortedMap jam_collections.U32.Insts.Jam_collectionsKey cloneId_u64 s.always_acc
  simp only [core.clone.CloneallocvecVec] at h2 h3 h4
  simp only [jam_collections.SortedMap.Insts.CoreCloneClone] at h1 h5
  rw [h1, h2, h3, h4, h5]; simp

theorem cloneId_provision : CloneId ctx.Provision.Insts.CoreCloneClone := by
  intro p
  simp only [ctx.Provision.Insts.CoreCloneClone, ctx.Provision.Insts.CoreCloneClone.clone]
  have := cloneId_vec cloneId_u8 p.blob
  simp only [core.clone.CloneallocvecVec] at this
  rw [this]; simp

theorem cloneId_implications : CloneId ctx.Implications.Insts.CoreCloneClone := by
  intro x
  simp only [ctx.Implications.Insts.CoreCloneClone, ctx.Implications.Insts.CoreCloneClone.clone]
  have h1 := cloneId_partialState x.state
  have h2 := cloneId_vec cloneId_transfer x.xfers
  have h3 := cloneId_vec cloneId_provision x.provisions
  have h4 := cloneId_sortedSet_u32 x.modified
  simp only [core.clone.CloneallocvecVec] at h2 h3
  simp only [ctx.PartialState.Insts.CoreCloneClone] at h1
  simp only [jam_collections.SortedSet.Insts.CoreCloneClone] at h4
  rw [h1, h2, h3, h4]; simp

end Refines.JamAccumulate
