import Generated.JamBlock.Funs
import Refines.JamStatistics
import Refines.JamSafrole.Basic
import Bridge.JamBlockState

/-! # Specs of `import_block_with`'s helpers (`crates/jam-block/src/import.rs`)

The copies (`copy_hashes`, `clone_recents`), the validator Ed25519 keys (`eds`) and the header-mark
comparisons (`hashes_eq` for $\mathbf{H}_O$), each stated as the jam-lean expression
`JAM.importBlockWith` computes in its place. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamBlock.Import

open jam_block Bridge Bridge.JamSafrole

/-- A 32-octet hash, as Aeneas translates `[u8; 32]`. -/
abbrev Hash32 := Std.Array U8 32#usize

theorem eds_loop_spec (k : Slice (Std.Array U8 336#usize)) (out : alloc.vec.Vec (Std.Array U8 32#usize))
    (i : Usize) (hi : i.val ≤ k.val.length) (hout : out.val.length = i.val) :
    import.eds_loop k out i ⦃ r => r.val.map alist =
      out.val.map alist ++ ((k.val.drop i.val).map alist).map JAM.ValidatorKey.ed ∧
      r.val.length = k.val.length ⦄ := by
  unfold import.eds_loop
  dsimp only
  split
  · rename_i hlt
    step as ⟨a, ha⟩
    step as ⟨e, he⟩
    step as ⟨out1, hout1⟩
    step as ⟨i2, hi2⟩
    step with eds_loop_spec k out1 i2 (by scalar_tac) (by simp [hout1]; scalar_tac) as ⟨r, hr, hl⟩
    refine ⟨?_, hl⟩
    rw [hr, hout1, hi2, List.drop_eq_getElem_cons (i := i.val) (by scalar_tac)]
    simp [← ha, he]
  · simp only [WP.spec_ok]
    rw [List.drop_eq_nil_of_le (by scalar_tac)]; simp; scalar_tac
termination_by k.val.length - i.val
decreasing_by scalar_decr_tac

/-- `eds k` = $[k_e \mid k \leftarrow \mathbf{k}]$ (jam-lean's `k.map ValidatorKey.ed`). -/
@[step] theorem eds_spec (k : Slice (Std.Array U8 336#usize)) :
    import.eds k ⦃ r => r.val.map alist = (k.val.map alist).map JAM.ValidatorKey.ed ⦄ := by
  unfold import.eds
  step with eds_loop_spec k (alloc.vec.Vec.new _) 0#usize (by simp) (by simp) as ⟨r, hr, _⟩
  simpa using hr

theorem copy_hashes_loop_spec (hs : Slice Hash32) (out : alloc.vec.Vec Hash32) (i : Usize) (hi : i.val ≤ hs.val.length) (hout : out.val.length = i.val) :
    import.copy_hashes_loop hs out i ⦃ r => r.val = out.val ++ hs.val.drop i.val ⦄ := by
  unfold import.copy_hashes_loop
  dsimp only
  split
  · step as ⟨a, ha⟩
    have hcap : out.length < Usize.max := by have := hs.property; scalar_tac
    step as ⟨out1, hout1⟩
    step as ⟨i2, hi2⟩
    step with copy_hashes_loop_spec hs out1 i2 (by scalar_tac) (by simp [hout1, hout, hi2]) as ⟨r, hr⟩
    rw [hr, hout1, hi2, List.drop_eq_getElem_cons (i := i.val) (by scalar_tac)]
    simp [← ha]
  · simp only [WP.spec_ok]
    have : hs.val.length ≤ i.val := by scalar_tac
    simp [List.drop_eq_nil_of_le this]
termination_by hs.val.length - i.val
decreasing_by scalar_decr_tac

/-- `copy_hashes hs` is a copy of `hs`. -/
@[step] theorem copy_hashes_spec (hs : Slice (Std.Array U8 32#usize)) :
    import.copy_hashes hs ⦃ r => r.val = hs.val ⦄ := by
  unfold import.copy_hashes
  step with copy_hashes_loop_spec hs (alloc.vec.Vec.new _) 0#usize (by simp) (by simp) as ⟨r, hr⟩
  simpa using hr

theorem hashes_eq_loop_spec (a b : Slice (Std.Array U8 32#usize)) (i : Usize)
    (hl : a.val.length = b.val.length) (hi : i.val ≤ a.val.length)
    (hpre : (a.val.take i.val).map hashList = (b.val.take i.val).map hashList) :
    import.hashes_eq_loop a b i ⦃ r => r = (a.val.map hashList == b.val.map hashList) ⦄ := by
  unfold import.hashes_eq_loop
  dsimp only
  split
  · rename_i hlt
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    step with Refines.JamStatistics.hash_eq_spec x y as ⟨c, hc⟩
    split
    · rename_i hct
      step as ⟨i2, hi2⟩
      apply hashes_eq_loop_spec a b i2 hl (by scalar_tac)
      rw [hi2, List.take_add_one, List.take_add_one, List.map_append, List.map_append, hpre]
      rw [hct, eq_comm, beq_iff_eq] at hc
      simp [List.getElem?_eq_getElem (show i.val < a.val.length by scalar_tac),
        List.getElem?_eq_getElem (show i.val < b.val.length by scalar_tac), ← hx, ← hy, hc]
    · rename_i hcf
      simp only [WP.spec_ok]
      simp only [Bool.not_eq_true] at hcf
      rw [hcf, eq_comm, beq_eq_false_iff_ne] at hc
      symm; rw [beq_eq_false_iff_ne]
      intro he
      apply hc
      have := congrArg (·[i.val]?) he
      simp only [List.getElem?_map, List.getElem?_eq_getElem (show i.val < a.val.length by scalar_tac),
        List.getElem?_eq_getElem (show i.val < b.val.length by scalar_tac), Option.map_some,
        Option.some.injEq] at this
      rw [hx, hy]; exact this
  · simp only [WP.spec_ok]
    have h1 : i.val = a.val.length := by scalar_tac
    rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at hpre
    simp [hpre]
termination_by a.val.length - i.val
decreasing_by scalar_decr_tac

/-- `hashes_eq a b` decides jam-lean's comparison of two hash sequences (as octet lists). -/
@[step] theorem hashes_eq_spec (a b : Slice (Std.Array U8 32#usize)) :
    import.hashes_eq a b ⦃ r => r = (a.val.map hashList == b.val.map hashList) ⦄ := by
  unfold import.hashes_eq
  dsimp only
  split
  · rename_i hne
    simp only [WP.spec_ok]
    symm; rw [beq_eq_false_iff_ne]
    intro he
    have := congrArg List.length he
    simp only [List.length_map] at this
    simp only [bne_iff_ne, ne_eq] at hne
    apply hne; scalar_tac
  · exact hashes_eq_loop_spec a b 0#usize (by scalar_tac) (by simp) (by simp)

end Refines.JamBlock.Import
