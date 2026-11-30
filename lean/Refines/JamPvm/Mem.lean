import Bridge.JamPvm.Mem
import Refines.JamPvm.Memory
import Spec.JamPvm.Init

/-! # The memory-access trait (`crates/jam-pvm/src/mem.rs`)

* `memory_memOK`: the page memory meets the trait's contract through `memRel`, from the existing
  `read_spec`, `write_spec`, `readable_spec`, `writable_spec` and `set_page_spec`.
* `read_n_spec`, `mem_write_n_spec`: the generic helpers are jam-lean's `readN` and `writeN` for every
  instance meeting `MemOK`, proved once.

The proofs use jam-lean only through `Spec/JamPvm/Memory.lean`. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamPvm

open jam_pvm Bridge Bridge.Pvm

/-- The page memory meets the `Mem` contract, through `memRel`. -/
theorem memory_memOK : MemOK memory.Memory.Insts.Jam_pvmMemMem memRel := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro m μ a ⟨hinv, rfl⟩; exact read_spec m a hinv
  · rintro m μ a ⟨hinv, rfl⟩; exact readable_spec m a hinv
  · rintro m μ a ⟨hinv, rfl⟩; exact writable_spec m a hinv
  · rintro m μ a v ⟨hinv, rfl⟩; exact write_spec m a v hinv
  · rintro m μ a p ⟨hinv, rfl⟩; exact set_page_spec m a p hinv

theorem mem_read_n_loop_spec {M : Type} (inst : mem.Mem M) (R : M → PVM.Memory → Prop)
    (hok : MemOK inst R) (m : M) (μ : PVM.Memory) (hR : R m μ) (a : U32) (n : Usize)
    (out : alloc.vec.Vec U8) (k : Usize) (hk : k.val ≤ n.val)
    (hfit : out.length + (n.val - k.val) ≤ Usize.max) :
    mem.read_n_loop inst m a n out k ⦃ out' => out'.val.map byte = out.val.map byte ++
      (List.range' k.val (n.val - k.val)).map fun j => μ.read (a.val + j) ⦄ := by
  unfold mem.read_n_loop
  split
  · step*
    step with hok.1 m μ i1 hR as ⟨i2, hi2⟩
    step with alloc.vec.Vec.push_spec out i2 (by scalar_tac) as ⟨out1, out1_post⟩
    step as ⟨k1, k1_post⟩
    step with mem_read_n_loop_spec inst R hok m μ hR a n out1 k1 (by scalar_tac) (by scalar_tac)
      as ⟨r, hr⟩
    rw [hr, out1_post]
    have hrange : List.range' k.val (n.val - k.val) = k.val :: List.range' k1.val (n.val - k1.val) := by
      rw [show n.val - k.val = (n.val - k1.val) + 1 by scalar_tac, List.range'_succ, k1_post]
    have hrd : byte i2 = μ.read (a.val + k.val) := by
      rw [hi2, i1_post, i_post, addr_val, ← Spec.Pvm.read_mod, Nat.mod_mod, Spec.Pvm.read_mod]
    simp [hrange, hrd]
  · simp only [WP.spec_ok]
    have : n.val - k.val = 0 := by scalar_tac
    simp [this]
termination_by n.val - k.val
decreasing_by scalar_decr_tac

/-- $\mu^\circlearrowleft_{a \dots + n}$, appended to `out`, for any memory meeting `MemOK`. -/
theorem mem_read_n_spec {M : Type} (inst : mem.Mem M) (R : M → PVM.Memory → Prop)
    (hok : MemOK inst R) (m : M) (μ : PVM.Memory) (hR : R m μ) (a : U32) (n : Usize)
    (out : alloc.vec.Vec U8) (hfit : out.length + n.val ≤ Usize.max) :
    mem.read_n inst m a n out ⦃ out' => out'.val.map byte = out.val.map byte ++ μ.readN a.val n.val ⦄ := by
  unfold mem.read_n
  step with mem_read_n_loop_spec inst R hok m μ hR a n out 0#usize (by simp) (by simpa using hfit)
    as ⟨r, hr⟩
  rw [hr, Spec.Pvm.readN_eq, List.range_eq_range']
  simp

theorem mem_write_n_loop_spec {M : Type} (inst : mem.Mem M) (R : M → PVM.Memory → Prop)
    (hok : MemOK inst R) (m : M) (a : U32) (bs : Slice U8) (k : Usize) (μ0 : PVM.Memory)
    (hk : k.val ≤ bs.val.length) (hR : R m (μ0.writeN a.val ((sbytes bs).take k.val))) :
    mem.write_n_loop inst m a bs k ⦃ m' => R m' (μ0.writeN a.val (sbytes bs)) ⦄ := by
  unfold mem.write_n_loop
  dsimp only
  split
  · step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step with hok.2.2.2.1 m _ i2 i3 hR as ⟨m1, hm1⟩
    step as ⟨k1, hk1⟩
    apply mem_write_n_loop_spec inst R hok m1 a bs k1 μ0 (by scalar_tac)
    have hkl : k.val < (sbytes bs).length := by simp; scalar_tac
    rw [hk1, List.take_succ_eq_append_getElem hkl, Spec.Pvm.writeN_append,
      Spec.Pvm.writeN_cons, Spec.Pvm.writeN_nil, List.length_take, Nat.min_eq_left (by omega)]
    have hi2v : i2.val = (a.val + k.val) % 2 ^ 32 := by rw [hi2, hi1]; exact addr_val a k
    rw [hi2v, Spec.Pvm.write_mod] at hm1
    convert hm1 using 2
    simp [byte, sbytes, hi3]
  · have : k.val = bs.val.length := by scalar_tac
    simp only [WP.spec_ok]
    rw [this, List.take_of_length_le (by simp)] at hR
    exact hR
termination_by bs.val.length - k.val
decreasing_by scalar_decr_tac

/-- $\mu'^\circlearrowleft_{a \dots + |bs|} = bs$, for any memory meeting `MemOK`. -/
theorem mem_write_n_spec {M : Type} (inst : mem.Mem M) (R : M → PVM.Memory → Prop)
    (hok : MemOK inst R) (m : M) (μ : PVM.Memory) (hR : R m μ) (a : U32) (bs : Slice U8) :
    mem.write_n inst m a bs ⦃ m' => R m' (μ.writeN a.val (sbytes bs)) ⦄ :=
  mem_write_n_loop_spec inst R hok m a bs 0#usize μ (by simp) (by simpa [Spec.Pvm.writeN_nil] using hR)

theorem mem_set_pages_loop_spec {M : Type} (inst : mem.Mem M) (R : M → PVM.Memory → Prop)
    (hok : MemOK inst R) (m : M) (first count : U32) (acc : memory.Perm) (k : U32)
    (μ0 : PVM.Memory) (hk : k.val ≤ count.val) (hfc : first.val + count.val ≤ 2 ^ 20)
    (hR : R m (μ0.setPages first.val k.val (permOf acc))) :
    mem.set_pages_loop inst m first count acc k ⦃ m' =>
      R m' (μ0.setPages first.val count.val (permOf acc)) ⦄ := by
  unfold mem.set_pages_loop
  split
  · step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    · simp only [memory.PAGE_SIZE]; scalar_tac
    step with hok.2.2.2.2 m _ i1 acc hR as ⟨m1, hm1⟩
    step as ⟨k1, hk1⟩
    apply mem_set_pages_loop_spec inst R hok m1 first count acc k1 μ0 (by scalar_tac) hfc
    have hpage : i1.val / 4096 = first.val + k.val := by
      simp only [memory.PAGE_SIZE] at hi1; rw [hi1, hi]; simp
    rw [hk1, Spec.Pvm.setPages_succ_one μ0 first.val k.val, ← hpage]
    exact hm1
  · have : k.val = count.val := by scalar_tac
    simp only [WP.spec_ok]
    rw [← this]; exact hR
termination_by count.val - k.val
decreasing_by scalar_decr_tac

/-- Setting the modes of pages `first, …, first + count − 1`, for any memory meeting `MemOK`. -/
theorem mem_set_pages_spec {M : Type} (inst : mem.Mem M) (R : M → PVM.Memory → Prop)
    (hok : MemOK inst R) (m : M) (μ : PVM.Memory) (hR : R m μ) (first count : U32)
    (acc : memory.Perm) (hfc : first.val + count.val ≤ 2 ^ 20) :
    mem.set_pages inst m first count acc ⦃ m' => R m' (μ.setPages first.val count.val (permOf acc)) ⦄ :=
  mem_set_pages_loop_spec inst R hok m first count acc 0#u32 μ (by simp) hfc
    (by simpa [Spec.Pvm.setPages_zero] using hR)

end Refines.JamPvm
