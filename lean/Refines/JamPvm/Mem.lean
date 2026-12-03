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

/-! ## Counting writable pages (`count_writable_pages`, `grow_heap`'s count) -/

/-- Counting over `n + 1` pages from `p`: page `p`, then `n` pages from `p + 1`. -/
theorem countP_range_succ (f : Nat → Bool) (n : Nat) :
    (List.range (n + 1)).countP f = (if f 0 then 1 else 0) + (List.range n).countP (fun k => f (k + 1)) := by
  rw [List.range_succ_eq_map, List.countP_cons, List.countP_map]
  simp only [Function.comp_def, Nat.succ_eq_add_one]
  split <;> omega

/-- Counting over `n + m` pages when the first `n` do not count: the last `m`. -/
theorem countP_range_skip (f : Nat → Bool) (n m : Nat) (h : ∀ k < n, f k = false) :
    (List.range (n + m)).countP f = (List.range m).countP (fun k => f (n + k)) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [show n + 1 + m = (n + m) + 1 by omega, countP_range_succ, h 0 (by omega)]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    rw [ih (fun k => f (k + 1)) (fun k hk => h (k + 1) (by omega))]
    congr 1; funext k; congr 1; omega

/-- A small `u64` (below $2^{20}$) cast to `usize` keeps its value. -/
theorem cast_usize_small (x : U64) (h : x.val < 2 ^ 20) : (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  have : 32 ≤ System.Platform.numBits := by cases System.Platform.numBits_eq <;> simp_all
  have : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by omega) this
  simp only [UScalarTy.numBits]
  omega

/-- The page memory's directory walk: `c` plus the W pages among $p, \dots, b - 1$, read from its
    permission table (`permAt`). An empty directory has no accessible page, so it is skipped whole. -/
theorem count_writable_pages_loop_spec (m : memory.Memory) (hinv : MemInv m) (b c p : U64)
    (hb : b.val ≤ 2 ^ 20) (hc : c.val + (b.val - p.val) < 2 ^ 64) :
    memory.Memory.count_writable_pages_loop m b c p ⦃ r =>
      r.val = c.val + (List.range (b.val - p.val)).countP fun k => permAt m (p.val + k) == some .write ⦄ := by
  unfold memory.Memory.count_writable_pages_loop
  have hD : (UScalar.cast UScalarTy.U64 memory.DIR_PAGES).val = 1024 := by simp [memory.DIR_PAGES]
  have hl := hinv.1.1
  simp only [alloc.vec.Vec.length] at hl
  split
  · rename_i hpb
    have hpb' : p.val < b.val := hpb
    step as ⟨i, hi⟩
    have hi' : i.val = 2 ^ 20 := by rw [hi]; simp [U64.size, U64.numBits, Nat.shiftLeft_eq]
    split
    · rename_i hp20
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      have hi2v : i2.val = p.val / 1024 := by rw [hi2, hi1, hD]
      have hd : i3.val = p.val / 1024 := by rw [hi3, cast_usize_small i2 (by omega), hi2v]
      have hdl : p.val / 1024 < m.perm_dirs.val.length := by rw [hl]; omega
      try simp only [alloc.vec.Vec.index_slice_index]
      step with alloc.vec.Vec.index_usize_spec as ⟨sl, hsl⟩
      have e : m.perm_dirs.val[p.val / 1024]? = some sl := by
        rw [← hd, hsl]; exact List.getElem?_eq_getElem _
      rcases sl with _ | pd
      · -- an empty directory: no page of it is accessible
        step as ⟨i4, hi4⟩
        step as ⟨i5, hi5⟩
        step as ⟨i6, hi6⟩
        step as ⟨i7, hi7⟩
        step as ⟨p1, hp1⟩
        have hp1v : p1.val = (p.val / 1024 + 1) * 1024 := by rw [hp1, hi6, hi5, hi4, hi7, hD]
        have hnone : ∀ k, p.val + k < p1.val → permAt m (p.val + k) = none := by
          intro k hk
          have hq : (p.val + k) / 1024 = p.val / 1024 := by rw [hp1v] at hk; omega
          unfold permAt; rw [hq, e]
        step with count_writable_pages_loop_spec m hinv b c p1 hb (by omega) as ⟨r, hr⟩
        rw [hr]
        congr 1
        by_cases hle : p1.val ≤ b.val
        · rw [show b.val - p.val = (p1.val - p.val) + (b.val - p1.val) by omega,
            countP_range_skip _ _ _ (fun k hk => by simp [hnone k (by omega)])]
          congr 1; funext k; congr 2; omega
        · rw [show b.val - p1.val = 0 by omega, show b.val - p.val = (b.val - p.val) + 0 by omega,
            countP_range_skip _ _ _ (fun k hk => by simp [hnone k (by omega)])]
          simp
      · -- an allocated directory: page `p` is its entry `p % 1024`
        step as ⟨i4, hi4⟩
        step as ⟨i5, hi5⟩
        step as ⟨i6, hi6⟩
        have hi5v : i5.val = p.val % 1024 := by rw [hi5, hi4, hD]
        have ho : i6.val = p.val % 1024 := by rw [hi6, cast_usize_small i5 (by omega), hi5v]
        step with Array.index_usize_spec as ⟨q, hq⟩
        have hq' : pd.perms.val[p.val % 1024]? = some q := by
          rw [← ho, hq]; exact List.getElem?_eq_getElem _
        have hperm : permAt m p.val = permOf q := by
          unfold permAt; rw [e]; simp [hq']
        have hsplit : b.val - p.val = (b.val - (p.val + 1)) + 1 := by omega
        rw [hsplit, countP_range_succ]
        simp only [Nat.add_zero, hperm]
        rcases q with _ | _ | _
        all_goals simp only [permOf]
        · step as ⟨p2, hp2⟩
          have hp2' : p2.val = p.val + 1 := by rw [hp2]; try simp
          step with count_writable_pages_loop_spec m hinv b c p2 hb (by omega) as ⟨r, hr⟩
          rw [hr, hp2]; simp [Nat.add_assoc, Nat.add_comm 1]
        · step as ⟨p2, hp2⟩
          have hp2' : p2.val = p.val + 1 := by rw [hp2]; try simp
          step with count_writable_pages_loop_spec m hinv b c p2 hb (by omega) as ⟨r, hr⟩
          rw [hr, hp2]; simp [Nat.add_assoc, Nat.add_comm 1]
        · step as ⟨c1, hc1⟩
          step as ⟨p2, hp2⟩
          have hp2' : p2.val = p.val + 1 := by rw [hp2]; try simp
          step with count_writable_pages_loop_spec m hinv b c1 p2 hb (by omega) as ⟨r, hr⟩
          rw [hr, hp2, hc1]; simp [Nat.add_assoc, Nat.add_comm 1]
    · rename_i hp20
      exfalso; have : ¬ p.val < 2 ^ 20 := by rw [← hi']; exact hp20
      omega
  · rename_i hpb
    have : b.val - p.val = 0 := by scalar_tac
    simp [this]
termination_by b.val - p.val
decreasing_by all_goals (simp_wf; omega)

/-- The page memory meets the `Mem` contract, through `memRel`. -/
theorem memory_memOK : MemOK memory.Memory.Insts.Jam_pvmMemMem memRel := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro m μ a ⟨hinv, rfl⟩; exact read_spec m a hinv
  · rintro m μ a ⟨hinv, rfl⟩; exact readable_spec m a hinv
  · rintro m μ a ⟨hinv, rfl⟩; exact writable_spec m a hinv
  · rintro m μ a v ⟨hinv, rfl⟩; exact write_spec m a v hinv
  · rintro m μ a p ⟨hinv, rfl⟩; exact set_page_spec m a p hinv
  · rintro m μ a b ⟨hinv, rfl⟩ hb
    simp only [memory.Memory.Insts.Jam_pvmMemMem.count_writable_pages, memory.Memory.count_writable_pages]
    step with count_writable_pages_loop_spec m hinv b 0#u64 a hb (by simp; omega) as ⟨r, hr⟩
    rw [hr]
    simp only [show (0#u64).val = 0 from rfl, Nat.zero_add]
    apply List.countP_congr
    intro k hk
    rw [List.mem_range] at hk
    rw [Std.ExtTreeMap.get?_eq_getElem?, pages_getElem?, if_pos (by omega)]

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
    step with hok.2.2.2.2.1 m _ i1 acc hR as ⟨m1, hm1⟩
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
