import RecompArm64.Step
import Spec.JamPvm.ExecMem

/-!
# Byte-level memory facts over LNSym, and `MemRel` under loads and stores (group 2b)

Kernel-only. The LNSym-generic lemmas of section 1 (and `read_mem_bytes_succ`) are also in the
fork's `PVMLemmas.Memory` (LNSym branch `pvm-lemmas`, 0630b41); they are kept here until that
library is in lean-isa's pinned LNSym commit, then this copy is deleted.
-/

namespace Recomp.Arm64.Mem

open RecompilerCore

/-! ### 1. Byte-level frame of `write_mem_bytes` (replaces `Memory.read_write_bytes_different`) -/

theorem read_mem_write_mem (x a : BitVec 64) (v : BitVec 8) (s : ArmState) :
    read_mem x (write_mem a v s) = if x = a then v else read_mem x s := by
  simp only [read_mem, write_mem, read_store, write_store]

theorem toNat_sub_succ (x a : BitVec 64) :
    (x - (a + 1#64)).toNat = ((x - a).toNat + (2 ^ 64 - 1)) % 2 ^ 64 := by
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  have := x.isLt; have := a.isLt
  omega

theorem read_mem_write_mem_bytes_ne (n : Nat) (x a : BitVec 64) (v : BitVec (n * 8))
    (s : ArmState) (h : n ≤ (x - a).toNat) :
    read_mem x (write_mem_bytes n a v s) = read_mem x s := by
  induction n generalizing a s with
  | zero => rfl
  | succ n ih =>
    simp only [write_mem_bytes]
    rw [ih _ _ _ ?_, read_mem_write_mem, if_neg]
    · intro e; subst e; simp at h
    · rw [toNat_sub_succ]; have := (x - a).isLt; omega

/-- Byte `k` of a write of `n` bytes. -/
theorem read_mem_write_mem_bytes_eq (n k : Nat) (a : BitVec 64) (v : BitVec (n * 8))
    (s : ArmState) (hk : k < n) (hn : n ≤ 2 ^ 64) :
    read_mem (a + BitVec.ofNat 64 k) (write_mem_bytes n a v s) = v.extractLsb' (8 * k) 8 := by
  induction n generalizing a s k with
  | zero => omega
  | succ n ih =>
    simp only [write_mem_bytes]
    cases k with
    | zero =>
      rw [read_mem_write_mem_bytes_ne, read_mem_write_mem, if_pos (by simp)]
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; have := a.isLt; omega
    | succ k =>
      have e : a + BitVec.ofNat 64 (k + 1) = (a + 1#64) + BitVec.ofNat 64 k := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
      rw [e, ih k (a + 1#64) _ _ (by omega) (by omega)]
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      simp [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
      rw [show 8 + (8 * k + j) = 8 * (k + 1) + j by omega]
      simp [show 8 * k + j < n * 8 by omega, show 8 * (k + 1) + j < (n + 1) * 8 by omega]


/-! ### 2. MemRel: a load of `n` bytes inside the region, a store of `n` bytes -/

theorem read_mem_bytes_succ (n : Nat) (a : BitVec 64) (s : ArmState) :
    (read_mem_bytes (n + 1) a s).toNat = (read_mem a s).toNat + 256 * (read_mem_bytes n (a + 1#64) s).toNat := by
  simp only [read_mem_bytes, BitVec.toNat_cast, BitVec.toNat_append]
  rw [← Nat.shiftLeft_add_eq_or_of_lt (read_mem a s).isLt, Nat.shiftLeft_eq]
  omega

theorem memRel_load (L : Layout) (s : ArmState) (μ : PVM.Memory)
    (hm : MemRel target L s μ) (n a : Nat) (ha : a + n ≤ 2 ^ 32) :
    (read_mem_bytes n (L.memBase + BitVec.ofNat 64 a) s).toNat = PVM.Num.decodeLE (μ.readN a n) := by
  induction n generalizing a with
  | zero => simp [read_mem_bytes, Spec.Pvm.readN_zero, Spec.Pvm.decodeLE_nil]
  | succ n ih =>
    rw [read_mem_bytes_succ, Spec.Pvm.readN_succ, Spec.Pvm.decodeLE_cons,
      show L.memBase + BitVec.ofNat 64 a + 1#64 = L.memBase + BitVec.ofNat 64 (a + 1) by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp <;> omega,
      ih (a + 1) (by omega)]
    have := hm.1 a (by omega)
    simp only [target, isa] at this
    rw [this]; rfl

theorem pages_write (μ : PVM.Memory) (i : Nat) (v : UInt8) : (μ.write i v).pages = μ.pages := by
  rw [Spec.Pvm.write_eq]

/-- One byte stored in the region keeps `MemRel` with jam-lean's write. -/
theorem memRel_write (L : Layout) (hd : LayoutDisjoint L) (s : ArmState) (μ : PVM.Memory)
    (hm : MemRel target L s μ) (a : Nat) (ha : a < 2 ^ 32) (b : BitVec 8) :
    MemRel target L (write_mem (L.memBase + BitVec.ofNat 64 a) b s) (μ.write a (UInt8.ofBitVec b)) := by
  obtain ⟨hB, hT, -, -, -, hp⟩ := hd
  simp only [numPages] at hT
  have hBT := List.rel_of_pairwise_cons hp (List.mem_cons_self ..)
  simp only at hBT
  refine ⟨fun a' ha' => ?_, fun k hk => ?_⟩
  · show read_mem _ (write_mem _ _ _) = _
    rw [read_mem_write_mem, PVM.Memory.read_write]
    by_cases e : a' = a
    · subst e; simp
    · have : ¬ L.memBase + BitVec.ofNat 64 a' = L.memBase + BitVec.ofNat 64 a := by
        intro h; apply e; have := congrArg BitVec.toNat ((BitVec.add_right_inj _).mp h)
        simp at this; omega
      rw [if_neg this, if_neg (by simp [PVM.two32]; omega)]; exact hm.1 a' ha'
  · show read_mem _ (write_mem _ _ _) = _
    rw [read_mem_write_mem, pages_write, if_neg]; exact hm.2 k hk
    intro h; have := congrArg BitVec.toNat h
    simp [BitVec.toNat_add, numPages] at this hk
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    rcases hBT with h1 | h1 <;> simp [numPages] at h1 <;> omega

/-- `n` bytes stored in the region (no wrap) keep `MemRel` with jam-lean's `writeN`. -/
theorem memRel_store (L : Layout) (hd : LayoutDisjoint L) (n : Nat) :
    ∀ (s : ArmState) (μ : PVM.Memory) (a : Nat) (v : BitVec (n * 8)),
    MemRel target L s μ → a + n ≤ 2 ^ 32 →
    MemRel target L (write_mem_bytes n (L.memBase + BitVec.ofNat 64 a) v s)
      (μ.writeN a (PVM.Num.encodeLE n v.toNat)) := by
  induction n with
  | zero => intro s μ a v hm _; exact hm
  | succ n ih =>
    intro s μ a v hm ha
    simp only [write_mem_bytes, Spec.Pvm.encodeLE_succ, Spec.Pvm.writeN_cons]
    rw [show L.memBase + BitVec.ofNat 64 a + 1#64 = L.memBase + BitVec.ofNat 64 (a + 1) by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp <;> omega]
    have h1 := memRel_write L hd s μ hm a (by omega) (BitVec.extractLsb' 0 8 v)
    have e1 : UInt8.ofBitVec (BitVec.extractLsb' 0 8 v) = UInt8.ofNat (v.toNat % 256) := by
      apply UInt8.toNat_inj.mp; simp
    have e2 : (BitVec.setWidth (n * 8) (v >>> 8)).toNat = v.toNat / 256 := by
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      apply Nat.mod_eq_of_lt
      have := v.isLt
      rw [Nat.div_lt_iff_lt_mul (by decide)]
      calc v.toNat < 2 ^ ((n + 1) * 8) := this
        _ = 2 ^ (n * 8) * 2 ^ 8 := by rw [← Nat.pow_add]; ring_nf
    rw [e1] at h1
    have := ih _ _ (a + 1) (BitVec.setWidth (n * 8) (v >>> 8)) h1 (by omega)
    rwa [e2] at this


/-! ### 3. A store into the region writes nothing else -/

/-- A store of `n` octets at B + a (a + n ≤ 2^32) leaves every byte outside the region. -/
theorem read_mem_store_outside (L : Layout) (n a : Nat) (ha : a + n ≤ 2 ^ 32) (v : BitVec (n * 8))
    (s : ArmState) (x : BitVec 64) (hx : ¬ (x - L.memBase).toNat < 2 ^ 32) :
    read_mem x (write_mem_bytes n (L.memBase + BitVec.ofNat 64 a) v s) = read_mem x s := by
  apply read_mem_write_mem_bytes_ne
  have e : x - (L.memBase + BitVec.ofNat 64 a) = (x - L.memBase) - BitVec.ofNat 64 a := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    have := x.isLt; have := L.memBase.isLt
    omega
  rw [e, BitVec.toNat_sub]
  have := (x - L.memBase).isLt
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : a < 2 ^ 64)]
  omega

/-- Byte addresses of the page table, the context block and the djump table are outside the
    region (`LayoutDisjoint`). -/
theorem outside_region_of_disjoint (L : Layout) (hd : LayoutDisjoint L) (base size : Nat)
    (hmem : (base, size) = (L.permBase.toNat, numPages) ∨ (base, size) = (L.ctxBase.toNat, 8 * ctxWords) ∨
      (base, size) = (L.djumpBase.toNat, 8 * L.djumpTable.length))
    (j : Nat) (hj : j < size) :
    ¬ (BitVec.ofNat 64 (base + j) - L.memBase).toNat < 2 ^ 32 := by
  obtain ⟨hB, hT, hC, hD, -, hp⟩ := hd
  simp only [List.pairwise_cons, List.mem_cons, List.mem_singleton, forall_eq_or_imp, forall_eq,
    List.not_mem_nil, false_or] at hp
  obtain ⟨⟨h1, h2, h3, -⟩, -⟩ := hp
  simp only [numPages] at hT h1 hmem
  have hBl := L.memBase.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  rcases hmem with h | h | h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h <;>
    omega

theorem fixed_store (L : Layout) (hd : LayoutDisjoint L) (n a : Nat) (ha : a + n ≤ 2 ^ 32)
    (v : BitVec (n * 8)) (s : ArmState) (p : BitVec 64) (hf : Fixed target L s) :
    Fixed target L (write_pc p (write_mem_bytes n (L.memBase + BitVec.ofNat 64 a) v s)) := by
  obtain ⟨hc, hdj, h1, h2, h3, h4, hcfg⟩ := hf
  have hF : ∀ q, read_gpr 64 q (write_pc p (write_mem_bytes n (L.memBase + BitVec.ofNat 64 a) v s)) =
      read_gpr 64 q s := fun q => by
    rw [read_gpr_write_pc]; simp only [read_gpr, r_of_write_mem_bytes]
  refine ⟨?_, fun k hk => ?_, (hF _).trans h1, (hF _).trans h2, (hF _).trans h3, (hF _).trans h4, ?_⟩
  · refine ⟨hc.1, fun k hk => ?_⟩
    rw [← hc.2 k hk]
    show fetch_inst _ (write_pc p _) = _
    simp only [write_pc, fetch_inst_of_w, fetch_inst_of_write_mem_bytes]
  · rw [← hdj k hk]
    have hD := hd.2.2.2.1
    have hb : ∀ j, j < 8 → read_mem (L.djumpBase + BitVec.ofNat 64 (8 * k) + BitVec.ofNat 64 j)
        (write_pc p (write_mem_bytes n (L.memBase + BitVec.ofNat 64 a) v s)) =
        read_mem (L.djumpBase + BitVec.ofNat 64 (8 * k) + BitVec.ofNat 64 j) s := by
      intro j hj
      simp only [write_pc, read_mem_of_w]
      apply read_mem_store_outside L n a ha
      have e : L.djumpBase + BitVec.ofNat 64 (8 * k) + BitVec.ofNat 64 j =
          BitVec.ofNat 64 (L.djumpBase.toNat + (8 * k + j)) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
      rw [e]
      exact outside_region_of_disjoint L hd _ _ (.inr (.inr rfl)) _ (by omega)
    simp only [Isa.readWord, show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl,
      List.foldr_cons, List.foldr_nil]
    show _ = _
    rw [hb 0 (by decide), hb 1 (by decide), hb 2 (by decide), hb 3 (by decide), hb 4 (by decide),
      hb 5 (by decide), hb 6 (by decide), hb 7 (by decide)]
  · show read_err _ = _
    rw [read_err_write_pc]; simp only [read_err, r_of_write_mem_bytes]; exact hcfg

end Recomp.Arm64.Mem
