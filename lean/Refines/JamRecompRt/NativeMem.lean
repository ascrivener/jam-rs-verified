import Refines.JamPvm.Mem
import Refines.JamPvm.HostWitness
import Recomp.Core.Relation
import Spec.Recomp.NativeMem
import Generated.JamRecompRt.Funs
import Refines.JamRecompArm64.Ctx

/-! # The native memory meets the `Mem` contract (piece 4, part 2)

`nativeRel m μ`: the Rust buffers of `NativeMem` represent jam-lean memory μ. The region holds
μ's octet at every address below 2^32, and the page table holds `permByte` of μ's mode for every
page below 2^20, the same encoding `RecompilerCore.MemRel` reads. It is a relation, not a bridge
function; `nativeRel_det` shows it determines μ up to `Equiv32`. `native_memOK` proves `MemOK` for the `Mem` instance; `new_spec` proves the empty
memory represents `PVM.Memory.empty`. So every handler proved with `HostRefinesWith` for all
`MemOK` instances (e.g. `counting_host_refines_with`) runs on the native memory. -/

namespace Refines.JamRecompRt

open Aeneas Aeneas.Std Result WP jam_recomp_rt Bridge.Pvm RecompilerCore

/-- The native buffers represent μ. -/
def nativeRel (m : native_mem.NativeMem) (μ : PVM.Memory) : Prop :=
  m.region.length = 2 ^ 32 ∧ m.perms.length = 2 ^ 20 ∧
  (∀ a, a < 2 ^ 32 → m.region.val[a]?.map byte = some (μ.read a)) ∧
  (∀ k, k < 2 ^ 20 → m.perms.val[k]?.map (·.bv) = some (permByte μ.pages[k]?))

/-- `nativeRel` is lossless up to GP's RAM equality: the buffers determine the memory they
    represent up to `Equiv32` (page modes below 2^20 and octets mod 2^32), which is all
    jam-lean's `Memory.read` and the page checks observe. -/
theorem nativeRel_det {m : native_mem.NativeMem} {μ ν : PVM.Memory}
    (h1 : nativeRel m μ) (h2 : nativeRel m ν) : Equiv32 μ ν := by
  refine ⟨fun k hk => ?_, fun i => ?_⟩
  · have a := h1.2.2.2 k hk
    have b := h2.2.2.2 k hk
    rw [a] at b
    have hinj : ∀ x y : Option PVM.Access, permByte x = permByte y → x = y := by
      intro x y h
      rcases x with _ | ⟨_ | _⟩ <;> rcases y with _ | ⟨_ | _⟩ <;>
        first | rfl | (exact absurd h (by decide))
    exact hinj _ _ (Option.some.inj b)
  · have hi : i % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    have a := h1.2.2.1 _ hi
    have b := h2.2.2.1 _ hi
    rw [a] at b
    have e : ∀ μ : PVM.Memory, μ.read (i % 2 ^ 32) = μ.read i := by
      intro μ; simp [PVM.Memory.read, PVM.two32]
    rw [← e μ, ← e ν]
    exact Option.some.inj b

theorem perm_byte_spec (p : jam_pvm.memory.Perm) :
    native_mem.perm_byte p ⦃ r => r.bv = permByte (permOf p) ⦄ := by
  unfold native_mem.perm_byte
  cases p <;> simp [permOf, permByte] <;> rfl

theorem byte_of_rel {l : List U8} {μ : PVM.Memory} {a : Nat} (h : a < l.length)
    (hr : l[a]?.map byte = some (μ.read a)) :
    byte l[a] = μ.read a := by
  rw [List.getElem?_eq_getElem h] at hr; simpa using hr

theorem perm_of_rel {l : List U8} {μ : PVM.Memory} {k : Nat} (hk : k < l.length)
    (hr : l[k]?.map (·.bv) = some (permByte μ.pages[k]?)) :
    l[k].bv = permByte μ.pages[k]? := by
  rw [List.getElem?_eq_getElem hk] at hr; simpa using hr

theorem page_lt (a : U32) : a.val / 4096 < 2 ^ 20 := by have : a.val < 2 ^ 32 := by scalar_tac
                                                        omega

theorem div_val (a : U32) (i : U32) (h : i.val = a.val / 4096) (j : Usize)
    (hj : j = UScalar.cast .Usize i) : j.val = a.val / 4096 := by
  rw [hj, Refines.JamPvm.cast_usize, h]

theorem u8_eq_zero_iff (x : U8) : x = 0#u8 ↔ x.bv = 0 := by
  constructor
  · rintro rfl; rfl
  · intro h; cases x; simp_all; rfl

theorem u8_eq_two_iff (x : U8) : x = 2#u8 ↔ x.bv = 2 := by
  constructor
  · rintro rfl; rfl
  · intro h; cases x; simp_all; rfl

/-- The native memory's page count: `c` plus the W pages among $p, \dots, b - 1$, read from its
    page table (byte 2 is W, `permByte`). -/
theorem native_count_loop_spec (m : native_mem.NativeMem) (μ : PVM.Memory) (hR : nativeRel m μ)
    (b c p : U64) (hb : b.val ≤ 2 ^ 20) (hc : c.val + (b.val - p.val) < 2 ^ 64) :
    native_mem.NativeMem.Insts.Jam_pvmMemMem.count_writable_pages_loop m b c p ⦃ r =>
      r.val = c.val + (List.range (b.val - p.val)).countP fun k => μ.pages.get? (p.val + k) == some .write ⦄ := by
  obtain ⟨hl, hp, hreg, hr⟩ := hR
  unfold native_mem.NativeMem.Insts.Jam_pvmMemMem.count_writable_pages_loop
  split
  · rename_i hpb
    have hpb' : p.val < b.val := hpb
    step as ⟨i, hi⟩
    have hi' : i.val = 2 ^ 20 := by rw [hi]; simp [U64.size, U64.numBits, Nat.shiftLeft_eq]
    split
    · rename_i hp20
      step as ⟨i1, hi1⟩
      have hi1v : i1.val = p.val := by rw [hi1]; exact Refines.JamPvm.cast_usize_small p (by omega)
      have hk : p.val < m.perms.val.length := by
        have : m.perms.val.length = 2 ^ 20 := hp
        omega
      try simp only [alloc.vec.Vec.index_slice_index]
      step with alloc.vec.Vec.index_usize_spec as ⟨q, hq⟩
      have hqb : q.bv = permByte μ.pages[p.val]? := by
        rw [hq]; simp only [hi1v]; exact perm_of_rel hk (hr _ (by omega))
      have hw : (q = 2#u8) = (μ.pages.get? p.val == some .write) := by
        rw [Std.ExtTreeMap.get?_eq_getElem?]
        revert hqb; cases μ.pages[p.val]? with
        | none => intro h; simp [permByte] at h; simp [u8_eq_two_iff, h]
        | some x => cases x <;> (intro h; simp [permByte] at h; simp [u8_eq_two_iff, h])
      have hsplit : b.val - p.val = (b.val - (p.val + 1)) + 1 := by omega
      rw [hsplit, Refines.JamPvm.countP_range_succ]
      simp only [Nat.add_zero]
      split
      · rename_i hq2
        have hwt : (μ.pages.get? p.val == some .write) = true := by rw [← hw]; simpa using hq2
        step as ⟨c1, hc1⟩
        step as ⟨p1, hp1⟩
        have hp1' : p1.val = p.val + 1 := by rw [hp1]; try simp
        step with native_count_loop_spec m μ ⟨hl, hp, hreg, hr⟩ b c1 p1 hb (by omega)
          as ⟨r, hr'⟩
        rw [hr', hc1, hp1']
        simp only [hwt, ↓reduceIte]
        simp only [Nat.add_assoc, Nat.add_comm 1]
      · rename_i hq2
        have hwf : (μ.pages.get? p.val == some .write) = false := by
          rw [hw] at hq2; simpa using hq2
        step as ⟨p1, hp1⟩
        have hp1' : p1.val = p.val + 1 := by rw [hp1]; try simp
        step with native_count_loop_spec m μ ⟨hl, hp, hreg, hr⟩ b c p1 hb (by omega)
          as ⟨r, hr'⟩
        rw [hr', hp1']
        simp only [hwf, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        simp only [Nat.add_assoc, Nat.add_comm 1]
    · rename_i hp20
      exfalso; have : ¬ p.val < 2 ^ 20 := by rw [← hi']; exact hp20
      omega
  · rename_i hpb
    have : b.val - p.val = 0 := by scalar_tac
    simp [this]
termination_by b.val - p.val
decreasing_by all_goals (simp_wf; omega)

theorem native_memOK : MemOK native_mem.NativeMem.Insts.Jam_pvmMemMem nativeRel := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_right
  · rintro m μ a b hR hb
    simp only [native_mem.NativeMem.Insts.Jam_pvmMemMem.count_writable_pages]
    step with native_count_loop_spec m μ hR b 0#u64 a hb (by simp; omega) as ⟨r, hr⟩
    simpa using hr
  · rintro m μ a ⟨hl, -, hr, -⟩
    simp only [native_mem.NativeMem.Insts.Jam_pvmMemMem.read]
    step*
    have ha : a.val < 2 ^ 32 := by scalar_tac
    have hi : i.val = a.val := by rw [i_post, Refines.JamPvm.cast_usize]
    have hlen : a.val < m.region.val.length := by
      have : m.region.val.length = 2 ^ 32 := hl
      omega
    rw [v_post]; simp only [hi]
    exact byte_of_rel hlen (hr _ ha)
  · rintro m μ a ⟨-, hp, -, hr⟩
    simp only [native_mem.NativeMem.Insts.Jam_pvmMemMem.readable]
    step*
    have hj := div_val a i i_post i1 i1_post
    have hk := page_lt a
    have h := perm_of_rel (by rw [← hj] at hk; simp [hp]; omega) (hr _ (by rw [hj]; exact hk))
    rw [i2_post]; simp only [hj] at h ⊢
    rw [Spec.Pvm.readable_eq]
    revert h; cases μ.pages[a.val / 4096]? with
    | none => intro h; simp [permByte] at h; simp [u8_eq_zero_iff, h]
    | some x => cases x <;> (intro h; simp [permByte] at h; simp [u8_eq_zero_iff, h])
  · rintro m μ a ⟨-, hp, -, hr⟩
    simp only [native_mem.NativeMem.Insts.Jam_pvmMemMem.writable]
    step*
    have hj := div_val a i i_post i1 i1_post
    have hk := page_lt a
    have h := perm_of_rel (by rw [← hj] at hk; simp [hp]; omega) (hr _ (by rw [hj]; exact hk))
    rw [i2_post]; simp only [hj] at h ⊢
    rw [Spec.Pvm.writable_eq]
    revert h; cases μ.pages[a.val / 4096]? with
    | none => intro h; simp [permByte] at h; simp [u8_eq_two_iff, h]
    | some x => cases x <;> (intro h; simp [permByte] at h; simp [u8_eq_two_iff, h])
  · rintro m μ a v ⟨hl, hp, hr, hpr⟩
    simp only [native_mem.NativeMem.Insts.Jam_pvmMemMem.write]
    step*
    have ha : a.val < 2 ^ 32 := by scalar_tac
    have hi : i.val = a.val := by rw [i_post, Refines.JamPvm.cast_usize]
    refine ⟨by rw [index_mut_back_post]; simp [hl], hp, fun b hb => ?_,
      fun k hk => by simpa [Spec.Recomp.write_pages] using hpr k hk⟩
    rw [index_mut_back_post, alloc.vec.Vec.set_val_eq, hi, List.getElem?_set, Spec.Recomp.write_read,
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
    have hlen : b < m.region.val.length := by
      have : m.region.val.length = 2 ^ 32 := hl
      omega
    by_cases hab : a.val = b
    · subst hab; simp [hlen]
    · simp [hab, hr b hb]
  · rintro m μ a p ⟨hl, hp, hr, hpr⟩
    simp only [native_mem.NativeMem.Insts.Jam_pvmMemMem.set_page]
    step with perm_byte_spec p as ⟨pb, hpb⟩
    step*
    have hj := div_val a i1 i1_post i2 i2_post
    refine ⟨hl, by rw [index_mut_back_post]; simp [hp], fun b hb => ?_, fun k hk => ?_⟩
    · rw [Spec.Recomp.setPages_one_read]; exact hr b hb
    · rw [index_mut_back_post, alloc.vec.Vec.set_val_eq, hj, List.getElem?_set,
        Spec.Recomp.setPages_one_pages]
      have hlen : k < m.perms.val.length := by
        have : m.perms.val.length = 2 ^ 20 := hp
        omega
      by_cases hka : a.val / 4096 = k
      · subst hka; simp [hlen, hpb]
      · simp [hka, Ne.symm hka, hpr k hk]

/-- The fresh native memory represents jam-lean's empty memory (on a 64-bit target, where the
    2^32-octet region fits in `usize`). -/
theorem new_spec (h64 : 2 ^ 32 < Usize.max) :
    native_mem.NativeMem.new ⦃ m => nativeRel m PVM.Memory.empty ⦄ := by
  have hU := Refines.JamRecompArm64.Lay.usize_max_eq h64
  have hN : System.Platform.numBits = 64 := by
    rcases System.Platform.numBits_eq with h | h
    · exfalso; have := Usize.max_def; rw [hU] at this; simp [Usize.numBits, h] at this
    · exact h
  have hS : Usize.size = 2 ^ 64 := by simp [Usize.size, Usize.numBits, hN]
  unfold native_mem.NativeMem.new native_mem.REGION_LEN native_mem.PAGES
  step*
  have hi : i.val = 2 ^ 32 := by rw [i_post, hS]; rfl
  have hi1 : i1.val = 2 ^ 20 := by rw [i1_post, hS]; rfl
  refine ⟨by rw [v_post1, hi], by rw [v1_post1, hi1], fun a ha => ?_, fun k hk => ?_⟩
  · rw [v_post, hi, List.getElem?_replicate, if_pos ha, Spec.Recomp.empty_read]; rfl
  · rw [v1_post, hi1, List.getElem?_replicate, if_pos hk, Spec.Recomp.empty_pages]; rfl

/-- A handler proved once over every `MemOK` memory runs on the native memory unchanged: here
    `CountingHost` (which changes gas, registers, memory and its context) refines its jam-lean
    handler on `NativeMem`, through `nativeRel`. -/
theorem counting_host_native :
    HostRefinesWith (jam_pvm.psi_h.CountingHost.Insts.Jam_pvmPsi_hHost
      native_mem.NativeMem.Insts.Jam_pvmMemMem) nativeRel Refines.JamPvm.countingHostFn :=
  Refines.JamPvm.counting_host_refines_with _ _ native_memOK

end Refines.JamRecompRt
