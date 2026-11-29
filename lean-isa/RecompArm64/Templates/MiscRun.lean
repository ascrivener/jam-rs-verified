import RecompArm64.Templates.MiscWord
import RecompArm64.Step

/-!
# Runs of context-block loads and stores (the stubs' bodies)

* `store_run`: `STR Xt_j, [X23, #8·w_j]` for distinct words `w_j < 20`: afterwards word `w_j` of
  the context block holds the old `Xt_j`, the other words and every byte outside the block are
  unchanged, registers and code are unchanged.

Kernel-only.
-/

namespace Recomp.Arm64.Misc

open Recomp.Arm64 RecompilerCore

/-- `STR Xt, [X23, #8·w]`. -/
def strCtx (t : BitVec 5) (w : Nat) : ArmInst := ldstX 0#2 t (X 23) (BitVec.ofNat 12 w)

/-- `LDR Xt, [X23, #8·w]`. -/
def ldrCtx (t : BitVec 5) (w : Nat) : ArmInst := ldstX 1#2 t (X 23) (BitVec.ofNat 12 w)

theorem off8_ofNat (w : Nat) (hw : w < 4096) :
    off8 (BitVec.ofNat 12 w) = BitVec.ofNat 64 (8 * w) := by
  apply BitVec.eq_of_toNat_eq
  simp [off8, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

/-- `b` is in the context block at `cb`. -/
def InCtx (cb b : BitVec 64) : Prop := (b - cb).toNat < 8 * ctxWords

theorem x23_ne : (X 23 : BitVec 5) ≠ 31#5 := by decide

/-- One store step. -/
theorem step_str {s : ArmState} {a : BitVec 64} {t : BitVec 5} {w : Nat} {xs : List ArmInst}
    (hasm : AsmAt s a (strCtx t w :: xs)) (hpc : read_pc s = a)
    (herr : read_err s = StateError.None) (ht : t ≠ 31#5) (hw : w < 4096) :
    stepi s = write_pc (a + 4#64)
      (write_mem_bytes 8 (read_gpr 64 (X 23) s + BitVec.ofNat 64 (8 * w)) (read_gpr 64 t s) s) := by
  obtain ⟨wd, hf, hd⟩ := hasm.head
  rw [stepi_of_decode herr (hpc ▸ hf) hd, strCtx, exec_strX _ _ _ _ ht x23_ne, hpc,
    off8_ofNat w hw]

/-- Distinct words of the block do not overlap. -/
theorem ctx_disj (cb : BitVec 64) (hcb : cb.toNat + 160 ≤ 2 ^ 64) (w w' : Nat) (hw : w < 20)
    (hw' : w' < 20) (hne : w ≠ w') (k : Nat) (hk : k < 8) :
    8 ≤ (cb + BitVec.ofNat 64 (8 * w') + BitVec.ofNat 64 k - (cb + BitVec.ofNat 64 (8 * w))).toNat := by
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  have := cb.isLt
  omega

/-- A word of the block does not overlap anything outside the block. -/
theorem ctx_out (cb b : BitVec 64) (w : Nat) (hw : w < 20) (hb : ¬ InCtx cb b) :
    8 ≤ (b - (cb + BitVec.ofNat 64 (8 * w))).toNat := by
  simp only [InCtx, ctxWords, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at hb ⊢
  have := cb.isLt; have := b.isLt
  omega

/-- Word `w` of the block, as `Layout.ctxWord` places it. -/
def cw (cb : BitVec 64) (w : Nat) : BitVec 64 := cb + BitVec.ofNat 64 (8 * w)

/-- **A run of stores into the context block.** -/
theorem store_run (cb : BitVec 64) (hcb : cb.toNat + 160 ≤ 2 ^ 64) :
    ∀ (ws : List (BitVec 5 × Nat)) (s : ArmState) (a : BitVec 64),
    AsmAt s a (ws.map fun p => strCtx p.1 p.2) → read_pc s = a →
    read_err s = StateError.None → read_gpr 64 (X 23) s = cb →
    (∀ p ∈ ws, p.1 ≠ 31#5 ∧ p.2 < 20) → (ws.map Prod.snd).Nodup →
    let s' := target.isa.run ws.length s
    read_pc s' = a + BitVec.ofNat 64 (4 * ws.length) ∧ read_err s' = StateError.None ∧
    (∀ x, fetch_inst x s' = fetch_inst x s) ∧ (∀ r, read_gpr 64 r s' = read_gpr 64 r s) ∧
    (∀ p ∈ ws, target.isa.readWord s' (cw cb p.2) = read_gpr 64 p.1 s) ∧
    (∀ w, w < 20 → w ∉ ws.map Prod.snd →
      target.isa.readWord s' (cw cb w) = target.isa.readWord s (cw cb w)) ∧
    (∀ k, k < ws.length → read_pc (target.isa.run k s) = a + BitVec.ofNat 64 (4 * k)) ∧
    (∀ k, k ≤ ws.length → ∀ b, ¬ InCtx cb b → read_mem b (target.isa.run k s) = read_mem b s)
  | [], s, a, _, hpc, herr, _, _, _ => by
    refine ⟨by simp only [List.length_nil]; rw [run_zero, hpc]; simp, herr, fun _ => rfl, fun _ => rfl, by simp, fun _ _ _ => rfl,
      fun k hk => absurd hk (by simp), fun k hk b _ => ?_⟩
    obtain rfl : k = 0 := by simpa using hk
    rfl
  | p :: ws, s, a, hasm, hpc, herr, h23, hp, hnd => by
    obtain ⟨t, w⟩ := p
    have ht := (hp (t, w) (by simp)).1
    have hw := (hp (t, w) (by simp)).2
    simp only [List.map_cons, List.nodup_cons] at hnd
    have e1 := step_str hasm hpc herr ht (by omega)
    rw [h23] at e1
    set s1 := stepi s with hs1
    -- facts about s1
    have f1 : ∀ x, fetch_inst x s1 = fetch_inst x s := fun x => by
      rw [e1, (Frame.write_pc _ _).1, PVMLemmas.fetch_inst_write_mem_bytes]
    have g1 : ∀ r, read_gpr 64 r s1 = read_gpr 64 r s := fun r => by
      rw [e1, read_gpr_write_pc, PVMLemmas.read_gpr_write_mem_bytes]
    have m1 : ∀ b, read_mem b s1 = read_mem b (write_mem_bytes 8 (cw cb w) (read_gpr 64 t s) s) :=
      fun b => by rw [e1, (Frame.write_pc _ _).2.1]; rfl
    have err1 : read_err s1 = StateError.None := by
      rw [e1, read_err_write_pc, PVMLemmas.read_err_write_mem_bytes, herr]
    have pc1 : read_pc s1 = a + 4#64 := by rw [e1, read_pc_write_pc]
    have asm1 : AsmAt s1 (a + 4#64) (ws.map fun p => strCtx p.1 p.2) := by
      have := hasm.tail
      intro k hk; obtain ⟨wd, hf, hd⟩ := this k hk; exact ⟨wd, (f1 _).trans hf, hd⟩
    have h23' : read_gpr 64 (X 23) s1 = cb := (g1 _).trans h23
    obtain ⟨ih1, ih2, ih3, ih4, ih5, ih6, ih7, ih8⟩ :=
      store_run cb hcb ws s1 (a + 4#64) asm1 pc1 err1 h23' (fun q hq => hp q (by simp [hq])) hnd.2
    have rw1 : ∀ v, target.isa.readWord s1 v =
        target.isa.readWord (write_mem_bytes 8 (cw cb w) (read_gpr 64 t s) s) v :=
      fun v => readWord_congr fun k _ => m1 _
    simp only [List.length_cons]
    rw [run_succ]
    refine ⟨?_, ih2, fun x => (ih3 x).trans (f1 x), fun r => (ih4 r).trans (g1 r), ?_, ?_, ?_, ?_⟩
    · rw [ih1, BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq; simp; omega
    · intro q hq
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · rw [ih6 w hw hnd.1, rw1, readWord_write_same]
      · rw [ih5 q hq, g1]
    · intro v hv hvn
      simp only [List.map_cons, List.mem_cons, not_or] at hvn
      rw [ih6 v hv hvn.2, rw1, readWord_write_other]
      intro k hk
      exact ctx_disj cb hcb w v hw hv (Ne.symm hvn.1) k hk
    · intro k hk
      cases k with
      | zero => rw [run_zero, hpc]; simp
      | succ k =>
        rw [run_succ, ih7 k (by omega), BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq; simp; omega
    · intro k hk b hb
      cases k with
      | zero => rfl
      | succ k =>
        rw [run_succ, ih8 k (by omega) b hb, m1,
          PVMLemmas.read_mem_write_mem_bytes_ne 8 b (cw cb w) _ s (ctx_out cb b w hw hb)]

/-- One load step. -/
theorem step_ldr {s : ArmState} {a : BitVec 64} {t : BitVec 5} {w : Nat} {xs : List ArmInst}
    (hasm : AsmAt s a (ldrCtx t w :: xs)) (hpc : read_pc s = a)
    (herr : read_err s = StateError.None) (ht : t ≠ 31#5) (hw : w < 4096) :
    RegWrite s (stepi s) t (target.isa.readWord s (read_gpr 64 (X 23) s + BitVec.ofNat 64 (8 * w))) := by
  obtain ⟨wd, hf, hd⟩ := hasm.head
  rw [stepi_of_decode herr (hpc ▸ hf) hd, ldrCtx, exec_ldrX _ _ _ _ ht x23_ne, off8_ofNat w hw,
    readWord_eq_bytes]
  refine ⟨(Frame.write_gpr _ _ _).trans (Frame.write_pc _ _), ?_, fun q => ?_⟩
  · rw [read_pc_write_pc]
  · rw [read_gpr_write_pc, read_gpr_write_gpr]

/-- **A run of loads from the context block** into distinct registers other than X23. -/
theorem load_run (cb : BitVec 64) :
    ∀ (ws : List (BitVec 5 × Nat)) (s : ArmState) (a : BitVec 64),
    AsmAt s a (ws.map fun p => ldrCtx p.1 p.2) → read_pc s = a →
    read_err s = StateError.None → read_gpr 64 (X 23) s = cb →
    (∀ p ∈ ws, p.1 ≠ 31#5 ∧ p.1 ≠ X 23 ∧ p.2 < 4096) → (ws.map Prod.fst).Nodup →
    let s' := target.isa.run ws.length s
    read_pc s' = a + BitVec.ofNat 64 (4 * ws.length) ∧ Frame s s' ∧
    (∀ p ∈ ws, read_gpr 64 p.1 s' = target.isa.readWord s (cw cb p.2)) ∧
    (∀ q, q ∉ ws.map Prod.fst → read_gpr 64 q s' = read_gpr 64 q s) ∧
    (∀ k, k < ws.length → read_pc (target.isa.run k s) = a + BitVec.ofNat 64 (4 * k)) ∧
    (∀ k, k ≤ ws.length → Frame s (target.isa.run k s))
  | [], s, a, _, hpc, _, _, _, _ => by
    refine ⟨by simp only [List.length_nil]; rw [run_zero, hpc]; simp, Frame.refl s, by simp,
      fun _ _ => rfl, fun k hk => absurd hk (by simp), fun k hk => ?_⟩
    obtain rfl : k = 0 := by simpa using hk
    exact Frame.refl s
  | p :: ws, s, a, hasm, hpc, herr, h23, hp, hnd => by
    obtain ⟨t, w⟩ := p
    have ht := hp (t, w) (by simp)
    simp only [List.map_cons, List.nodup_cons] at hnd
    have r1 := step_ldr hasm hpc herr ht.1 ht.2.2
    rw [h23] at r1
    set s1 := stepi s with hs1
    have asm1 : AsmAt s1 (a + 4#64) (ws.map fun p => ldrCtx p.1 p.2) := by
      have := hasm.tail
      intro k hk; obtain ⟨wd, hf, hd⟩ := this k hk; exact ⟨wd, (r1.1.1 _).trans hf, hd⟩
    have pc1 : read_pc s1 = a + 4#64 := by rw [r1.2.1, hpc]
    have h23' : read_gpr 64 (X 23) s1 = cb := by
      rw [r1.2.2, if_neg (Ne.symm ht.2.1), h23]
    obtain ⟨ih1, ih2, ih3, ih4, ih5, ih6⟩ :=
      load_run cb ws s1 (a + 4#64) asm1 pc1 (r1.1.2.2.trans herr) h23'
        (fun q hq => hp q (by simp [hq])) hnd.2
    have rw1 : ∀ v, target.isa.readWord s1 v = target.isa.readWord s v :=
      fun v => readWord_congr fun k _ => r1.1.2.1 _
    simp only [List.length_cons]
    rw [run_succ]
    refine ⟨?_, r1.1.trans ih2, ?_, ?_, ?_, ?_⟩
    · rw [ih1, BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq; simp; omega
    · intro q hq
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · rw [ih4 _ hnd.1, r1.2.2, if_pos rfl]; rfl
      · rw [ih3 q hq, rw1]
    · intro q hq
      simp only [List.map_cons, List.mem_cons, not_or] at hq
      rw [ih4 q hq.2, r1.2.2, if_neg hq.1]
    · intro k hk
      cases k with
      | zero => rw [run_zero, hpc]; simp
      | succ k =>
        rw [run_succ, ih5 k (by omega), BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq; simp; omega
    · intro k hk
      cases k with
      | zero => exact Frame.refl s
      | succ k => rw [run_succ]; exact r1.1.trans (ih6 k (by omega))

end Recomp.Arm64.Misc
