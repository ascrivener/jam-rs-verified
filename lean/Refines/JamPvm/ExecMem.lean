import Generated.JamPvm.Funs
import Spec.JamPvm.ExecMem
import Bridge.JamPvm.Exec
import Bridge.JamPvm.Instr
import Refines.JamPvm.Memory
import Refines.JamPvm.Operands
import Refines.JamPvm.Decode

/-! # The Rust memory instructions refine jam-lean's $\Psi_1$ on them (GP v0.8.1 §A.4–A.5)

`exec_mem_spec`: for each of the 30 memory instructions, `exec_mem` (`crates/jam-pvm/src/exec_mem.rs`),
as translated by Aeneas, returns without panicking and computes jam-lean's
`finalState .cont i φ μ m (memoryException μ m.reads m.writes)` with `m = P.exec i ins φ μ`, i.e. $\Psi_1$
once gas is charged. The proofs use jam-lean only through `Spec/JamPvm/ExecMem.lean` and
`Spec/JamPvm/Memory.lean`. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamPvmExecMem

open jam_pvm Bridge.Pvm Spec.Pvm Refines.JamPvm

/-! ## Registers -/

theorem u64_toNat (x : U64) : (UInt64.ofNat x.val).toNat = x.val := by
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have := x.hBounds; simpa [U64.size, U64.numBits] using this)]

theorem regsOf_get (regs : Std.Array U64 13#usize) (a : instr.Reg) (k : Usize)
    (hk : k.val = (reg a).val) :
    ((regsOf regs).get (reg a)).toNat = (regs.val[k.val]'(by have := (reg a).isLt; scalar_tac)).val := by
  rw [regs_get_eq]
  simp only [regsOf, Fin.getElem_fin, Vector.getElem_mk, List.getElem_toArray, List.getElem_map, hk]
  exact u64_toNat _

theorem regsOf_set (regs : Std.Array U64 13#usize) (a : instr.Reg) (k : Usize) (v : U64)
    (hk : k.val = (reg a).val) :
    regsOf (regs.set k v) = (regsOf regs).set (reg a) (UInt64.ofNat v.val) := by
  apply Vector.ext
  intro j hj
  simp only [regsOf, Std.Array.set, Vector.getElem_mk, List.getElem_toArray, List.getElem_map,
    Vector.getElem_set]
  simp only [Std.Array.from_val, List.getElem_set, hk]
  split <;> rfl

/-! ## The access each instruction makes -/

/-- The raw address of an access, modulo $2^{64}$. -/
def addrOf : exec_mem.MemOp → U64
  | .Load _ a _ _ => a
  | .Store a _ _ => a

/-- The width of an access in octets. -/
def widthOf : exec_mem.MemOp → Usize
  | .Load _ _ n _ => n
  | .Store _ n _ => n

/-- jam-lean's regular execution of a Rust access at raw index `A`. -/
def mutOf (P : PVM.Program) (i : Nat) (ω : PVM.Regs) (μ : PVM.Memory) (A : Nat) :
    exec_mem.MemOp → PVM.Mutation
  | .Load d _ n s => loadMut P i ω μ (reg d) A n.val (if s then PVM.Num.sext n.val else id)
  | .Store _ n v => storeMut P i ω μ A n.val v.val

theorem mod64 (x : U64) : x.val % 2 ^ 64 = x.val :=
  Nat.mod_eq_of_lt (by have := x.hBounds; simpa [U64.size, U64.numBits] using this)

/-- The access of each memory instruction: its raw index `A` (taken mod $2^{64}$ by the Rust), a
    width of at most 8 octets, and jam-lean's regular execution as a load or store at `A`. -/
theorem mem_op_spec (ins : instr.Instr) (regs : Std.Array U64 13#usize)
    (hm : exec_mem.is_mem_instr ins = ok true) (P : PVM.Program) (i : Nat) (μ : PVM.Memory) :
    exec_mem.mem_op ins regs ⦃ o => ∃ op A, o = some op ∧ (addrOf op).val = A % 2 ^ 64 ∧
      (widthOf op).val ≤ 8 ∧
      P.exec i (Instr.toLean ins) (regsOf regs) μ = mutOf P i (regsOf regs) μ A op ⦄ := by
  have hr : ∀ a : instr.Reg, (reg a).val < 13 := fun a => (reg a).isLt
  cases ins with
  | TwoImm op x y =>
    cases op <;>
    · unfold exec_mem.mem_op
      simp only [exec_mem.two_imm_width, Std.bind_ok]
      rw [WP.spec_ok]
      refine ⟨_, x.val, rfl, (mod64 x).symm, by simp [widthOf], ?_⟩
      simp [Instr.toLean, TwoImmOp.toLean, exec_twoImm, mutOf, u64_toNat]
  | RegTwoImm op a x y =>
    simp only [exec_mem.mem_op]
    step with reg_index_spec as ⟨k, hk⟩
    step as ⟨ra, hra⟩
    cases op <;>
    · simp only [exec_mem.reg_two_imm_width, Std.lift, Std.bind_ok]
      rw [WP.spec_ok]
      refine ⟨_, ra.val + x.val, rfl, by simp [addrOf, U64.size, U64.numBits], by simp [widthOf], ?_⟩
      simp [Instr.toLean, RegTwoImmOp.toLean, exec_regTwoImm, mutOf, u64_toNat,
        regsOf_get regs a k hk, hra]
  | RegImm op a x =>
    simp only [exec_mem.mem_op]
    step with reg_index_spec as ⟨k, hk⟩
    step as ⟨ra, hra⟩
    cases op <;> (try simp [exec_mem.is_mem_instr] at hm) <;>
    · simp only [Std.bind_ok]
      rw [WP.spec_ok]
      refine ⟨_, x.val, rfl, (mod64 x).symm, by simp [widthOf], ?_⟩
      simp [Instr.toLean, RegImmOp.toLean, exec_loadU8, exec_loadI8, exec_loadU16, exec_loadI16,
        exec_loadU32, exec_loadI32, exec_loadU64, exec_storeU8, exec_storeU16, exec_storeU32,
        exec_storeU64, mutOf, u64_toNat, regsOf_get regs a k hk, hra]
  | TwoRegImm op a b x =>
    simp only [exec_mem.mem_op]
    step with reg_index_spec as ⟨k, hk⟩
    step as ⟨ra, hra⟩
    step with reg_index_spec as ⟨k', hk'⟩
    step as ⟨rb, hrb⟩
    cases op <;> (try simp [exec_mem.is_mem_instr] at hm) <;>
    · simp only [Std.lift, Std.bind_ok]
      rw [WP.spec_ok]
      refine ⟨_, rb.val + x.val, rfl, by simp [addrOf, U64.size, U64.numBits], by simp [widthOf], ?_⟩
      simp [Instr.toLean, TwoRegImmOp.toLean, exec_loadIndU8, exec_loadIndI8, exec_loadIndU16,
        exec_loadIndI16, exec_loadIndU32, exec_loadIndI32, exec_loadIndU64, exec_storeIndU8,
        exec_storeIndU16, exec_storeIndU32, exec_storeIndU64, mutOf, u64_toNat, indAddr,
        regsOf_get regs a k hk, regsOf_get regs b k' hk', hra, hrb]
  | _ => simp [exec_mem.is_mem_instr] at hm

/-! ## The memory instructions -/

/-- The Rust's octet address, `addr` (the raw index mod $2^{64}$) cast to `u32`, is the raw index mod $2^{32}$. -/
theorem addr32 (addr : U64) (a32 : U32) (A : Nat) (ha : a32 = UScalar.cast .U32 addr)
    (hA : addr.val = A % 2 ^ 64) : a32.val % 2 ^ 32 = A % 2 ^ 32 := by
  rw [ha, UScalar.cast_val_eq, hA]
  simp only [UScalarTy.numBits, Nat.mod_mod]
  exact Nat.mod_mod_of_dvd A (by norm_num)

/-- `exec_mem`: for a memory instruction `ins` (`hm`) at index `i`, with registers `regs` and memory
    `mem`, the Rust returns without panicking and gives jam-lean's
    $(\varepsilon^\ast, \imath^\ast, \varphi^\ast, \mu^\ast)$ once gas is charged:
    `finalState .cont i φ μ m (memoryException μ m.reads m.writes)` with `m = P.exec i ins φ μ`.
    So: ☇ or a page fault with `i`, `φ`, `μ` unchanged when an index read or written is inaccessible,
    else the load or store and $\imath + 1 + \text{skip}(\imath)$. The resulting memory keeps `MemInv`.

    Hypotheses: `hinv` (the memory's maps have strictly ascending keys, established by
    `Memory::empty` and kept by every Rust operation, `Refines/JamPvm/Memory.lean`); `hi` (the next
    index fits a `usize`); `h64` (a 64-bit target). -/
theorem exec_mem_spec (prog : program.Program) (i : Usize) (ins : instr.Instr)
    (regs : Std.Array U64 13#usize) (mem : memory.Memory)
    (hm : exec_mem.is_mem_instr ins = ok true) (hinv : MemInv mem)
    (hi : i.val + 25 ≤ Usize.max) (h64 : 2 ^ 32 < Usize.max) :
    exec_mem.exec_mem prog i ins regs mem ⦃ r => MemInv r.2.2 ∧
      (statusOf r.1.1, r.1.2.val, regsOf r.2.1, memoryOf r.2.2) =
        PVM.Program.finalState .cont i.val (regsOf regs) (memoryOf mem)
          ((programOf prog).exec i.val (Instr.toLean ins) (regsOf regs) (memoryOf mem))
          (PVM.memoryException (memoryOf mem)
            ((programOf prog).exec i.val (Instr.toLean ins) (regsOf regs) (memoryOf mem)).reads
            ((programOf prog).exec i.val (Instr.toLean ins) (regsOf regs) (memoryOf mem)).writes) ⦄ := by
  unfold exec_mem.exec_mem
  step with mem_op_spec ins regs hm (programOf prog) i.val (memoryOf mem) as ⟨o, op, A, ho, hA, hw, hex⟩
  subst ho
  rw [hex]
  have hskip := skip_le (programOf prog) i.val
  cases op with
  | Load d addr n s =>
    simp only [addrOf, widthOf] at hA hw
    simp only
    step as ⟨n64, hn64⟩
    have hn : n64.val = n.val := by rw [hn64]; simp only [UScalar.cast_val_eq]; simp [UScalarTy.numBits]; omega
    step with memory_exception_spec mem addr n64 false A hA hinv as ⟨c, hc⟩
    simp only [Bool.false_eq_true, ite_false, hn] at hc
    cases c with
    | Ok =>
      simp only [memCheckOf] at hc
      simp only [mutOf, loadMut, hc.symm, finalState_none]
      step as ⟨a32, ha32⟩
      step with load_spec mem a32 n hinv hw as ⟨v, hv⟩
      rw [readN_congr _ (addr32 addr a32 A ha32 hA) _] at hv
      have hx : (if s = true then operands.sext n v else ok v) ⦃ x => x.val =
          (if s then PVM.Num.sext n.val else id) (PVM.Num.decodeLE ((memoryOf mem).readN A n.val)) ⦄ := by
        cases s
        · simp [hv]
        · simp only [if_true]
          step with sext_spec as ⟨r, hr⟩
          simp [hr, hv]
      step with hx as ⟨x, hx'⟩
      step with reg_index_spec as ⟨k, hk⟩
      step as ⟨regs', hregs'⟩
      step as ⟨i1, hi1⟩
      step with skip_spec (programOf prog) prog.mask (programOf_mask prog) i as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      refine ⟨hinv, ?_⟩
      simp [statusOf, next_eq, hi3, hi1, hi2, hregs', regsOf_set regs d k x hk, hx']
    | Panic =>
      simp only [memCheckOf] at hc
      simp only [mutOf, loadMut, ← hc, finalState_panic, WP.spec_ok]
      exact ⟨hinv, rfl⟩
    | Fault a =>
      simp only [memCheckOf] at hc
      simp only [mutOf, loadMut, ← hc, finalState_fault, WP.spec_ok]
      exact ⟨hinv, rfl⟩
  | Store addr n v =>
    simp only [addrOf, widthOf] at hA hw
    simp only
    step as ⟨n64, hn64⟩
    have hn : n64.val = n.val := by rw [hn64]; simp only [UScalar.cast_val_eq]; simp [UScalarTy.numBits]; omega
    step with memory_exception_spec mem addr n64 true A hA hinv as ⟨c, hc⟩
    simp only [ite_true, hn] at hc
    cases c with
    | Ok =>
      simp only [memCheckOf] at hc
      simp only [mutOf, storeMut, hc.symm, finalState_none]
      step as ⟨a32, ha32⟩
      step with store_spec mem a32 n v hinv h64 as ⟨m', hinv', hm'⟩
      step as ⟨i1, hi1⟩
      step with skip_spec (programOf prog) prog.mask (programOf_mask prog) i as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      refine ⟨hinv', ?_⟩
      simp [statusOf, next_eq, hi3, hi1, hi2, hm', writeN_congr _ _ (addr32 addr a32 A ha32 hA)]
    | Panic =>
      simp only [memCheckOf] at hc
      simp only [mutOf, storeMut, ← hc, finalState_panic, WP.spec_ok]
      exact ⟨hinv, rfl⟩
    | Fault a =>
      simp only [memCheckOf] at hc
      simp only [mutOf, storeMut, ← hc, finalState_fault, WP.spec_ok]
      exact ⟨hinv, rfl⟩

/-- `is_mem_instr` is true exactly on jam-lean's memory rows (`Spec.Pvm.isMemRow`), read through
    the instruction bridge. -/
theorem exec_mem_rows (ins : instr.Instr) :
    exec_mem.is_mem_instr ins = ok true ↔ isMemRow (Instr.toLean ins) = true := by
  cases ins with
  | RegImm op _ _ => cases op <;> simp [exec_mem.is_mem_instr, isMemRow, Instr.toLean, RegImmOp.toLean]
  | TwoRegImm op _ _ _ =>
    cases op <;> simp [exec_mem.is_mem_instr, isMemRow, Instr.toLean, TwoRegImmOp.toLean]
  | _ => simp [exec_mem.is_mem_instr, isMemRow, Instr.toLean]

end Refines.JamPvmExecMem
