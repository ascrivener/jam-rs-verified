import Bridge.JamPvm.Memory
import Bridge.Bytes

/-! # The memory-access trait: its contract and the page memory's relation

`jam_pvm::mem::Mem` is the memory a host-call handler sees. A Rust memory `m` *represents* a jam-lean
memory μ through a relation `R` chosen per instance:
- for the page memory, `memRel m μ := MemInv m ∧ memoryOf m = μ` (the existing bridge, exact);
- for the recompiler's native region, `MemRel` of the machine state (docs/recompiler-runtime.md §6).

`MemOK inst R` is the contract: every method of the instance is jam-lean's operation through `R`
and returns `ok`. `count_writable_pages` (for `b ≤ 2^20`) is the number of W pages among
$a, \dots, b - 1$, the count `grow_heap` needs (jam-lean's `hostGrowHeap`). A handler written against the trait is proved once for every instance meeting it
(`Bridge.Pvm.HostRefinesWith`). `R` is a relation, not a bridge function: it carries no computation,
and for the page memory it is the bridge `memoryOf` itself. -/

open Aeneas Aeneas.Std Result

namespace Bridge.Pvm

open jam_pvm

/-- The contract of a `Mem` instance through the representation relation `R`. -/
def MemOK {M : Type} (inst : mem.Mem M) (R : M → PVM.Memory → Prop) : Prop :=
  (∀ m μ a, R m μ → inst.read m a ⦃ v => byte v = μ.read a.val ⦄) ∧
  (∀ m μ a, R m μ → inst.readable m a ⦃ b => b = μ.readable a.val ⦄) ∧
  (∀ m μ a, R m μ → inst.writable m a ⦃ b => b = μ.writable a.val ⦄) ∧
  (∀ m μ a v, R m μ → inst.write m a v ⦃ m' => R m' (μ.write a.val (byte v)) ⦄) ∧
  (∀ m μ a p, R m μ →
    inst.set_page m a p ⦃ m' => R m' (μ.setPages (a.val / 4096) 1 (permOf p)) ⦄) ∧
  (∀ m μ (a b : U64), R m μ → b.val ≤ 2 ^ 20 →
    inst.count_writable_pages m a b ⦃ c =>
      c.val = (List.range (b.val - a.val)).countP fun k => μ.pages.get? (a.val + k) == some .write ⦄)

/-- The page memory represents `memoryOf m`, under its invariant. -/
def memRel (m : memory.Memory) (μ : PVM.Memory) : Prop := MemInv m ∧ memoryOf m = μ

end Bridge.Pvm
