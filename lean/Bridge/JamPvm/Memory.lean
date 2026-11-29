import Generated.JamPvm.Funs
import Spec.JamPvm.Memory

/-! # PVM memory: the Rust `Memory` ↔ jam-lean's `PVM.Memory`

The Rust holds RAM exactly as jam-lean does: octets by address and access modes by page index, each
in a `SortedMap` (a vector of entries with strictly ascending keys). `memoryOf` reads each map as
jam-lean's `Std.ExtTreeMap` through `ofList`, entry by entry. `ofList` forgets order and duplicates,
so this is the bridge rule's one exception: `memoryOf` is injective on memories whose maps have
strictly ascending keys (`MemInv`), and every Rust operation that builds or changes a memory is proved
to keep `MemInv` (`Refines/JamPvm/Memory.lean`). -/

open Aeneas Aeneas.Std

namespace Bridge.Pvm

open jam_pvm

/-- A page access mode: constructor to constructor. -/
def access : memory.Access → PVM.Access
  | .Read => .read
  | .Write => .write

theorem access_injective : Function.Injective access := by
  intro a b h; cases a <;> cases b <;> simp_all [access]

/-- An octet as jam-lean's `UInt8` (lossless: `b.val < 256`). -/
def byte (b : U8) : UInt8 := UInt8.ofNat b.val

theorem byte_toNat (b : U8) : (byte b).toNat = b.val := by
  simp only [byte, UInt8.toNat_ofNat]; exact Nat.mod_eq_of_lt (by scalar_tac)

theorem byte_injective : Function.Injective byte := by
  intro a b h
  have := congrArg UInt8.toNat h
  rw [byte_toNat, byte_toNat] at this
  exact UScalar.eq_of_val_eq this

/-- The entries of a Rust sorted map: keys as naturals, values through `f`. -/
def entriesOf {V β : Type} (f : V → β) (m : memory.SortedMap V) : List (Nat × β) :=
  m.entries.val.map fun p => (p.1.val, f p.2)

/-- A sorted map's invariant: its keys are strictly ascending. -/
def SortedInv {V : Type} (m : memory.SortedMap V) : Prop :=
  (m.entries.val.map fun p => p.1.val).Pairwise (· < ·)

theorem keys_entriesOf {V β : Type} (f : V → β) (m : memory.SortedMap V) :
    (entriesOf f m).map Prod.fst = m.entries.val.map fun p => p.1.val := by
  simp [entriesOf]

/-- A Rust sorted map as a `Std.ExtTreeMap`. -/
def mapOf {V β : Type} (f : V → β) (m : memory.SortedMap V) : Std.ExtTreeMap Nat β compare :=
  Std.ExtTreeMap.ofList (entriesOf f m) compare

/-- A Rust memory as jam-lean's $\mu$. -/
def memoryOf (m : memory.Memory) : PVM.Memory where
  bytes := mapOf byte m.bytes
  pages := mapOf access m.pages

/-- The invariant of a Rust memory: both maps have strictly ascending keys. -/
def MemInv (m : memory.Memory) : Prop := SortedInv m.bytes ∧ SortedInv m.pages

theorem entriesOf_injective {V β : Type} {f : V → β} (hf : Function.Injective f)
    {m m' : memory.SortedMap V} (h : entriesOf f m = entriesOf f m') : m = m' := by
  have hinj : Function.Injective (fun p : U32 × V => (p.1.val, f p.2)) := by
    intro p q hpq
    simp only [Prod.mk.injEq] at hpq
    exact Prod.ext (UScalar.eq_of_val_eq hpq.1) (hf hpq.2)
  have hv : m.entries.val = m'.entries.val := List.map_injective_iff.mpr hinj h
  cases m; cases m'
  simp only [memory.SortedMap.mk.injEq]
  exact alloc.vec.Vec.ext _ _ hv

theorem mapOf_injective_of_sorted {V β : Type} {f : V → β} (hf : Function.Injective f)
    {m m' : memory.SortedMap V} (h : SortedInv m) (h' : SortedInv m')
    (heq : mapOf f m = mapOf f m') : m = m' := by
  apply entriesOf_injective hf
  have e := congrArg Std.ExtTreeMap.toList heq
  unfold mapOf at e
  rwa [Spec.Pvm.toList_ofList_of_sorted _ (by rw [keys_entriesOf]; exact h),
    Spec.Pvm.toList_ofList_of_sorted _ (by rw [keys_entriesOf]; exact h')] at e

/-- `memoryOf` is injective on memories satisfying `MemInv`. -/
theorem memoryOf_injective_of_sorted {m m' : memory.Memory} (h : MemInv m) (h' : MemInv m')
    (heq : memoryOf m = memoryOf m') : m = m' := by
  have hb : mapOf byte m.bytes = mapOf byte m'.bytes := congrArg PVM.Memory.bytes heq
  have hp : mapOf access m.pages = mapOf access m'.pages := congrArg PVM.Memory.pages heq
  cases m; cases m'
  simp only [memory.Memory.mk.injEq]
  exact ⟨mapOf_injective_of_sorted byte_injective h.1 h'.1 hb,
    mapOf_injective_of_sorted access_injective h.2 h'.2 hp⟩

/-- $\varepsilon^\mu$ as jam-lean writes it: `none` is ▸, `some none` is ☇, `some (some a)` a fault at `a`. -/
def memCheckOf : memory.MemCheck → Option (Option Nat)
  | .Ok => none
  | .Panic => some none
  | .Fault a => some (some a.val)

theorem memCheckOf_injective : Function.Injective memCheckOf := by
  intro a b h
  cases a <;> cases b <;> simp_all [memCheckOf]
  exact UScalar.eq_of_val_eq h

end Bridge.Pvm
