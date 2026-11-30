import Recomp.Core.Isa

/-!
# Native layout and the PVM ↔ machine relation (docs/recompiler-core.md §2.2–2.3)

The relations play the role of bridges (CLAUDE.md, "Bridges are part of the claim"): each is a
projection with nothing computed, and `RelDeterminate` (an obligation of the core child) says
that a machine state determines the PVM state it represents, up to the paper's equality of RAM
on the 32-bit address space (`Equiv32`).
-/

namespace RecompilerCore

open PVM

/-! ## The paper's equality of RAM, on $\mathbb{N}_{2^{32}}$ -/

/-- Number of PVM pages in the 32-bit address space, 2^32 / 𝖹_P. -/
def numPages : Nat := 2 ^ 20

/-- $\mu = \nu$ as GP's $\mathbb{M}$ sees it: the same access mode on each of the 2^20 pages and
    the same octet at every index. jam-lean's `Memory.Equiv` also compares page entries at
    indices ≥ 2^20, which no index in $\mathbb{N}_{2^{32}}$ reaches (`readable`/`writable` are only asked
    about `i mod 2^32`); a flat native page table cannot hold them. -/
def Equiv32 (μ ν : Memory) : Prop :=
  (∀ k, k < numPages → μ.pages.get? k = ν.pages.get? k) ∧ ∀ i, μ.read i = ν.read i

/-! ## The native module and where it is placed -/

/-- What `compile` returns plus the bases the runtime chose (docs §2.2). Addresses are absolute
    here; the Rust module stores them relative to `codeBase` and the runtime adds the bases.

* `entryL i`: native entry for index `i` with ϱ̃ = ⊤ (no charge). `entryC i`: with ϱ̃ = ⊥ (charges
  ϱ^Δ(𝔏(i)) first). For an `i` that is not a valid instruction start of a valid blob, both are
  the panic stub (Ψ panics there before charging).
* `djumpTable k`: native target for 𝐣_k, i.e. `entryC 𝐣_k` if 𝐣_k ∈ ϖ, else the panic stub.
* `exitAddr`: the address the exit stubs return to (the trampoline's continuation). The model is
  never run past it.
* `callAddr`: the entry stub, which reads (ı, ϱ, ϱ̃, φ) from the context block. -/
structure Layout where
  code : List (BitVec 8)
  codeBase : BitVec 64
  memBase : BitVec 64
  permBase : BitVec 64
  ctxBase : BitVec 64
  djumpBase : BitVec 64
  djumpTable : List (BitVec 64)
  entryL : Nat → BitVec 64
  entryC : Nat → BitVec 64
  exitAddr : BitVec 64
  callAddr : BitVec 64

/-- The entry address for (ı, ϱ̃). -/
def Layout.entry (L : Layout) (ch : Bool) (i : Nat) : BitVec 64 :=
  if ch then L.entryL i else L.entryC i

/-- Addresses the emitted code may write: the 2^32-byte PVM region and the context block
    (`ctxWords` words). Everything else (code, page table, djump table, the rest of the address
    space) is read-only for the module. -/
def ctxWords : Nat := 20

/-- The context block's full size in words: the `ctxWords` = 20 the module may write, then the
    trampoline's saved stack pointer (word 20) and a spare word. `LayoutDisjoint` keeps every other
    region apart from all of them, so no region the module writes overlaps the trampoline's slot. -/
def ctxBlockWords : Nat := 22

def Layout.Writable (L : Layout) (a : BitVec 64) : Prop :=
  (a - L.memBase).toNat < 2 ^ 32 ∨ (a - L.ctxBase).toNat < 8 * ctxWords

/-! ## Encodings shared with the runtime (injective by construction) -/

/-- One permission byte per page: 0 = ∅, 1 = R, 2 = W. Shared with the runtime's page-table
    memory (docs §6, piece 4). -/
def permByte : Option Access → BitVec 8
  | none => 0
  | some .read => 1
  | some .write => 2

/-- The exit status as two words (kind, payload). -/
def statusWords : Status → BitVec 64 × BitVec 64
  | .cont => (0, 0)
  | .halt => (1, 0)
  | .panic => (2, 0)
  | .oog => (3, 0)
  | .fault a => (4, a.toBitVec)
  | .host h => (5, h.toBitVec)

/-- Context-block layout (word offsets): 0 kind, 1 payload, 2 ı, 3 ϱ, 4 ϱ̃, 5–17 φ_0…φ_12. -/
def Layout.ctxWord (L : Layout) (k : Nat) : BitVec 64 := L.ctxBase + BitVec.ofNat 64 (8 * k)

/-! ## The relations -/

variable (T : Target) (L : Layout)

/-- PVM register k is native register `regMap k`. -/
def RegsRel (s : T.isa.State) (φ : Regs) : Prop :=
  ∀ k : Fin 13, T.isa.gpr s (T.regMap k) = (φ.get k).toBitVec

/-- The PVM region holds μ byte for byte, and the page table holds μ's access modes. -/
def MemRel (s : T.isa.State) (μ : Memory) : Prop :=
  (∀ a, a < 2 ^ 32 → T.isa.readByte s (L.memBase + BitVec.ofNat 64 a) = (μ.read a).toBitVec) ∧
  (∀ k, k < numPages → T.isa.readByte s (L.permBase + BitVec.ofNat 64 k) = permByte (μ.pages.get? k))

/-- What never changes while the module runs: the code is installed, the djump table is in
    memory, the base registers (B, T, djump table, context block) hold their bases, and the
    target's configuration holds.
    Established by the (trusted) loader and entry trampoline; preserved by every template. -/
def Fixed (s : T.isa.State) : Prop :=
  T.isa.CodeAt s L.codeBase L.code ∧
  (∀ k (h : k < L.djumpTable.length),
    T.isa.readWord s (L.djumpBase + BitVec.ofNat 64 (8 * k)) = L.djumpTable[k]) ∧
  T.isa.gpr s T.memBaseReg = L.memBase ∧ T.isa.gpr s T.permBaseReg = L.permBase ∧
  T.isa.gpr s T.djumpBaseReg = L.djumpBase ∧ T.isa.gpr s T.ctxBaseReg = L.ctxBase ∧
  T.isa.gpr s T.exitReg = L.exitAddr ∧ T.Cfg s

/-- **AtPvm**: `s` is about to run PVM index `i` with gas, charged flag, registers and memory
    (ı, ϱ, ϱ̃, φ, μ). ϱ̃ is not stored: it is which of the two entries the pc is at. -/
def AtPvm (s : T.isa.State) (i : Nat) (gas : UInt64) (ch : Bool) (φ : Regs) (μ : Memory) : Prop :=
  Fixed T L s ∧ T.isa.pc s = L.entry ch i ∧ T.isa.gpr s T.gasReg = gas.toBitVec ∧
  RegsRel T s φ ∧ MemRel T L s μ

/-- **AtExit**: `s` is at the return address and the context block plus the PVM region read back
    as Ψ's result `r` = (ε, ı, ϱ, ϱ̃, φ, μ). -/
def AtExit (s : T.isa.State) (r : Result) : Prop :=
  Fixed T L s ∧ T.isa.pc s = L.exitAddr ∧
  T.isa.readWord s (L.ctxWord 0) = (statusWords r.status).1 ∧
  T.isa.readWord s (L.ctxWord 1) = (statusWords r.status).2 ∧
  T.isa.readWord s (L.ctxWord 2) = BitVec.ofNat 64 r.pc ∧
  T.isa.readWord s (L.ctxWord 3) = r.gas.toBitVec ∧
  T.isa.readWord s (L.ctxWord 4) = (if r.charged then 1 else 0) ∧
  (∀ k : Fin 13, T.isa.readWord s (L.ctxWord (5 + k.val)) = (r.regs.get k).toBitVec) ∧
  MemRel T L s r.mem

/-- **Called**: `s` is at the entry stub with (ı, ϱ, ϱ̃, φ) in the context block and μ in the
    region. This is what the Rust host loop sets up before each native call. -/
def Called (s : T.isa.State) (i : UInt64) (gas : UInt64) (ch : Bool) (φ : Regs) (μ : Memory) :
    Prop :=
  Fixed T L s ∧ T.isa.pc s = L.callAddr ∧
  T.isa.readWord s (L.ctxWord 2) = i.toBitVec ∧
  T.isa.readWord s (L.ctxWord 3) = gas.toBitVec ∧
  T.isa.readWord s (L.ctxWord 4) = (if ch then 1 else 0) ∧
  (∀ k : Fin 13, T.isa.readWord s (L.ctxWord (5 + k.val)) = (φ.get k).toBitVec) ∧
  T.isa.readWord s (L.ctxWord 18) = L.entry ch i.toNat ∧
  MemRel T L s μ

/-! ## Run segments: no early return, writes confined -/

/-- The first `n` steps from `s` never reach the return address (so the real CPU, which leaves
    the module at the first arrival there, runs exactly these steps) and write only the PVM
    region and the context block (the sandbox property). -/
def Segment (s : T.isa.State) (n : Nat) : Prop :=
  (∀ k, k < n → T.isa.pc (T.isa.run k s) ≠ L.exitAddr) ∧
  (∀ k, k ≤ n → ∀ a, ¬ L.Writable a → T.isa.readByte (T.isa.run k s) a = T.isa.readByte s a)

/-! ## Determinacy (the bridge-injectivity analogue). An obligation of the core child. -/

/-- A machine state represents at most one PVM state, up to `Equiv32` on memory. Requires
    `Target.WellFormed` and that `Layout` places the PVM region, page table and context block
    disjointly (`LayoutDisjoint`). -/
def RelDeterminate : Prop :=
  ∀ s i i' gas gas' ch ch' φ φ' μ μ',
    AtPvm T L s i gas ch φ μ → AtPvm T L s i' gas' ch' φ' μ' →
    L.entry ch i = L.entry ch' i' ∧ gas = gas' ∧ φ = φ' ∧ Equiv32 μ μ'

def ExitDeterminate : Prop :=
  ∀ s r r', AtExit T L s r → AtExit T L s r' →
    r.status = r'.status ∧ r.pc % 2 ^ 64 = r'.pc % 2 ^ 64 ∧ r.gas = r'.gas ∧
    r.charged = r'.charged ∧ r.regs = r'.regs ∧ Equiv32 r.mem r'.mem

/-- The return address lies outside the code, and the code does not wrap around 2^64. With the
    obligations' `CodeHas` hypotheses this is what lets a template show it never reaches
    `exitAddr` before its last step. Part of `LayoutSpec`. -/
def ExitOutsideCode : Prop :=
  L.codeBase.toNat + L.code.length ≤ 2 ^ 64 ∧ ¬ (L.exitAddr - L.codeBase).toNat < L.code.length

/-- The fixed regions do not overlap and do not wrap around 2^64. The context block counts with
    its full `ctxBlockWords` (22) words, not only the `ctxWords` the module may write. Chosen by the
    runtime; checked by a proved constructor (docs §4, H3). -/
def LayoutDisjoint : Prop :=
  L.memBase.toNat + 2 ^ 32 ≤ 2 ^ 64 ∧ L.permBase.toNat + numPages ≤ 2 ^ 64 ∧
  L.ctxBase.toNat + 8 * ctxBlockWords ≤ 2 ^ 64 ∧
  L.djumpBase.toNat + 8 * L.djumpTable.length ≤ 2 ^ 64 ∧
  L.codeBase.toNat + L.code.length ≤ 2 ^ 64 ∧
  -- pairwise disjoint intervals [base, base + size)
  List.Pairwise (fun (x y : Nat × Nat) => x.1 + x.2 ≤ y.1 ∨ y.1 + y.2 ≤ x.1)
    [(L.memBase.toNat, 2 ^ 32), (L.permBase.toNat, numPages), (L.ctxBase.toNat, 8 * ctxBlockWords),
     (L.djumpBase.toNat, 8 * L.djumpTable.length), (L.codeBase.toNat, L.code.length)]

end RecompilerCore
