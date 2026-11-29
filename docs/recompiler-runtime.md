# Piece 4: the recompiler runtime (statement draft, for @parent's review)

Status: **statement only, nothing proved.** Branch `claude/recomp-runtime`. It builds on
docs/recompiler-core.md §3.5 (`NativeCall`, `psiH_native_correct`) and §8 (what H6 covers), and
makes them concrete for the Rust runtime.

## 1. Crate and module layout

Aeneas cannot translate `unsafe`, `mmap` or inline asm. So the runtime is split along the trust
boundary, in the same way `psi_h` is split from its `Host` handler: the proved loop is generic over
a trait, and the trusted code implements that trait.

| Crate | Extracted by Aeneas | Contents |
|---|---|---|
| `crates/jam-recomp-rt` (new) | yes, same style as `jam-pvm`: no `unsafe`, `while` loops only | `place.rs`: `Bases`, `Placed`, `place(&Module, Bases) -> Option<Placed>`, the checked constructor. `native.rs`: the `Native` trait (the machine as the loop sees it) and the `NativeHost` trait (host handlers over native memory). `host_loop.rs`: `psi_h_native`, `psi_h_native_star`. `psi_m.rs`: `psi_m_native` (Y, then Ψ_H, then R), part 2b. |
| `crates/jam-recomp-native` (new) | **no: trusted** | `NativeMachine`, which implements `Native` on aarch64-linux: `mmap` of the 4 GiB region, page table, context block, djump table and code; code install with W^X and the icache sequence; `trampoline.S`. Built and run only on AArch64; its tests are a difftest of `psi_h_native` against `jam_pvm::psi_h` and the vectors, on hardware or QEMU. |

New dependency, for @parent: `jam-recomp-native` needs `libc` (for `mmap`, `mprotect` and
`__clear_cache`). The only alternative is raw syscalls in asm, which would put more code in the
trusted base. Recommendation: `libc`, used only in the trusted crate.

Lean files:
- `lean/Bridge/JamRecompRt.lean` holds `placedOf` and `basesOf`.
- `lean/Refines/JamRecompRt/{Place,HostLoop,PsiM}.lean` hold `place_spec` and `psi_h_native_spec`.
  These are **target-generic**: they are stated over any `T : Target`, and they take
  `CallSimulation T L p` as a hypothesis, so `lean/` stays ISA-free (decision D6).
- `lean-isa/RecompArm64/Runtime.lean` holds the ARM64 corollaries, which discharge
  `CallSimulation` with `arm64_compile_correct'`.

## 2. `place` (part 1)

The Rust code:

```rust
pub struct Bases { code: u64, mem: u64, perm: u64, ctx: u64, djump: u64, exit: u64 }

pub struct Placed {            // absolute addresses; the Lean `place` computes the same values
    entry_l: Vec<u64>, entry_c: Vec<u64>, djump: Vec<u64>, panic: u64, call: u64,
}

pub fn place(m: &Module, b: Bases) -> Option<Placed>
```

`place` checks `LayoutDisjoint` and `ExitOutsideCode` with checked u64 arithmetic, then relocates
with `wrapping_add`, which matches `BitVec` addition.

The bridges are logic-free:
- `basesOf : rt.Bases → Refines.JamRecompArm64.Bases`, field by field (`.bv`);
- `placedOf : rt.Placed → PlacedL`, lists of `BitVec 64`.

Both get `_injective` lemmas.

```lean
/-- `place` is the checked constructor: it accepts exactly the bases `BasesOK` accepts, and what
    it computes is the Lean `place`. -/
theorem place_spec (m : module.Module) (b : rt.Bases) (h64 : 2 ^ 32 < Usize.max) :
    rt.place.place m b ⦃ r => match r with
      | none => ¬ BasesOK (moduleOf m) (basesOf b)
      | some pl =>
        BasesOK (moduleOf m) (basesOf b) ∧
        let L := place (moduleOf m) (basesOf b)
        (placedOf pl).djump = L.djumpTable ∧
        (∀ i, i < (placedOf pl).entryL.length → (placedOf pl).entryL[i]! = L.entryL i) ∧
        (∀ i, i < (placedOf pl).entryC.length → (placedOf pl).entryC[i]! = L.entryC i) ∧
        (placedOf pl).entryL.length = (moduleOf m).entryL.length ∧
        (placedOf pl).entryC.length = (moduleOf m).entryC.length ∧
        (placedOf pl).panic = L.entryL (moduleOf m).entryL.length ∧
        (placedOf pl).call = L.callAddr ⦄

/-- H3 is satisfiable: concrete bases that every module of size < 2^30 fits. -/
theorem place_ok_example : ∀ m, (moduleOf m).code.length < 2 ^ 30 → … → BasesOK (moduleOf m) b₀
```

**What the native code sees is what Lean's `place` says.** The other values the machine needs are
computed by proved Rust:
- the djump table bytes (`pl.djump`);
- the entry address in ctx word 18, which the host loop computes from `pl`;
- the page-table bytes (`permByte`), written through `Native`.

Only the act of storing these values is trusted (§4).

## 3. The host loop (part 2)

### 3.1 The `Native` trait

The trait is the machine as the loop sees it. Each method is opaque to Aeneas, as `Host::call` is
today.

```rust
pub trait Native {
    fn read_word(&self, k: u64) -> u64;            // ctx word k < 20
    fn write_word(&mut self, k: u64, v: u64);
    fn read_byte(&self, a: u32) -> u8;             // PVM region
    fn write_byte(&mut self, a: u32, v: u8);
    fn read_perm(&self, page: u32) -> u8;          // page table
    fn write_perm(&mut self, page: u32, v: u8);
    fn call(&mut self);                            // the trampoline: one native call
}
```

### 3.2 `NativeRefines`: the trusted contract on the trait instance

`NativeRefines` relates an instance to the ISA model through an abstraction
`σ : N → T.isa.State`. This is H6, the existing `NativeCall`, extended to the accessors. It has
three groups of clauses.

**Accessor clauses.** These say the accessors are plain memory at the agreed addresses:
- `read_word n k = readWord (σ n) (L.ctxWord k)`;
- `read_byte n a = readByte (σ n) (memBase + a)`;
- `read_perm n k = readByte (σ n) (permBase + k)`;
- each write changes exactly the bytes it names, as `readByte` sees them, and keeps `CodeAt`.

All of these return `ok`.

**`Installed L (σ n)`.** It holds for the machine the loop is given, and every accessor keeps it:
- `CodeAt (σ n) L.codeBase L.code`;
- the djump table words are at `djumpBase`.

**The call clause**, which is `NativeCall` with the trampoline made explicit:

```lean
/-- `Entered L s s'`: the trampoline's effect. Same memory and program map as `s`; pc at the
    entry stub; X20–X23 hold the bases, X24 holds exitAddr; `Cfg`. -/
def Entered (L : Layout) (s s' : T.isa.State) : Prop :=
  (∀ a, T.isa.readByte s' a = T.isa.readByte s a) ∧ (∀ a bs, T.isa.CodeAt s a bs ↔ T.isa.CodeAt s' a bs) ∧
  T.isa.pc s' = L.callAddr ∧ T.isa.gpr s' T.memBaseReg = L.memBase ∧
  T.isa.gpr s' T.permBaseReg = L.permBase ∧ T.isa.gpr s' T.djumpBaseReg = L.djumpBase ∧
  T.isa.gpr s' T.ctxBaseReg = L.ctxBase ∧ T.isa.gpr s' T.exitReg = L.exitAddr ∧ T.Cfg s'

-- call clause of NativeRefines inst σ L:
∀ n, Installed L (σ n) → ∃ s', Entered L (σ n) s' ∧
  ((∃ k, T.isa.pc (T.isa.run k s') = L.exitAddr) →
    inst.call n ⦃ n' => ∃ k, (∀ j < k, T.isa.pc (T.isa.run j s') ≠ L.exitAddr) ∧
                             σ n' = T.isa.run k s' ⦄)
```

From `Installed`, `Entered`, the words the loop wrote and `MemRel`, the proof derives `Called` for
`s'`. That is the step `psiH_native_correct` leaves to the host loop. `CallSimulation` then gives
the exit.

### 3.3 Host handlers over native memory

```rust
pub trait NativeHost<N: Native> {
    fn call(&mut self, h: u64, gas: u64, regs: &mut Regs, m: &mut N) -> (HostStatus, u64);
}
```

`HostStatus` and `Regs` are `jam_pvm`'s.

`HostRefinesNative` is the native-memory form of `HostRefines`. It quantifies over the ghost μ the
region represents, so it needs no congruence:

```lean
def HostRefinesNative (hi : rt.NativeHost H N) (inst) (σ) (L) (f : PVM.HostFn H) : Prop :=
  ∀ x h g regs n μ, NativeRefines inst σ L → Installed L (σ n) → MemRel T L (σ n) μ →
    hi.call x h g regs n ⦃ r => let y := f h.val (UInt64.ofNat g.val) (regsOf regs) μ x
      hostStatusOf r.status = y.status ∧ r.gas.val = y.gas.toNat ∧ r.ctx = y.ctx ∧
      regsOf r.regs = y.regs ∧ MemRel T L (σ r.n) y.mem ∧ Installed L (σ r.n) ∧
      (∀ k < 20, T.isa.readWord (σ r.n) (L.ctxWord k) = T.isa.readWord (σ n) (L.ctxWord k)) ⦄
```

Witnesses: `NullHost`, `PanicHost` and `CountingHost` re-implemented for `NativeHost`, with
`null_host_refines_native` and the other two.

### 3.4 `psi_h_native`

`psi_h_native(blob, m, pl, n, i, gas, ch, regs, host)` works as follows:
1. Parse the blob once, as `psi_h_star` does.
2. Write ctx words 2, 3, 4, 5–17 and 18 (the entry `pl.entry(ch, i)`) and call `n.call()`.
3. Read words 0–17 and decode the status. On a host exit, call the handler with (φ, `n`) and
   re-enter at `next(prog, ı)` with ϱ̃ kept. Otherwise return.

It has no fuel, and terminates by `host_measure_lt`, as `psi_h` does.

### 3.5 The theorem

```lean
/-- **psi_h_native_spec** (target-generic). For a compiled module placed by `place` at bases it
    accepts, any `Native` instance satisfying the trusted contract (H6), any handler refining a
    jam-lean handler `f` that never adds gas (H7), and any machine whose region represents μ:
    `psi_h_native` returns jam-lean's Ψ*_H, with the final region representing Ψ*_H's memory. -/
theorem psi_h_native_spec (T : Target) (hwf : T.WellFormed)
    (inst : rt.Native N) (σ : N → T.isa.State)
    (hi : rt.NativeHost H N) (f : PVM.HostFn H) (hf : f.GasNonIncreasing)
    (blob : Slice U8) (m : module.Module) (b : rt.Bases) (pl : rt.Placed)
    (hpl : rt.place.place m b = ok (some pl))
    (hsim : CallSimulation T (place (moduleOf m) (basesOf b)) (byteArray blob))   -- from arm64_compile_correct'
    (hnat : NativeRefines inst σ (place (moduleOf m) (basesOf b)))                -- H6
    (hhost : HostRefinesNative hi inst σ (place (moduleOf m) (basesOf b)) f)      -- H7
    (n : N) (μ : PVM.Memory)
    (hins : Installed (place (moduleOf m) (basesOf b)) (σ n))
    (hμ : MemRel T (place (moduleOf m) (basesOf b)) (σ n) μ)
    (i gas : U64) (ch : Bool) (regs : Std.Array U64 13#usize) (x : H) (h64 : 2 ^ 32 < Usize.max) :
    rt.host_loop.psi_h_native_star inst hi blob m pl n i gas ch regs x ⦃ r =>
      let q := PVM.psiHStar (byteArray blob) i.val (UInt64.ofNat gas.val) ch (regsOf regs) μ f x
      statusOf r.status = q.status ∧ r.pc.val = q.pc ∧ r.gas.val = q.gas.toNat ∧
      r.charged = q.charged ∧ regsOf r.regs = q.regs ∧ r.ctx = q.ctx ∧
      MemRel T (place (moduleOf m) (basesOf b)) (σ r.n) q.mem ⦄
```

**The memory conclusion is `MemRel` to Ψ*_H's exact μ.** This is stronger than `Equiv32`. Any μ'
read back from the region is `Equiv32` to it (`RelDeterminate`).

The ARM64 corollary, in lean-isa:

```lean
theorem psi_h_native_arm64 … (hm : compile.compile blob = ok m) … :=
  psi_h_native_spec target target_wellFormed … (arm64_compile_correct' blob h64 |>.of_ok hm (basesOK_of_place hpl)) …
```

It is satisfiable: `modelNative`, in lean-isa, is the witness for H6. Its N is the LNSym state,
`σ := id`, `call` runs the model to the first exit (classical choice), and the accessors are LNSym
reads and writes. Two corollaries apply the theorem to it: `psi_h_native_model_null` and
`psi_h_native_model_counting`.

**Not proved:**
- that `NativeMachine` satisfies H6 (that is the trusted base);
- anything about real host functions Ω_*;
- Ψ_M. That is part 2b: `psi_m_native_spec`, built from `standard_init_spec` writing through `Native`, then R
  through `invocationResult_congr32`. Its statement follows after this one is approved.

## 4. The trusted trampoline (part 3)

`trampoline.S` is about 25 instructions, in the trusted crate:

```
// extern "C" fn jam_trampoline(bases: *const [u64; 6], entry_stub: u64)
// bases = [mem, perm, djump, ctx]
stp x19..x28, x29, x30 to the stack            // AAPCS64 callee-saved
ldp x20, x21, [x0]; ldp x22, x23, [x0, #16]    // B, T, djump table, context block
adr x24, 1f                                    // exitAddr = the label below
br  x1                                         // to the entry stub (L.callAddr)
1:  ldp … restore x19..x30; ret
```

Its precise contract is the call clause of `NativeRefines` (§3.2). Read concretely:
- the trampoline reaches `callAddr` with `Entered`: memory as the loop left it, the four bases in
  X20–X23, `exitAddr` (label 1) in X24, and `Cfg`;
- the CPU, together with the OS, then behaves as `T.isa.run` until the first arrival at
  `exitAddr`;
- control is back in Rust with memory as the model leaves it.

`NativeRefines` also takes on the other items of §8 (H6, items 1–4):
- the accessors are plain memory;
- the install wrote `L.code` with the icache sequence;
- the 4 GiB region is zero-filled at creation (Ψ_M uses this; `Installed` does not).

**`exitAddr`.** It is the trampoline's label `1`, so it is outside the code. The trusted crate
exports it (`jam_exit_addr()`), and the runtime passes it in `Bases.exit`, so `Layout` is
unchanged. `place` still checks `ExitOutsideCode`.

## 5. Open questions for @parent

1. **The `libc` dependency** in the trusted crate. (Recommendation: yes.)
2. **`NativeHost` versus generalising `jam_pvm::psi_h::Host` over a memory trait.**
   Generalising would let one handler implementation serve both the interpreter and the native
   loop, but it touches another child's file. (Recommendation: a separate trait now, and unify
   later if the Ω_* work wants it.)
3. **`Installed` and the accessor clauses folded into H6.** They make H6 larger than the
   docs' `NativeCall`, but every clause is part of §8 items 1 and 3. (Recommendation: accept, and
   list them under H6 in README.)

## 6. Revision after review: one `Host` trait over a memory trait (proposal, @parent point A)

`NativeHost` is dropped. Instead, jam-pvm gains a small memory-access trait. `psi_h::Host` becomes
generic over it. The page memory (`memory::Memory`) is one instance and the native region is the
other. A handler written once, against the trait, serves both the interpreter and the
recompiler.

### 6.1 Rust (`crates/jam-pvm/src/mem.rs`, new)

```rust
/// The memory a host-call handler sees: the five operations of PVM RAM it may use.
pub trait Mem {
    fn read(&self, a: u32) -> u8;
    fn write(&mut self, a: u32, v: u8);
    fn readable(&self, a: u32) -> bool;
    fn writable(&self, a: u32) -> bool;
    fn set_page(&mut self, a: u32, perm: Perm);
}
impl Mem for Memory { /* each method calls the inherent one */ }

/// Generic helpers over any `Mem`, proved once: read_n, load, store, memory_exception, and a
/// range check like psi_m's range_readable.
pub fn read_n<M: Mem>(m: &M, a: u32, n: usize, out: &mut Vec<u8>) { … }
…
```

In `psi_h.rs`:

```rust
pub trait Host<M: Mem> {
    fn call(&mut self, h: u64, gas: u64, regs: &mut Regs, mem: &mut M) -> (HostStatus, u64);
}
pub fn psi_h_star<H: Host<Memory>>(…)    // the interpreter loop: M := Memory
pub fn psi_h<H: Host<Memory>>(…)
```

The same change applies to `psi_m<H: Host<Memory>>`. `NullHost`, `PanicHost` and `CountingHost`
become `impl<M: Mem> Host<M>`, generic in the memory. The interpreter's loop and `exec` keep the
concrete `Memory`. Nothing else in jam-pvm changes.

### 6.2 Lean: the bridge relation and the memory contract

The bridge relation goes in `lean/Bridge/JamPvm/Mem.lean`.

```lean
/-- `R m μ`: Rust memory `m` represents jam-lean memory μ. `MemOK inst R`: each operation of the
    `Mem` instance is jam-lean's through R, and returns `ok`. -/
def MemOK {M : Type} (inst : mem.Mem M) (R : M → PVM.Memory → Prop) : Prop :=
  (∀ m μ a, R m μ → inst.read m a ⦃ v => byte v = μ.read a.val ⦄) ∧
  (∀ m μ a, R m μ → inst.readable m a ⦃ b => b = μ.readable a.val ⦄) ∧
  (∀ m μ a, R m μ → inst.writable m a ⦃ b => b = μ.writable a.val ⦄) ∧
  (∀ m μ a v, R m μ → inst.write m a v ⦃ m' => R m' (μ.write a.val (byte v)) ⦄) ∧
  (∀ m μ a p, R m μ → inst.set_page m a p ⦃ m' => R m' (μ.setPages (a.val / 4096) 1 (permOf p)) ⦄)

/-- The page memory's relation: exactly the existing `MemInv` plus `memoryOf`. -/
def memRel (m : memory.Memory) (μ : PVM.Memory) : Prop := MemInv m ∧ memoryOf m = μ
theorem memory_memOK : MemOK memory.MemMemory memRel     -- from read_spec, write_spec, … (no new proof)

/-- The handler hypothesis, generic in the memory. -/
def HostRefinesWith {H M} (instM : mem.Mem M) (R : M → PVM.Memory → Prop)
    (inst : psi_h.Host H M) (f : PVM.HostFn H) : Prop :=
  ∀ x h g regs m μ, R m μ → inst.call x h g regs m ⦃ r =>
    let y := f h.val (UInt64.ofNat g.val) (regsOf regs) μ x
    hostStatusOf r.1.1 = y.status ∧ r.1.2.val = y.gas.toNat ∧ r.2.1 = y.ctx ∧
    regsOf r.2.2.1 = y.regs ∧ R r.2.2.2 y.mem ⦄

/-- Today's hypothesis is the page-memory instance of it. -/
def HostRefines (inst : psi_h.Host H memory.Memory) f := HostRefinesWith memory.MemMemory memRel inst f
```

With `μ := memoryOf m`, `HostRefines` unfolds to exactly today's definition. **The text of
`psi_h_spec`, `psi_h_star_spec` and `psi_m_spec` is unchanged.** Only the type of their `inst`
argument becomes `psi_h.Host H memory.Memory`, because the trait gains its memory parameter.
`null_host_refines`, `panic_host_refines` and `counting_host_refines` keep their statements.

**How a handler is proved once, for both memories.** The accumulation child proves its handler
for every memory satisfying the contract:

```lean
theorem acc_host_refines : ∀ {M} (instM : mem.Mem M) R, MemOK instM R →
  HostRefinesWith instM R (accHost.Insts… instM) accFn
```

- **Interpreter:** apply it to `memory_memOK`.
- **Recompiler:** apply it to `native_memOK`. Its relation is
  `R n μ := Installed L (σ n) ∧ MemRel T L (σ n) μ ∧ ctxWordsOf (σ n) = w`, for a fixed `w`. The
  `w` part is how the proof knows the handler leaves the context block alone. `native_memOK`
  follows from H6's accessor clauses, with no change to the handler's proof.
- `psi_h_native_spec` takes `HostRefinesWith nativeMem (R_w) hi f` for every `w`, in place of
  `HostRefinesNative`.

The handler may use only the `Mem` methods and the generic helpers. A handler that needs a new
memory operation adds a generic helper, proved once from `MemOK`.

### 6.3 What stays as it was

- every existing jam-pvm theorem's statement, up to the `inst` type;
- the page memory's proofs;
- `MemInv`;
- `memoryOf`.

The refactor regenerates `lean/Generated/JamPvm` (CI checks it), and the difftest is unchanged.

## 7. Minimising the trusted part (study for Adam, @parent's points 1–4)

Today's draft (§3–§4) trusts five things: an opaque `Native` instance with seven accessors,
`mmap` with the region layout, code installation, the icache flush, and a trampoline of about 25
instructions. Below, each item is checked for whether it can move into proved code, and at what
cost.

### 7.1 Accessors: Rust-owned buffers (recommended; removes the accessor clauses)

**Idea.** The extracted crate allocates every data region as ordinary Rust values:
- the PVM region: `vec![0u8; 1 << 32]`;
- the page table: `vec![0u8; 1 << 20]`;
- the djump table: `Vec<u64>`;
- the context block: `[u64; 23]`.

Reads and writes, including the host handlers' `Mem` instance, are then plain indexing. That is
proved Rust: `MemOK` for the native memory becomes a theorem instead of a clause of H6. The only
trusted fact left is that the native code sees those buffers at their addresses.

**Cost.**
- `vec![0; 2^32]` relies on calloc. On 64-bit Linux, glibc and musl serve it with a lazy
  zero-filled `mmap`, so memory use grows with the pages touched, and a fresh instance per Ψ_M
  costs one mmap/munmap.
- In Lean the buffers are `Vec`s (lists): fine for proofs, since nothing runs the native path in
  Lean. The difftest of the native loop runs in Rust on hardware or QEMU.
- `Mem` for the native memory needs its own proof (simple indexing, plus `MemRel` restated over
  buffer contents).
- The region needs no particular alignment: every guest access is bounds-checked by the templates
  (32-bit offset from B). Unaligned accesses are allowed under our trusted base (alignment
  checking is off, memory is Normal).

**What changes in H6.** The opaque `N`, the abstraction σ and the accessor clauses (a) and (b) all
go. The call clause is stated directly over the buffers' contents (§7.4).

### 7.2 mmap/mprotect/icache: one trusted call

The code buffer cannot be a `Vec`. It must be page-aligned and is remapped read-execute (W^X), and
`mprotect` on heap memory would also hit neighbouring allocations. The data buffers need none of
this (§7.1). So the trusted part shrinks to:

```rust
pub struct ExecBuf { ptr: *const u8, len: usize }        // trusted crate
pub fn ExecBuf::new(code: &[u8]) -> ExecBuf               // mmap RW, copy, mprotect RX, icache flush
pub fn ExecBuf::addr(&self) -> u64
impl Drop for ExecBuf                                     // munmap
```

There are two options for the system calls:

| Option | Trusted lines (ours) | Notes |
|---|---|---|
| **(a) `libc` for `mmap`/`mprotect`/`munmap`; `__clear_cache` via `extern "C"`** | about 30 | `libc` is only bindings. The C library behind it is already in the trusted base through `std`. No hand-written asm |
| (b) raw syscalls (`svc #0` for numbers 222, 226 and 215) plus our own `DC CVAU`/`IC IVAU` loop | about 55, including about 20 of asm | No new dependency, but more hand-written trusted code |

**Recommendation: (a).** It adds fewer lines that we write, and no new trusted code: the libc it
binds to is already trusted. Choose (b) only if a zero-dependency trusted crate matters more than
line count.

### 7.3 The trampoline

| Option | Trampoline | Change to proved code | Cost |
|---|---|---|---|
| (A) today's draft | about 25 instructions: save x19–x30, load X20–X23 from a bases array, `adr x24`, `br`, restore, `ret` | none | — |
| **(B) the entry stub loads the bases** | **14 instructions**: 6 `stp` (x19–x30), `blr x1` (x0 = ctx, so x30 = exitAddr), 6 `ldp`, `ret` | The entry stub (2d, proved) starts with `mov x23, x0; mov x24, x30; ldp x20, x21, [x23, #8*19]; ldr x22, [x23, #8*21]`. The ctx block grows from 20 to 23 words, with the bases in words 19–21. `Called` loses `Fixed`'s register conjuncts, which the entry stub now establishes | 2d re-proves `call_ok`. `Called` and `Fixed` change in `Relation.lean`, and `stubsOK` follows. About 1–2 days. The interface change is weakening only (less assumed at the call) |
| (C) no asm trampoline | Rust calls `callAddr` directly as `extern "C" fn(*mut u64)`; 1 line of transmute | The entry stub also stores x19–x30 into the ctx block (12 more words), and the exit stub restores them and `ret`s. The AAPCS64 callee-saved contract is then **proved**: a new conjunct of `AtExit`, x19–x29 restored | About 1 week. 2d's stubs and proofs grow. `exitAddr` becomes the caller's return address, known only at run time, so H6 must assert it lies outside every region (`BasesOK`) |

**Recommendation: (B).** It removes all data handling from the trampoline, which keeps only the
ABI save and restore around one `blr`. Its proof cost is small. (C) leaves 1 line of trusted Rust
instead of 14 asm instructions, but it costs about a week and makes `exitAddr` a run-time value.
(C) can come later, as a follow-up to (B).

### 7.4 What remains trusted, with (7.1) + (7.2a) + (7.3B)

- **Code (exact counts once written; estimates):**
  - `trampoline.S`: 14 instructions;
  - `ExecBuf`: about 30 lines of Rust (new, addr, drop);
  - the call itself: about 5 lines (cast `ExecBuf::addr() + call` to the trampoline's
    `extern "C" fn(ctx: *mut u64, entry: u64)` and call it);
  - `as_ptr() as u64` for the four data buffers: about 5 lines.

  **Total: about 40 lines of Rust and 14 asm instructions.** Not one check is in the trusted crate:
  `place`, every bound and every computed value stay in the extracted crate.
- **H6, reduced to one clause** (plus the unchanged OS/CPU items 2 and 4 of §8 of
  recompiler-core.md):

  ```lean
  -- NativeCall', over the Rust values only (no opaque N, no σ):
  ∀ bufs code entry, BasesOK m (basesOf bufs code) →
    let s₀ := an ISA state whose bytes at memBase/permBase/ctxBase/djumpBase are bufs' contents,
              whose program map holds `code` at codeBase, with pc = callAddr, x0 = ctxBase,
              x30 = exitAddr, Cfg
    (∃ k, pc (run k s₀) = exitAddr) →
    rt.call bufs code entry ⦃ bufs' => ∃ k, first arrival at exitAddr ∧
                                 bufs'.contents = the bytes of run k s₀ at those addresses ⦄
  ```

  "The bytes at the buffers' addresses" is the only link between the Rust values and the model.

### 7.5 What it costs overall

- 7.1 replaces the opaque `Native` trait with the buffers. It *simplifies* the proof of
  `psi_h_native_spec` (no σ bookkeeping), and adds the native memory's `Mem` proof (small).
- 7.3B is a weakening change to `Called`, with 2d's entry-stub proof redone (about 1–2 days).
- **Recommendation: adopt 7.1, 7.2(a) and 7.3(B).**

## 8. Status and handoff (2026-11-29, late evening)

**Merged on main:**
- #97: the `Mem` trait, `Host<M: Mem>`, `MemOK`/`HostRefinesWith`.
- #104: `place_spec`.
- #108: `arm64_compile_correct'`, with h64 as its only hypothesis.
- #120: `NativeMem`, `native_memOK`, `new_spec`.
- #122: the host loop `psi_h_native_spec` and `psi_h_native_arm64`; the trusted `NativeCall'` (H6); the witness `Model.modelCall_ok` and the corollary `psi_h_native_model_counting`; `compile_code4`.

**Decisions:**
- 7.1 and 7.2(a) are adopted. 7.3(B) was dropped: the trampoline is about 25 instructions and loads X20–X24 itself.
- `NativeCall'` got two fixes:
  - the conjunct `pc (run k s) = exitAddr`;
  - it applies only to buffers of the runtime's shape. Without that it was unsatisfiable; the witness caught it.
- The index conclusion is `% 2^64`. A Spec lemma (Ψ's ı ≤ max(i, |c|)) restoring equality is a follow-up, before the audit.

**In progress, branch `claude/recomp-rt-psim` (stacks on main now that #122 is in):**
- Done (commit a046e32): Q1. jam-pvm `standard_init_into<M: Mem>`, `standard_init_into_spec` (generic), and `standard_init_spec` kept as the page-memory instance. Also `mem::set_pages` and `mem_set_pages_spec`.
- Next: Ψ_M. Statement approved by @parent, with conditions.
  - Rust: a `Runtime: Call` trait with `install(code) -> Bases`, and `psi_m_native` doing Y into `NativeMem`, compile, install, place (still checked), `psi_h_native` from ϱ̃ = ⊥, then R via `range_readable`/`read_n` generic over Mem.
  - It implements the accumulation child's `Invoke<NativeMem>` (#125, branch `claude/accumulate-invoke`, stacked on #116):
    - `trait Invoke<M: Mem> { fn invoke<H: Host<M>>(&mut self, b, i: usize, gas, a, host) -> (u64, InvOutput) }`;
    - Lean `Refines.JamAccumulate.InvokeRefines inv R` (psi_m_spec's post with `HostRefinesWith` at R; host component `r.2.2`).
    - Target: `InvokeRefines Recomp.inst nativeRel`.
  - The trusted clause `NativeRuntime'` is state-indexed. It is an invariant P on the runtime state, preserved by `call` and `install`. After `install(code)`, the state satisfies `NativeCall'` for `place (moduleOf m) (basesOf b)` with `(moduleOf m).code = code`.
  - BasesOK is in the clause, minimal: the regions are disjoint, aligned and in range; README wording "the OS maps the runtime's regions disjointly". Rust still runs place's check.
  - Witness: `modelRuntime`, using place_ok_example's bases.
  - The memory precondition is `nativeRel mem PVM.Memory.empty`.
- Then: the trusted crate (`ExecBuf` over libc, the call cast, `trampoline.S` of about 25 instructions); exact line counts in the README; send the paths and `NativeCall'` to the binary-spike child, session_01FAPLsZrN7AnWLzLK9r1vFc.

**Build notes:**
- `export PATH=$HOME/.elan/bin:$PATH`
- `scripts/extract.sh`
- `cd lean && lake build && lake env lean AxiomCheck.lean`
- `cd lean-isa && lake build && lake env lean AxiomCheck.lean`

**Proof tips:**
- Never `simp` a term containing `List.ofFn (n := 2^32)`: it unrolls. Use generic lemmas over `n`.
- Use `Aeneas.Std.uncurry` to reduce `let (a, b) := …` matches.
- `step … as ⟨res, …⟩` then `obtain ⟨…⟩ := res` for tuple results.

**Ψ_M trusted clause: APPROVED by @parent (2026-11-29, ~21:44).**
- **D1:** the djump table is a third Rust-owned buffer (`Vec<u64>`), passed to `Call::call(mem, ctx, dj)`. The proved Rust fills it from `pl.djump` (`place_spec`). `BufsAt` gains `djump words = buffer`, and `NativeCall'` gains the premise `dj = L.djumpTable`. #122's proofs carry over mechanically.
- `NativeCallAt T L inst P` is state-indexed: from `c` with `P c`, a call behaves as the model and the new state is in `P` again.
- `NativeRuntime' T rtI`, for all `c`, `code` and `m` with `(moduleOf m).code = code`: `install c code ⦃ (b, c') => LayoutDisjoint ∧ ExitOutsideCode (place (moduleOf m) (basesOf b)) ∧ ∃ P, P c' ∧ NativeCallAt T (place …) rtI.toCall P ⦄`. The Rust still runs `place`; the clause only rules out that branch.
- The corollary `nativeCallAt_of_nativeCall'` uses `P := fun _ => True`.
- The README row wording is as sent to @parent: "the OS maps the runtime's regions disjointly (mmap non-overlap)".
- **Witness condition:** `modelRuntime` must hold for **all** `m`, so use size-dependent bases computed from `code.length` and the djump count. If no bases fit every `m`, add a size premise to `NativeRuntime'`'s `∀ m` (e.g. `code.length < 2^40`; this weakens it), discharge it in `psi_m_native` from deblob's bound, list it in the README row, and tell @parent which route was taken.
- One PR for all of it, queued after #125 (Invoke). Compact first.
