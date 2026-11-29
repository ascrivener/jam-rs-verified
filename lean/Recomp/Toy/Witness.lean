import Recomp.Core.Simulation
import Recomp.Core.Determinacy
import Spec.Recomp.Congr
import Spec.JamPvm.PsiBounds
import Mathlib.Tactic.IntervalCases

/-!
# A toy target: the core obligations are satisfiable (CLAUDE.md, "Hypotheses must be honest")

`core_simulation_holds` assumes the per-index obligations `ChargeOK`, `InstrOK` and
`PanicEntryOK`. This file gives, for every blob `p`, a target and a placed layout that meet them,
and applies the theorem to it (`toy_simulation`, `toy_psi`). So the core theorem is not vacuous.

**The toy machine is a PVM-level pseudo-ISA.** It is a witness, not a recompiler. Its state holds
a pc, 32 registers, a jam-lean `Memory` (seen through `readByte` as the PVM region and the page
table), a context block and the rest of the address space. One step decodes (ı, ϱ̃) from the pc
(`entryL i = 2i + 1`, `entryC i = 2i`) and performs jam-lean's gas stage or gas-free step, writing
the context block and jumping to `exitAddr` on an exit. The real witness is the ARM64 instance
(pieces 2, 3 and 5 of docs/recompiler-core.md).

The proofs use the Spec layer only: `Spec.Recomp.freeStep_agree32` (the machine holds μ only up
to GP's equality of RAM), `Spec.Recomp.freeStep_pages` (Ψ₁ never changes page modes, so the page
table is never written), `Spec.Pvm.GasCharge.chargeGas_eq`, `Spec.Pvm.deblob_lt` and
`Spec.Pvm.PsiBounds.deblob_code_le`.
-/

namespace RecompilerCore.Toy

open PVM

/-! ## The machine -/

structure State where
  pc : BitVec 64
  gpr : Fin 32 → BitVec 64
  mem : Memory
  ctx : Nat → BitVec 64
  rest : BitVec 64 → BitVec 8

def memB : BitVec 64 := 0
def permB : BitVec 64 := BitVec.ofNat 64 (2 ^ 32)
def ctxB : BitVec 64 := BitVec.ofNat 64 (2 ^ 33)
def djB : BitVec 64 := BitVec.ofNat 64 (2 ^ 34)
def codeB : BitVec 64 := BitVec.ofNat 64 (2 ^ 35)
def panicA : BitVec 64 := BitVec.ofNat 64 (2 ^ 62)
def exitA : BitVec 64 := BitVec.ofNat 64 (2 ^ 63)

/-- Indices up to 2^40 are encoded in the pc; beyond, deblob always fails (|𝐜| ≤ 2^25). -/
def entryL (i : Nat) : BitVec 64 := if i < 2 ^ 40 then BitVec.ofNat 64 (2 * i + 1) else panicA
def entryC (i : Nat) : BitVec 64 := if i < 2 ^ 40 then BitVec.ofNat 64 (2 * i) else panicA

def layout : Layout where
  code := []
  codeBase := codeB
  memBase := memB
  permBase := permB
  ctxBase := ctxB
  djumpBase := djB
  djumpTable := []
  entryL := entryL
  entryC := entryC
  exitAddr := exitA
  callAddr := panicA

/-- The PVM region (μ's octets), the page table (μ's modes), the context block (words, little
    endian), and the rest. The region tests are `Layout.Writable`'s own. -/
def readByte (s : State) (a : BitVec 64) : BitVec 8 :=
  if (a - memB).toNat < 2 ^ 32 then (s.mem.read (a - memB).toNat).toBitVec
  else if (a - permB).toNat < numPages then permByte (s.mem.pages.get? (a - permB).toNat)
  else if (a - ctxB).toNat < 8 * ctxWords then
    (s.ctx ((a - ctxB).toNat / 8)).extractLsb' (8 * ((a - ctxB).toNat % 8)) 8
  else s.rest a

def gasReg : Fin 32 := 13

/-- The registers φ held in X0–X12. -/
def regsOf (s : State) : Regs := Vector.ofFn fun k : Fin 13 => UInt64.ofBitVec (s.gpr ⟨k, by omega⟩)

def gasOf (s : State) : UInt64 := UInt64.ofBitVec (s.gpr gasReg)

def setPvm (s : State) (pc : BitVec 64) (gas : UInt64) (φ : Regs) (μ : Memory) : State :=
  { s with
    pc := pc, mem := μ,
    gpr := fun r => if h : r.val < 13 then (φ.get ⟨r.val, h⟩).toBitVec
      else if r = gasReg then gas.toBitVec else s.gpr r }

def ctxOf (r : Result) (old : Nat → BitVec 64) (k : Nat) : BitVec 64 :=
  if k = 0 then (statusWords r.status).1
  else if k = 1 then (statusWords r.status).2
  else if k = 2 then BitVec.ofNat 64 r.pc
  else if k = 3 then r.gas.toBitVec
  else if k = 4 then (if r.charged then 1 else 0)
  else if h : 5 ≤ k ∧ k < 18 then (r.regs.get ⟨k - 5, by omega⟩).toBitVec
  else old k

def exitWith (s : State) (r : Result) : State :=
  { s with pc := exitA, mem := r.mem, ctx := ctxOf r s.ctx }

/-- At a no-charge entry: the gas-free step `f` of the instruction at `i`. -/
def instrStep (s : State) (P : Program) (i : Nat) (f : Status × Nat × Regs × Memory) : State :=
  match f.1 with
  | .cont => setPvm s (layout.entry (!isTerminator (P.zeta i)) f.2.1) (gasOf s) f.2.2.1 f.2.2.2
  | .halt => exitWith s ⟨.halt, 0, gasOf s, false, f.2.2.1, f.2.2.2⟩
  | .panic => exitWith s ⟨.panic, 0, gasOf s, false, f.2.2.1, f.2.2.2⟩
  | ε => exitWith s ⟨ε, i, gasOf s,
      !(isTerminator (P.zeta i) && Program.Status.continuesOrHost ε), regsOf s, s.mem⟩

/-- At a charging entry: Ψ₁'s gas stage. -/
def chargeStep (s : State) (P : Program) (i : Nat) : State :=
  if (P.chargeGas i (gasOf s) false).1 = .cont then
    setPvm s (entryL i) (P.chargeGas i (gasOf s) false).2.1 (regsOf s) s.mem
  else exitWith s ⟨.oog, i, gasOf s, false, regsOf s, s.mem⟩

/-- One step: decode (ı, ϱ̃) from the pc, then the gas stage or the gas-free step. -/
noncomputable def step (p : ByteArray) (s : State) : State :=
  if s.pc = exitA then s
  else if s.pc = panicA then exitWith s ⟨.panic, 0, gasOf s, false, regsOf s, s.mem⟩
  else
    match deblob p (s.pc.toNat / 2) with
    | none => exitWith s ⟨.panic, 0, gasOf s, false, regsOf s, s.mem⟩
    | some P =>
      if s.pc.toNat % 2 = 1 then
        instrStep s P (s.pc.toNat / 2) (P.freeStep (s.pc.toNat / 2) (regsOf s) s.mem)
      else chargeStep s P (s.pc.toNat / 2)

noncomputable def isa (p : ByteArray) : Isa where
  State := State
  Reg := Fin 32
  step := step p
  pc := State.pc
  gpr := State.gpr
  readByte := readByte
  CodeAt := fun _ _ _ => True

noncomputable def target (p : ByteArray) : Target where
  isa := isa p
  regMap := fun k => ⟨k, by omega⟩
  gasReg := gasReg
  memBaseReg := (14 : Fin 32)
  permBaseReg := (15 : Fin 32)
  djumpBaseReg := (16 : Fin 32)
  ctxBaseReg := (17 : Fin 32)
  exitReg := (18 : Fin 32)
  Cfg := fun _ => True

theorem target_wellFormed (p : ByteArray) : (target p).WellFormed := by
  have hreg : ∀ k : Fin 13, (⟨k.val, by omega⟩ : Fin 32) ≠ 13 ∧ (⟨k.val, by omega⟩ : Fin 32) ≠ 14 ∧
      (⟨k.val, by omega⟩ : Fin 32) ≠ 15 ∧ (⟨k.val, by omega⟩ : Fin 32) ≠ 16 ∧
      (⟨k.val, by omega⟩ : Fin 32) ≠ 17 ∧ (⟨k.val, by omega⟩ : Fin 32) ≠ 18 := by decide
  have hbase : (13 : Fin 32) ≠ 14 ∧ (13 : Fin 32) ≠ 15 ∧ (13 : Fin 32) ≠ 16 ∧ (13 : Fin 32) ≠ 17 ∧
      (13 : Fin 32) ≠ 18 ∧
      (14 : Fin 32) ≠ 15 ∧ (14 : Fin 32) ≠ 16 ∧ (14 : Fin 32) ≠ 17 ∧ (14 : Fin 32) ≠ 18 ∧
      (15 : Fin 32) ≠ 16 ∧ (15 : Fin 32) ≠ 17 ∧ (15 : Fin 32) ≠ 18 ∧
      (16 : Fin 32) ≠ 17 ∧ (16 : Fin 32) ≠ 18 ∧ (17 : Fin 32) ≠ 18 := by decide
  refine ⟨fun a b h => ?_, fun k => hreg k, hbase⟩
  have := congrArg Fin.val h
  simp only [target] at this
  exact Fin.ext this

/-! ## Arithmetic of the layout -/

theorem entryL_of_lt {i : Nat} (h : i < 2 ^ 40) : (entryL i).toNat = 2 * i + 1 := by
  simp only [entryL, h, ↓reduceIte, BitVec.toNat_ofNat]; omega

theorem entryC_of_lt {i : Nat} (h : i < 2 ^ 40) : (entryC i).toNat = 2 * i := by
  simp only [entryC, h, ↓reduceIte, BitVec.toNat_ofNat]; omega

theorem toNat_exitA : exitA.toNat = 2 ^ 63 := by simp [exitA]
theorem toNat_panicA : panicA.toNat = 2 ^ 62 := by simp [panicA]

theorem toNat_memB : memB.toNat = 0 := rfl
theorem toNat_permB : permB.toNat = 2 ^ 32 := by simp [permB]
theorem toNat_ctxB : ctxB.toNat = 2 ^ 33 := by simp [ctxB]

theorem toNat_sub_of {x b : BitVec 64} {X B : Nat} (hx : x.toNat = X) (hb : b.toNat = B) :
    (x - b).toNat = (2 ^ 64 - B + X) % 2 ^ 64 := by
  rw [BitVec.toNat_sub, hx, hb]

theorem ne_of_toNat {a b : BitVec 64} (h : a.toNat ≠ b.toNat) : a ≠ b := fun e => h (e ▸ rfl)

theorem lt_of_deblob {p : ByteArray} {i : Nat} {P : Program} (h : deblob p i = some P) :
    i < 2 ^ 40 := by
  have h1 := Spec.Pvm.deblob_lt i h
  have h2 := Spec.Pvm.PsiBounds.deblob_code_le h
  omega

/-- Reading eight bytes of a word back gives the word. -/
theorem assemble (w : BitVec 64) :
    (List.range 8).foldr
      (fun k (acc : BitVec 64) => (acc <<< 8) ||| (w.extractLsb' (8 * k) 8).zeroExtend 64) 0 =
      w := by
  simp only [List.range, List.range.loop, List.foldr]
  ext j hj
  simp only [BitVec.getElem_or, BitVec.getElem_shiftLeft, BitVec.getElem_setWidth,
    BitVec.getLsbD_extractLsb', BitVec.zeroExtend_eq_setWidth]
  interval_cases j <;> simp [BitVec.getLsbD_eq_getElem]

theorem toNat_ctxAddr {k j : Nat} (hk : k < ctxWords) (hj : j < 8) :
    (layout.ctxWord k + BitVec.ofNat 64 j).toNat = 2 ^ 33 + 8 * k + j := by
  simp only [Layout.ctxWord, layout, ctxB, BitVec.toNat_add, BitVec.toNat_ofNat]
  simp only [ctxWords] at hk
  omega

theorem readWord_ctx (p : ByteArray) (s : State) (k : Nat) (hk : k < ctxWords) :
    (target p).isa.readWord s (layout.ctxWord k) = s.ctx k := by
  have hb : ∀ j, j < 8 → readByte s (layout.ctxWord k + BitVec.ofNat 64 j) =
      (s.ctx k).extractLsb' (8 * j) 8 := by
    intro j hj
    have hA := toNat_ctxAddr hk hj
    have hk' : k < 20 := hk
    have ha : (layout.ctxWord k + BitVec.ofNat 64 j - ctxB).toNat = 8 * k + j := by
      rw [toNat_sub_of hA toNat_ctxB]; omega
    have h1 : ¬ (layout.ctxWord k + BitVec.ofNat 64 j - memB).toNat < 2 ^ 32 := by
      rw [toNat_sub_of hA toNat_memB]; omega
    have h2 : ¬ (layout.ctxWord k + BitVec.ofNat 64 j - permB).toNat < numPages := by
      rw [toNat_sub_of hA toNat_permB]; simp only [numPages]; omega
    have h3 : (layout.ctxWord k + BitVec.ofNat 64 j - ctxB).toNat < 8 * ctxWords := by
      rw [ha]; simp only [ctxWords]; omega
    unfold readByte
    rw [if_neg h1, if_neg h2, if_pos h3, ha]
    congr 2 <;> omega
  simp only [Isa.readWord, target, isa]
  conv_rhs => rw [← assemble (s.ctx k)]
  simp only [List.range, List.range.loop, List.foldr]
  rw [hb 0 (by decide), hb 1 (by decide), hb 2 (by decide), hb 3 (by decide), hb 4 (by decide),
    hb 5 (by decide), hb 6 (by decide), hb 7 (by decide)]

/-! ## The relations, for the toy -/

variable {p : ByteArray}

theorem memRel_iff (s : State) (μ : Memory) :
    MemRel (target p) layout s μ ↔ Spec.Recomp.Agree32 s.mem μ := by
  have hm : ∀ a, a < 2 ^ 32 → (layout.memBase + BitVec.ofNat 64 a - memB).toNat = a := by
    intro a ha
    have hx : (layout.memBase + BitVec.ofNat 64 a).toNat = a := by
      simp [layout, memB]; omega
    rw [toNat_sub_of hx toNat_memB]; omega
  have hP : ∀ k, k < numPages → (layout.permBase + BitVec.ofNat 64 k).toNat = 2 ^ 32 + k := by
    intro k hk
    simp only [layout, permB, numPages, BitVec.toNat_add, BitVec.toNat_ofNat] at hk ⊢; omega
  have hp : ∀ k, k < numPages → (layout.permBase + BitVec.ofNat 64 k - permB).toNat = k := by
    intro k hk
    rw [toNat_sub_of (hP k hk) toNat_permB]; simp only [numPages] at hk; omega
  have hp' : ∀ k, k < numPages → ¬ (layout.permBase + BitVec.ofNat 64 k - memB).toNat < 2 ^ 32 := by
    intro k hk
    rw [toNat_sub_of (hP k hk) toNat_memB]; simp only [numPages] at hk; omega
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun k hk => permByte_injective ?_, fun i => ?_⟩
    · have := h2 k hk
      simp only [target, isa, readByte, hp' k hk, hp k hk, ↓reduceIte] at this
      simpa only [numPages, hk, ↓reduceIte] using this
    · have hlt : i % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
      have := h1 _ hlt
      simp only [target, isa, readByte, hm _ hlt, hlt, ↓reduceIte] at this
      have h := UInt8.toBitVec_inj.mp this
      rwa [Spec.Pvm.read_mod, Spec.Pvm.read_mod] at h
  · intro h
    refine ⟨fun a ha => ?_, fun k hk => ?_⟩
    · simp only [target, isa, readByte, hm _ ha, ha, ↓reduceIte, h.2 a]
    · simp only [target, isa, readByte, hp' k hk, hp k hk, ↓reduceIte]
      have hk' : k < 2 ^ 20 := hk
      simp only [numPages, hk', ↓reduceIte, h.1 k hk']

theorem regsRel_iff (s : State) (φ : Regs) : RegsRel (target p) s φ ↔ regsOf s = φ := by
  constructor
  · intro h
    apply Vector.ext; intro k hk
    have := h ⟨k, hk⟩
    simp only [target, isa] at this
    simp [regsOf, this, Spec.Pvm.regs_get_eq]
  · intro h k
    subst h
    simp [target, isa, regsOf, Spec.Pvm.regs_get_eq]

/-- What `Fixed` says on the toy: the four base registers and the return address. -/
def BasesOK (s : State) : Prop :=
  s.gpr 14 = memB ∧ s.gpr 15 = permB ∧ s.gpr 16 = djB ∧ s.gpr 17 = ctxB ∧ s.gpr 18 = exitA

theorem fixed_iff (s : State) : Fixed (target p) layout s ↔ BasesOK s := by
  simp [Fixed, BasesOK, target, isa, layout]

theorem atPvm_iff (s : State) (i : Nat) (gas : UInt64) (ch : Bool) (φ : Regs) (μ : Memory) :
    AtPvm (target p) layout s i gas ch φ μ ↔
      BasesOK s ∧ s.pc = layout.entry ch i ∧ gasOf s = gas ∧ regsOf s = φ ∧
        Spec.Recomp.Agree32 s.mem μ := by
  simp only [AtPvm, fixed_iff, memRel_iff, regsRel_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, by simp only [gasOf]; rw [show s.gpr gasReg = gas.toBitVec from h3], h4, h5⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, by rw [← h3]; rfl, h4, h5⟩

theorem setPvm_atPvm {s : State} (hb : BasesOK s) (i : Nat) (gas : UInt64) (ch : Bool) (φ : Regs)
    {μ ν : Memory} (h : Spec.Recomp.Agree32 μ ν) :
    AtPvm (target p) layout (setPvm s (layout.entry ch i) gas φ μ) i gas ch φ ν := by
  rw [atPvm_iff]
  refine ⟨?_, rfl, ?_, ?_, h⟩
  · simpa [BasesOK, setPvm, gasReg] using hb
  · simp [gasOf, setPvm, gasReg]
  · apply Vector.ext; intro k hk
    simp [regsOf, setPvm, Spec.Pvm.regs_get_eq]

theorem exitWith_atExit {s : State} (hb : BasesOK s) (r : Result) {ν : Memory}
    (h : Spec.Recomp.Agree32 r.mem ν) :
    AtExit (target p) layout (exitWith s r) { r with mem := ν } := by
  refine ⟨(fixed_iff _).mpr (by simpa [BasesOK, exitWith] using hb), rfl, ?_, ?_, ?_, ?_, ?_,
    fun k => ?_, (memRel_iff _ _).mpr h⟩
  any_goals (rw [readWord_ctx p _ _ (by decide)]; rfl)
  rw [readWord_ctx p _ _ (by simp only [ctxWords]; omega)]
  simp only [exitWith, ctxOf]
  have hk := k.isLt
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), dif_pos (by omega)]
  congr 2
  ext; simp

/-! ## Segments: one step, writes confined -/

theorem segment_one {s : State} (hpc : s.pc ≠ exitA) (hpg : (step p s).mem.pages = s.mem.pages)
    (hrest : (step p s).rest = s.rest) : Segment (target p) layout s 1 := by
  refine ⟨fun k hk => ?_, fun k hk a ha => ?_⟩
  · have : k = 0 := by omega
    subst this; exact hpc
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
    · rfl
    · have h1 : ¬ (a - memB).toNat < 2 ^ 32 := fun h => ha (Or.inl h)
      have h2 : ¬ (a - ctxB).toNat < 8 * ctxWords := fun h => ha (Or.inr h)
      show readByte (step p s) a = readByte s a
      unfold readByte
      rw [if_neg h1, if_neg h1, hpg]
      by_cases h3 : (a - permB).toNat < numPages
      · rw [if_pos h3, if_pos h3]
      · rw [if_neg h3, if_neg h3, if_neg h2, if_neg h2, hrest]

theorem pages_setPvm (s : State) (pc gas φ μ) : (setPvm s pc gas φ μ).mem.pages = μ.pages := rfl
theorem rest_setPvm (s : State) (pc gas φ μ) : (setPvm s pc gas φ μ).rest = s.rest := rfl
theorem rest_exitWith (s : State) (r : Result) : (exitWith s r).rest = s.rest := rfl

/-! ## The obligations -/

/-- Every entry is a pc other than the return address. -/
theorem entry_ne_exit (ch : Bool) (i : Nat) : layout.entry ch i ≠ exitA := by
  by_cases hi : i < 2 ^ 40
  · cases ch
    · exact ne_of_toNat (by
        simp only [Layout.entry, layout, Bool.false_eq_true, ↓reduceIte]
        rw [entryC_of_lt hi, toNat_exitA]; omega)
    · exact ne_of_toNat (by
        simp only [Layout.entry, layout, ↓reduceIte]
        rw [entryL_of_lt hi, toNat_exitA]; omega)
  · have : layout.entry ch i = panicA := by
      cases ch <;> simp only [Layout.entry, layout, entryL, entryC, if_neg hi] <;> rfl
    rw [this]
    exact ne_of_toNat (by rw [toNat_panicA, toNat_exitA]; decide)

theorem panicA_ne_exitA : panicA ≠ exitA :=
  ne_of_toNat (by rw [toNat_panicA, toNat_exitA]; decide)

theorem toy_panicEntry (i : Nat) : PanicEntryOK (target p) layout p i := by
  intro hP s gas ch φ μ hs
  obtain ⟨hb, hpc, hg, hr, hm⟩ := (atPvm_iff s i gas ch φ μ).mp hs
  have hx : s.pc ≠ exitA := hpc ▸ entry_ne_exit ch i
  have hstep : step p s = exitWith s ⟨.panic, 0, gasOf s, false, regsOf s, s.mem⟩ := by
    unfold step
    simp only [hx, ↓reduceIte]
    by_cases hi : i < 2 ^ 40
    · have hnat : s.pc.toNat = 2 * i + (if ch then 1 else 0) := by
        rw [hpc]; cases ch
        · simp only [Layout.entry, layout, Bool.false_eq_true, ↓reduceIte]
          rw [entryC_of_lt hi]; rfl
        · simp only [Layout.entry, layout, ↓reduceIte]
          rw [entryL_of_lt hi]
      have hq : s.pc ≠ panicA := ne_of_toNat (by rw [hnat, toNat_panicA]; split <;> omega)
      have hdiv : s.pc.toNat / 2 = i := by rw [hnat]; split <;> omega
      simp only [hq, ↓reduceIte, hdiv, hP]
    · have hq : s.pc = panicA := by
        rw [hpc]; cases ch <;> simp only [Layout.entry, layout, entryL, entryC, if_neg hi] <;> rfl
      simp only [hq, ↓reduceIte]
  refine ⟨1, Nat.one_pos, segment_one hx (by rw [hstep]; rfl) (by rw [hstep]; rfl), ?_⟩
  show AtExit (target p) layout (step p s) _
  rw [hstep, hg, hr]
  exact exitWith_atExit hb ⟨.panic, 0, gas, false, φ, s.mem⟩ hm

/-- At a valid index, the step from either entry is `instrStep` or `chargeStep`. -/
theorem step_at {s : State} {i : Nat} {P : Program} {ch : Bool} (hP : deblob p i = some P)
    (hpc : s.pc = layout.entry ch i) :
    step p s = if ch then instrStep s P i (P.freeStep i (regsOf s) s.mem) else chargeStep s P i := by
  have hi := lt_of_deblob hP
  have hx : s.pc ≠ exitA := hpc ▸ entry_ne_exit ch i
  have hnat : s.pc.toNat = 2 * i + (if ch then 1 else 0) := by
    rw [hpc]; cases ch
    · simp only [Layout.entry, layout, Bool.false_eq_true, ↓reduceIte]
      rw [entryC_of_lt hi]; rfl
    · simp only [Layout.entry, layout, ↓reduceIte]
      rw [entryL_of_lt hi]
  have hq : s.pc ≠ panicA := ne_of_toNat (by rw [hnat, toNat_panicA]; split <;> omega)
  have hdiv : s.pc.toNat / 2 = i := by rw [hnat]; split <;> omega
  unfold step
  simp only [hx, hq, ↓reduceIte, hdiv, hP]
  cases ch
  · have : ¬ s.pc.toNat % 2 = 1 := by rw [hnat]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
    simp only [this, ↓reduceIte, Bool.false_eq_true]
  · have : s.pc.toNat % 2 = 1 := by rw [hnat]; simp only [↓reduceIte]; omega
    simp only [this, ↓reduceIte]

theorem toy_charge (i : Nat) : ChargeOK (target p) layout p i := by
  intro P hP s gas φ μ hs
  obtain ⟨hb, hpc, hg, hr, hm⟩ := (atPvm_iff s i gas false φ μ).mp hs
  have hstep := step_at hP hpc
  simp only [Bool.false_eq_true, ↓reduceIte] at hstep
  have hx : s.pc ≠ exitA := hpc ▸ entry_ne_exit false i
  have hpg : (step p s).mem.pages = s.mem.pages := by
    rw [hstep]; unfold chargeStep; split <;> rfl
  have hrest : (step p s).rest = s.rest := by
    rw [hstep]; unfold chargeStep; split <;> rfl
  refine ⟨1, Nat.one_pos, segment_one hx hpg hrest, ?_⟩
  show (_ → AtPvm (target p) layout (step p s) _ _ _ _ _) ∧
    (_ → AtExit (target p) layout (step p s) _)
  rw [hstep]
  unfold chargeStep
  rw [hg, hr]
  constructor
  · intro hc
    simp only [hc, ↓reduceIte]
    exact setPvm_atPvm hb i _ true φ hm
  · intro hc
    simp only [hc, ↓reduceIte]
    exact exitWith_atExit hb ⟨.oog, i, gas, false, φ, s.mem⟩ hm

theorem instrStep_rest (s : State) (P : Program) (i : Nat) (f : Status × Nat × Regs × Memory) :
    (instrStep s P i f).rest = s.rest := by
  unfold instrStep; split <;> rfl

theorem instrStep_pages (s : State) (P : Program) (i : Nat) (f : Status × Nat × Regs × Memory)
    (hf : f.2.2.2.pages = s.mem.pages) : (instrStep s P i f).mem.pages = s.mem.pages := by
  unfold instrStep; split <;> first | exact hf | rfl

/-! `InstrPost` and `instrStep` at a known status (each by unfolding). -/

section
variable {T : Target} {L : Layout} {P : Program} {i j : Nat} {gas : UInt64} {φ φ' : Regs}
  {μ μ' : Memory} {s' : T.isa.State}

theorem ip_cont (hf : P.freeStep i φ μ = (.cont, j, φ', μ')) :
    InstrPost T L P i gas φ μ s' ↔ AtPvm T L s' j gas (!isTerminator (P.zeta i)) φ' μ' := by
  unfold InstrPost; rw [hf]
theorem ip_halt (hf : P.freeStep i φ μ = (.halt, j, φ', μ')) :
    InstrPost T L P i gas φ μ s' ↔ AtExit T L s' ⟨.halt, 0, gas, false, φ', μ'⟩ := by
  unfold InstrPost; rw [hf]
theorem ip_panic (hf : P.freeStep i φ μ = (.panic, j, φ', μ')) :
    InstrPost T L P i gas φ μ s' ↔ AtExit T L s' ⟨.panic, 0, gas, false, φ', μ'⟩ := by
  unfold InstrPost; rw [hf]
theorem ip_oog (hf : P.freeStep i φ μ = (.oog, j, φ', μ')) :
    InstrPost T L P i gas φ μ s' ↔ AtExit T L s'
      ⟨.oog, i, gas, !(isTerminator (P.zeta i) && Program.Status.continuesOrHost .oog), φ, μ⟩ := by
  unfold InstrPost; rw [hf]
theorem ip_fault {a : UInt64} (hf : P.freeStep i φ μ = (.fault a, j, φ', μ')) :
    InstrPost T L P i gas φ μ s' ↔ AtExit T L s'
      ⟨.fault a, i, gas,
        !(isTerminator (P.zeta i) && Program.Status.continuesOrHost (.fault a)), φ, μ⟩ := by
  unfold InstrPost; rw [hf]
theorem ip_host {x : UInt64} (hf : P.freeStep i φ μ = (.host x, j, φ', μ')) :
    InstrPost T L P i gas φ μ s' ↔ AtExit T L s'
      ⟨.host x, i, gas,
        !(isTerminator (P.zeta i) && Program.Status.continuesOrHost (.host x)), φ, μ⟩ := by
  unfold InstrPost; rw [hf]
end

theorem toy_instr (i : Nat) : InstrOK (target p) layout p i := by
  intro P hP s gas φ μ hs
  obtain ⟨hb, hpc, hg, hr, hm⟩ := (atPvm_iff s i gas true φ μ).mp hs
  have hstep := step_at hP hpc
  simp only [↓reduceIte] at hstep
  have hx : s.pc ≠ exitA := hpc ▸ entry_ne_exit true i
  have hpg : (step p s).mem.pages = s.mem.pages := by
    rw [hstep]; exact instrStep_pages _ _ _ _ (Spec.Recomp.freeStep_pages P i _ _)
  have hrest : (step p s).rest = s.rest := by rw [hstep]; exact instrStep_rest _ _ _ _
  refine ⟨1, Nat.one_pos, segment_one hx hpg hrest, ?_⟩
  show InstrPost (target p) layout P i gas φ μ (step p s)
  obtain ⟨h1, h2, h3, h4⟩ := Spec.Recomp.freeStep_agree32 hm P i φ
  rw [hstep, hr]
  rcases hf : P.freeStep i φ s.mem with ⟨ε, j, φ1, m1⟩
  rcases hfg : P.freeStep i φ μ with ⟨ε2, j2, φ2, m2⟩
  rw [hf, hfg] at h1 h2 h3 h4
  dsimp only at h1 h2 h3 h4
  subst h1 h2 h3
  cases ε with
  | cont =>
    apply (ip_cont hfg).mpr
    show AtPvm (target p) layout (setPvm s _ (gasOf s) φ1 m1) _ _ _ _ _
    rw [hg]; exact setPvm_atPvm hb j gas _ φ1 h4
  | halt =>
    apply (ip_halt hfg).mpr
    show AtExit (target p) layout (exitWith s ⟨.halt, 0, gasOf s, false, φ1, m1⟩) _
    rw [hg]; exact exitWith_atExit hb ⟨.halt, 0, gas, false, φ1, m1⟩ h4
  | panic =>
    apply (ip_panic hfg).mpr
    show AtExit (target p) layout (exitWith s ⟨.panic, 0, gasOf s, false, φ1, m1⟩) _
    rw [hg]; exact exitWith_atExit hb ⟨.panic, 0, gas, false, φ1, m1⟩ h4
  | oog =>
    apply (ip_oog hfg).mpr
    show AtExit (target p) layout (exitWith s ⟨.oog, i, gasOf s, _, regsOf s, s.mem⟩) _
    rw [hg, hr]; exact exitWith_atExit hb ⟨.oog, i, gas, _, φ, s.mem⟩ hm
  | fault a =>
    apply (ip_fault hfg).mpr
    show AtExit (target p) layout (exitWith s ⟨.fault a, i, gasOf s, _, regsOf s, s.mem⟩) _
    rw [hg, hr]; exact exitWith_atExit hb ⟨.fault a, i, gas, _, φ, s.mem⟩ hm
  | host x =>
    apply (ip_host hfg).mpr
    show AtExit (target p) layout (exitWith s ⟨.host x, i, gasOf s, _, regsOf s, s.mem⟩) _
    rw [hg, hr]; exact exitWith_atExit hb ⟨.host x, i, gas, _, φ, s.mem⟩ hm

/-! ## The witness -/

/-- **The core obligations are satisfiable**: the toy target and layout meet them for every
    blob and every index. -/
theorem toy_obligations (p : ByteArray) (i : Nat) :
    ChargeOK (target p) layout p i ∧ InstrOK (target p) layout p i ∧
      PanicEntryOK (target p) layout p i :=
  ⟨toy_charge i, toy_instr i, toy_panicEntry i⟩

/-- `core_simulation_holds` applied to the toy target. -/
theorem toy_simulation (p : ByteArray) : CoreSimulation (target p) layout p :=
  core_simulation_holds p (toy_obligations p)

/-- A machine state related to any PVM state (so `AtPvm` is satisfiable for every input). -/
def initState (i : Nat) (gas : UInt64) (ch : Bool) (φ : Regs) (μ : Memory) : State where
  pc := layout.entry ch i
  gpr := fun r => if h : r.val < 13 then (φ.get ⟨r.val, h⟩).toBitVec
    else if r = gasReg then gas.toBitVec
    else if r = 14 then memB else if r = 15 then permB else if r = 16 then djB
    else if r = 17 then ctxB else if r = 18 then exitA else 0
  mem := μ
  ctx := fun _ => 0
  rest := fun _ => 0

theorem initState_atPvm (i : Nat) (gas : UInt64) (ch : Bool) (φ : Regs) (μ : Memory) :
    AtPvm (target p) layout (initState i gas ch φ μ) i gas ch φ μ := by
  rw [atPvm_iff]
  refine ⟨by simp [BasesOK, initState, gasReg], rfl, by simp [gasOf, initState, gasReg], ?_,
    Spec.Recomp.Agree32.refl μ⟩
  apply Vector.ext; intro k hk
  simp [regsOf, initState, Spec.Pvm.regs_get_eq]

/-- **Non-vacuity, end to end**: for every blob, index, gas, flag, registers and memory, the toy
    machine started in a related state reaches its return address with the context block and
    region holding jam-lean's Ψ result. -/
theorem toy_psi (p : ByteArray) (i : Nat) (gas : UInt64) (ch : Bool) (φ : Regs) (μ : Memory) :
    ∃ n, Segment (target p) layout (initState i gas ch φ μ) n ∧
      AtExit (target p) layout ((target p).isa.run n (initState i gas ch φ μ))
        (psi p i gas ch φ μ) :=
  toy_simulation p _ i gas ch φ μ (initState_atPvm i gas ch φ μ)

end RecompilerCore.Toy
