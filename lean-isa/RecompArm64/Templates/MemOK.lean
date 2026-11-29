import RecompArm64.Templates.MemTemplate

/-!
# The memory templates meet the frozen interface (assembly level)

`mem_templateOKAsm`: 2a's `TemplateOKAsmOn` (the frozen `TemplateOK`, with the code as decoded
instructions) for the 30 memory rows and the template `emitMem slowEntry`. Its hypotheses are about
the backend's stubs only:

* `hslow`: the slow-path entries meet `SlowPathOK` whenever the stubs sit in the code. This is
  discharged by `slowPathOK_holds` from `StubFacts` once the stub blob is fixed (integration);
* `hin`: every slow-path entry is a 4-aligned code address (it lies in the stub blob).

`CallFits` (near code: the `BL` reaches the slow entry) is derived here from `CtxFor`'s
`L.InCode (L.entryL i)`, `hin` and `near ⇔ code ≤ 2^20 bytes`.
-/

namespace Recomp.Arm64.Mem

open RecompilerCore Spec.Recomp

/-- A word offset field of width 26 re-encodes a 4-aligned offset of magnitude below 2^27. -/
theorem sext26 (δ : BitVec 64) (h4 : δ.toNat % 4 = 0)
    (hr : δ.toNat < 2 ^ 27 ∨ 2 ^ 64 - 2 ^ 27 ≤ δ.toNat) :
    BitVec.signExtend 64 (δ.extractLsb' 2 26 ++ 0b00#2) = δ := by
  apply BitVec.eq_of_toNat_eq
  have hF : (δ.extractLsb' 2 26 ++ 0b00#2).toNat = δ.toNat / 4 % 2 ^ 26 * 4 := by
    rw [BitVec.toNat_append, BitVec.extractLsb'_toNat, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    simp
  rw [BitVec.toNat_signExtend, BitVec.msb_eq_decide, BitVec.toNat_setWidth, hF]
  have hn := δ.isLt
  simp only [show (2:Nat) ^ 26 = 67108864 by norm_num, show (2:Nat) ^ 27 = 134217728 by norm_num,
    show (2:Nat) ^ 64 = 18446744073709551616 by norm_num, show 26 + 2 - 1 = 27 by rfl,
    show (2:Nat) ^ 28 = 268435456 by norm_num] at *
  rcases hr with hr | hr
  · rw [Nat.mod_eq_of_lt (by omega : δ.toNat / 4 < 67108864)]
    simp only [decide_eq_true_eq]; split_ifs <;> omega
  · have e1 : δ.toNat / 4 % 67108864 = δ.toNat / 4 - (4611686018427387904 - 67108864) := by
      have e0 : δ.toNat / 4 = (δ.toNat / 4 - (4611686018427387904 - 67108864)) +
          67108864 * 68719476735 := by omega
      conv_lhs => rw [e0]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    rw [e1]; simp only [decide_eq_true_eq]; split_ifs <;> omega

/-- Two 4-aligned code offsets below 2^21 are within `B`/`BL` range. -/
theorem bFits_of_near (cb x y : BitVec 64) (hx : (x - cb).toNat < 2 ^ 21)
    (hy : (y - cb).toNat < 2 ^ 21) (hx4 : (x - cb).toNat % 4 = 0) (hy4 : (y - cb).toNat % 4 = 0) :
    bFits (y - x) = true := by
  have e : y - x = (y - cb) - (x - cb) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub]
    have := y.isLt; have := x.isLt; have := cb.isLt; omega
  have h4 : (y - x).toNat % 4 = 0 := by
    rw [e, BitVec.toNat_sub]; have := (y - cb).isLt; have := (x - cb).isLt; omega
  have hr : (y - x).toNat < 2 ^ 27 ∨ 2 ^ 64 - 2 ^ 27 ≤ (y - x).toNat := by
    rw [e, BitVec.toNat_sub]; have := (y - cb).isLt; have := (x - cb).isLt; omega
  simp only [bFits, bField, sext26 _ h4 hr, beq_self_eq_true]

theorem off_add (a cb : BitVec 64) (k : Nat) (h : (a - cb).toNat + k < 2 ^ 64) :
    (a + BitVec.ofNat 64 k - cb).toNat = (a - cb).toNat + k := by
  have e : a + BitVec.ofNat 64 k - cb = (a - cb) + BitVec.ofNat 64 k := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_sub]
    have := a.isLt; have := cb.isLt; omega
  rw [e, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
    Nat.mod_eq_of_lt h]

/-- **CallFits** from the layout: the template entry and the slow entry are 4-aligned code
    addresses, and near code is at most 2^20 bytes. -/
theorem callFits_of_inCode (L : Layout) (slowEntry : Layout → Nat → Bool → BitVec 64) (c : Ctx)
    (i : Nat) (hci : c.i = i) (hcl : c.layout = L) (hentry : L.InCode (L.entryL i))
    (hin : ∀ n w, L.InCode (slowEntry L n w)) : CallFits L slowEntry c := by
  subst hci
  intro acc hacc hsz
  obtain ⟨he, he4⟩ := hentry
  obtain ⟨hs, hs4⟩ := hin acc.n acc.w
  have hf := fastLen_lt acc
  have harg : (argCode acc).length ≤ 1 := by unfold argCode; split <;> simp
  have hsz' : L.code.length < 2 ^ 21 := by omega
  have hk : 4 * (fastLen acc + 2 + (argCode acc).length) < 2 ^ 9 := by omega
  have ho := off_add (L.entryL c.i) L.codeBase (4 * (fastLen acc + 2 + (argCode acc).length))
    (by omega)
  apply bFits_of_near L.codeBase
  · unfold callAt; rw [ho]; omega
  · omega
  · unfold callAt; rw [ho]; omega
  · exact hs4

/-- The memory rows: exactly jam-lean's 30 memory instructions (`accOf_isSome`). -/
def MemRows (ins : PVM.Instr) : Prop := (accOf ins).isSome

/-- **The memory templates meet the frozen interface** (assembly level): `TemplateOKAsmOn` for the
    memory rows, given that the stubs hold a slow path meeting `SlowPathOK` at 4-aligned code
    addresses. -/
theorem mem_templateOKAsm (B : Backend) (slowEntry : Layout → Nat → Bool → BitVec 64)
    (hslow : ∀ L : Layout, L.CodeHas (B.stubBase L) (B.stubs L) → ExitOutsideCode L →
      LayoutDisjoint L → L.InCode (B.stubBase L) → SlowPathOK L (slowEntry L))
    (hin : ∀ L : Layout, L.CodeHas (B.stubBase L) (B.stubs L) → ExitOutsideCode L →
      L.InCode (B.stubBase L) → ∀ n w, L.InCode (slowEntry L n w)) :
    TemplateOKAsmOn B MemRows (emitMem slowEntry) := by
  intro L P i c hrow hctx hexit hstubs hout hd hsb hi hcont s gas φ μ hasm hsa hat
  have hdec : P.decode i = some c.ins := hctx.2.2.1
  have hmrow : Spec.Pvm.isMemRow c.ins = true := by rw [← accOf_isSome]; exact hrow
  have hterm : c.term = false := by
    rw [hctx.2.2.2.1]; exact isTerminator_of_memRow P i hdec hmrow
  exact memTemplateOK B slowEntry L P i c hrow hctx hexit hstubs hout hd (hcont hterm)
    (hslow L hstubs hout hd hsb) hi
    (callFits_of_inCode L slowEntry c i hctx.1 hctx.2.1 hctx.2.2.2.2.2.2.1 (hin L hstubs hout hsb))
    s gas φ μ hasm hsa hat

end Recomp.Arm64.Mem
