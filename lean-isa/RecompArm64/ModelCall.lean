import RecompArm64.Runtime
import RecompArm64.Templates.MiscWord

/-!
# A witness for `NativeCallAt` and `NativeRuntime′`: the model's own runtime (`modelRuntime`)

`NativeCallAt` and `NativeRuntime′` (H6) are the trusted statements that the real native call and
code installation behave as the ISA model. Here they are shown **satisfiable**.

`modelCall L` is a Lean instance of the Rust `Call` trait:
1. It builds an LNSym state from the buffers (`stateOf`): the region, page table, context block and
   djump table in memory at the layout's bases; the code in the program map; X20–X24 as the
   trampoline sets them; the pc at the entry stub.
2. It runs the model to its first arrival at the return address, chosen classically.
3. It reads the buffers back.

`modelCall_ok` proves that it behaves as the model at layout `L`, for every layout whose regions are
disjoint and whose code is a whole number of words, given h64 (so the 2^32-octet buffer is a Rust
`Vec`).

`modelRuntime` is a Lean instance of the Rust `Runtime` trait. Its state is the installed code.
`install` returns a fixed code base (2^34) and return address (2^34 − 4). Each call runs
`modelCall` at fixed data bases: region at 0, page table at 2^32, context block at 2^33, djump
table at 2^34 + 2^62. These fit every module meeting `ModOK`, so `modelRuntime_ok` proves
`NativeRuntime′ target (modelRuntime h64)` with no hypothesis but h64.
-/

namespace Recomp.Arm64.Model

open Aeneas Aeneas.Std jam_recomp_rt RecompilerCore Recomp.Arm64 Refines.JamRecompRt

noncomputable section

variable (L : Layout)

/-- Byte `j` (0 ≤ j < 8) of a little-endian word. -/
def byteOf (v : BitVec 64) (j : Nat) : BitVec 8 := v.extractLsb' (8 * j) 8

/-- The memory image of the buffers at the layout's bases (0 elsewhere). -/
def memOf (mem : native_mem.NativeMem) (ctx : host_loop.Ctx) (a : BitVec 64) : BitVec 8 :=
  if (a - L.memBase).toNat < 2 ^ 32 then (mem.region.val[(a - L.memBase).toNat]!).bv
  else if (a - L.permBase).toNat < 2 ^ 20 then (mem.perms.val[(a - L.permBase).toNat]!).bv
  else if (a - L.ctxBase).toNat < 8 * ctxWords then
    byteOf (ctx.w.val[(a - L.ctxBase).toNat / 8]!).bv ((a - L.ctxBase).toNat % 8)
  else if (a - L.djumpBase).toNat < 8 * L.djumpTable.length then
    byteOf (L.djumpTable[(a - L.djumpBase).toNat / 8]!) ((a - L.djumpBase).toNat % 8)
  else 0

/-- The program map: word `k` of the code at `codeBase + 4k`, for `k ≥ k0`. -/
def progFrom : Nat → Nat → Program
  | _, 0 => []
  | k, n + 1 => (L.codeBase + BitVec.ofNat 64 (4 * k), leWord L.code k) :: progFrom (k + 1) n

/-- The state the trampoline hands to the entry stub, for the given buffers. -/
def stateOf (mem : native_mem.NativeMem) (ctx : host_loop.Ctx) : ArmState :=
  write_pc L.callAddr <|
  write_gpr 64 exitReg L.exitAddr <|
  write_gpr 64 ctxBaseReg L.ctxBase <|
  write_gpr 64 djumpBaseReg L.djumpBase <|
  write_gpr 64 permBaseReg L.permBase <|
  write_gpr 64 memBaseReg L.memBase <|
  { ArmState.default with mem := memOf L mem ctx, program := progFrom L 0 (L.code.length / 4) }

/-- The buffers as a state holds them. -/
def readBack (h64 : 2 ^ 32 < Usize.max) (s : ArmState) : native_mem.NativeMem × host_loop.Ctx :=
  ({ region := alloc.vec.Vec.from
        (List.ofFn (n := 2 ^ 32) fun a => (⟨read_mem (L.memBase + BitVec.ofNat 64 a.val) s⟩ : U8))
        (by rw [List.length_ofFn]; omega),
     perms := alloc.vec.Vec.from
        (List.ofFn (n := 2 ^ 20) fun k => (⟨read_mem (L.permBase + BitVec.ofNat 64 k.val) s⟩ : U8))
        (by rw [List.length_ofFn]; omega) },
   { w := Std.Array.make 22#usize
        (List.ofFn (n := 22) fun w => (⟨target.isa.readWord s (L.ctxWord w.val)⟩ : U64)) })

open Classical in
/-- **The model's call**: run from `stateOf` to the first return, read the buffers back. -/
def modelCall {C : Type} (h64 : 2 ^ 32 < Usize.max) : host_loop.Call C where
  call c mem ctx _dj _ca :=
    if h : ∃ k, read_pc (target.isa.run k (stateOf L mem ctx)) = L.exitAddr then
      .ok (c, readBack L h64 (target.isa.run (Nat.find h) (stateOf L mem ctx)))
    else .ok (c, mem, ctx)

/-! ## Address arithmetic -/

theorem toNat_add_of {b : BitVec 64} {j : Nat} (h : b.toNat + j < 2 ^ 64) :
    (b + BitVec.ofNat 64 j).toNat = b.toNat + j := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)]; exact Nat.mod_eq_of_lt h

theorem off_self (b : BitVec 64) {j : Nat} (h : j < 2 ^ 64) : (b + BitVec.ofNat 64 j - b).toNat = j := by
  rw [show b + BitVec.ofNat 64 j - b = BitVec.ofNat 64 j by bv_omega, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt h

/-- An address outside `[b, b + n)` (with no wrap) is not at an offset below `n` from `b`. -/
theorem not_in {x b : BitVec 64} {n : Nat} (hb : b.toNat + n ≤ 2 ^ 64)
    (hx : x.toNat < b.toNat ∨ b.toNat + n ≤ x.toNat) : ¬ (x - b).toNat < n := by
  rw [BitVec.toNat_sub]
  have := x.isLt; have := b.isLt
  rcases hx with h | h
  · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · rw [show 2 ^ 64 - b.toNat + x.toNat = (x.toNat - b.toNat) + 2 ^ 64 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
    omega

/-- The layout's disjointness, as plain facts. -/
structure Disj where
  m : L.memBase.toNat + 2 ^ 32 ≤ 2 ^ 64
  p : L.permBase.toNat + 2 ^ 20 ≤ 2 ^ 64
  c : L.ctxBase.toNat + 176 ≤ 2 ^ 64
  d : L.djumpBase.toNat + 8 * L.djumpTable.length ≤ 2 ^ 64
  k : L.codeBase.toNat + L.code.length ≤ 2 ^ 64
  mp : L.memBase.toNat + 2 ^ 32 ≤ L.permBase.toNat ∨ L.permBase.toNat + 2 ^ 20 ≤ L.memBase.toNat
  mc : L.memBase.toNat + 2 ^ 32 ≤ L.ctxBase.toNat ∨ L.ctxBase.toNat + 176 ≤ L.memBase.toNat
  md : L.memBase.toNat + 2 ^ 32 ≤ L.djumpBase.toNat ∨
    L.djumpBase.toNat + 8 * L.djumpTable.length ≤ L.memBase.toNat
  pc : L.permBase.toNat + 2 ^ 20 ≤ L.ctxBase.toNat ∨ L.ctxBase.toNat + 176 ≤ L.permBase.toNat
  pd : L.permBase.toNat + 2 ^ 20 ≤ L.djumpBase.toNat ∨
    L.djumpBase.toNat + 8 * L.djumpTable.length ≤ L.permBase.toNat
  cd : L.ctxBase.toNat + 176 ≤ L.djumpBase.toNat ∨
    L.djumpBase.toNat + 8 * L.djumpTable.length ≤ L.ctxBase.toNat

theorem disj_of (hd : LayoutDisjoint L) : Disj L := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hd
  simp only [numPages, ctxBlockWords, List.pairwise_cons, List.mem_cons, List.mem_singleton,
    forall_eq_or_imp, forall_eq, List.not_mem_nil, List.Pairwise.nil, IsEmpty.forall_iff,
    implies_true, and_true] at h6
  obtain ⟨⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3⟩, ⟨c1, c2⟩, d1⟩ := h6
  exact ⟨h1, h2, h3, h4, h5, a1, a2, a3, b1, b2, c1⟩

/-! ## The memory image -/

variable {L}

theorem memOf_mem (mem : native_mem.NativeMem) (ctx : host_loop.Ctx) {a : Nat} (ha : a < 2 ^ 32) :
    memOf L mem ctx (L.memBase + BitVec.ofNat 64 a) = (mem.region.val[a]!).bv := by
  unfold memOf; rw [off_self _ (by omega), if_pos ha]

theorem memOf_perm (D : Disj L) (mem : native_mem.NativeMem) (ctx : host_loop.Ctx) {k : Nat}
    (hk : k < 2 ^ 20) :
    memOf L mem ctx (L.permBase + BitVec.ofNat 64 k) = (mem.perms.val[k]!).bv := by
  have hx := toNat_add_of (b := L.permBase) (j := k) (by have := D.p; omega)
  unfold memOf
  rw [if_neg (not_in D.m (by rw [hx]; have := D.mp; omega)), off_self _ (by omega), if_pos hk]

theorem memOf_ctx (D : Disj L) (mem : native_mem.NativeMem) (ctx : host_loop.Ctx) {w j : Nat}
    (hw : w < 20) (hj : j < 8) :
    memOf L mem ctx (L.ctxBase + BitVec.ofNat 64 (8 * w + j)) = byteOf (ctx.w.val[w]!).bv j := by
  have hx := toNat_add_of (b := L.ctxBase) (j := 8 * w + j) (by have := D.c; omega)
  unfold memOf
  rw [if_neg (not_in D.m (by rw [hx]; have := D.mc; omega)),
    if_neg (not_in D.p (by rw [hx]; have := D.pc; omega))]
  have ho := off_self L.ctxBase (j := 8 * w + j) (by omega)
  simp only [ho, ctxWords, show 8 * w + j < 8 * 20 by omega, if_true,
    show (8 * w + j) / 8 = w by omega, show (8 * w + j) % 8 = j by omega]

theorem memOf_djump (D : Disj L) (mem : native_mem.NativeMem) (ctx : host_loop.Ctx) {k j : Nat}
    (hk : k < L.djumpTable.length) (hj : j < 8) :
    memOf L mem ctx (L.djumpBase + BitVec.ofNat 64 (8 * k + j)) = byteOf (L.djumpTable[k]!) j := by
  have hx := toNat_add_of (b := L.djumpBase) (j := 8 * k + j) (by have := D.d; omega)
  unfold memOf
  rw [if_neg (not_in D.m (by rw [hx]; have := D.md; omega)),
    if_neg (not_in D.p (by rw [hx]; have := D.pd; omega)),
    if_neg (not_in (n := 8 * ctxWords) (by simp only [ctxWords]; have := D.c; omega)
      (by rw [hx]; simp only [ctxWords]; have := D.cd; omega))]
  have ho := off_self L.djumpBase (j := 8 * k + j) (by have := D.d; omega)
  simp only [ho, show 8 * k + j < 8 * L.djumpTable.length by omega, if_true,
    show (8 * k + j) / 8 = k by omega, show (8 * k + j) % 8 = j by omega]

/-! ## The constructed state -/

variable (L) in
def base (mem : native_mem.NativeMem) (ctx : host_loop.Ctx) : ArmState :=
  { ArmState.default with mem := memOf L mem ctx, program := progFrom L 0 (L.code.length / 4) }

theorem frame_stateOf (mem : native_mem.NativeMem) (ctx : host_loop.Ctx) :
    Frame (base L mem ctx) (stateOf L mem ctx) :=
  (Frame.write_gpr _ _ _).trans <| (Frame.write_gpr _ _ _).trans <| (Frame.write_gpr _ _ _).trans <|
    (Frame.write_gpr _ _ _).trans <| (Frame.write_gpr _ _ _).trans (Frame.write_pc _ _)

theorem read_mem_stateOf (mem : native_mem.NativeMem) (ctx : host_loop.Ctx) (a : BitVec 64) :
    read_mem a (stateOf L mem ctx) = memOf L mem ctx a := by
  rw [(frame_stateOf mem ctx).2.1 a]; rfl

theorem fetch_stateOf (mem : native_mem.NativeMem) (ctx : host_loop.Ctx) (a : BitVec 64) :
    fetch_inst a (stateOf L mem ctx) = (progFrom L 0 (L.code.length / 4)).find? a := by
  rw [(frame_stateOf mem ctx).1 a]; simp only [fetch_inst, base]

theorem err_stateOf (mem : native_mem.NativeMem) (ctx : host_loop.Ctx) :
    read_err (stateOf L mem ctx) = StateError.None := by
  rw [(frame_stateOf mem ctx).2.2]; simp [read_err, base, ArmState.default, r, read_base_error]

theorem pc_stateOf (mem : native_mem.NativeMem) (ctx : host_loop.Ctx) :
    read_pc (stateOf L mem ctx) = L.callAddr := read_pc_write_pc _ _

theorem gpr_stateOf (mem : native_mem.NativeMem) (ctx : host_loop.Ctx) (r : BitVec 5) :
    read_gpr 64 r (stateOf L mem ctx) =
      if r = exitReg then L.exitAddr else if r = ctxBaseReg then L.ctxBase
      else if r = djumpBaseReg then L.djumpBase else if r = permBaseReg then L.permBase
      else if r = memBaseReg then L.memBase else read_gpr 64 r (base L mem ctx) := by
  simp only [stateOf, read_gpr_write_pc, read_gpr_write_gpr]; rfl

/-! ## The code -/

theorem progFrom_find (hk : L.codeBase.toNat + L.code.length ≤ 2 ^ 64) :
    ∀ n k0 j, k0 ≤ j → j < k0 + n → 4 * (k0 + n) ≤ L.code.length →
      (progFrom L k0 n).find? (L.codeBase + BitVec.ofNat 64 (4 * j)) = some (leWord L.code j) := by
  intro n
  induction n with
  | zero => intro k0 j h1 h2; omega
  | succ n ih =>
    intro k0 j h1 h2 h3
    simp only [progFrom, Map.find?]
    by_cases hj : k0 = j
    · subst hj; simp
    · have hne : L.codeBase + BitVec.ofNat 64 (4 * k0) ≠ L.codeBase + BitVec.ofNat 64 (4 * j) := by
        intro he
        have := congrArg BitVec.toNat he
        rw [toNat_add_of (by omega), toNat_add_of (by omega)] at this
        omega
      rw [if_neg hne]
      exact ih (k0 + 1) j (by omega) (by omega) (by omega)

theorem codeAt_stateOf (hk : L.codeBase.toNat + L.code.length ≤ 2 ^ 64) (hc : L.code.length % 4 = 0)
    (mem : native_mem.NativeMem) (ctx : host_loop.Ctx) :
    target.isa.CodeAt (stateOf L mem ctx) L.codeBase L.code := by
  refine ⟨hc, fun k hk4 => ?_⟩
  rw [fetch_stateOf]
  exact progFrom_find hk _ 0 k (Nat.zero_le _) (by omega) (by omega)

/-! ## Words -/

theorem word_of_bytes (s : ArmState) (a v : BitVec 64)
    (hb : ∀ k, k < 8 → read_mem (a + BitVec.ofNat 64 k) s = byteOf v k) :
    target.isa.readWord s a = v := by
  rw [Misc.readWord_bytes]
  conv => rhs; rw [← Misc.assemble_extract v]
  simp only [List.range, List.range.loop, List.foldr]
  rw [hb 0 (by decide), hb 1 (by decide), hb 2 (by decide), hb 3 (by decide), hb 4 (by decide),
    hb 5 (by decide), hb 6 (by decide), hb 7 (by decide)]
  rfl

theorem add_ofNat (a : BitVec 64) (x y : Nat) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem ctxWord_stateOf (D : Disj L) (mem : native_mem.NativeMem) (ctx : host_loop.Ctx) {w : Nat}
    (hw : w < 20) : target.isa.readWord (stateOf L mem ctx) (L.ctxWord w) = (ctx.w.val[w]!).bv :=
  word_of_bytes _ _ _ fun k hk => by
    rw [read_mem_stateOf, Layout.ctxWord, add_ofNat, memOf_ctx D mem ctx hw hk]

theorem djump_stateOf (D : Disj L) (mem : native_mem.NativeMem) (ctx : host_loop.Ctx) {k : Nat}
    (hk : k < L.djumpTable.length) :
    target.isa.readWord (stateOf L mem ctx) (L.djumpBase + BitVec.ofNat 64 (8 * k)) = L.djumpTable[k] := by
  apply word_of_bytes; intro j hj
  rw [read_mem_stateOf, add_ofNat, memOf_djump D mem ctx hk hj, getElem!_pos L.djumpTable k hk]

/-! ## The witness -/

theorem vec_ofFn_length {n : Nat} (f : Fin n → U8) (h : (List.ofFn f).length ≤ Usize.max) :
    (alloc.vec.Vec.from (List.ofFn f) h).length = n := by
  rw [alloc.vec.Vec.length, alloc.vec.Vec.from_val]; exact List.length_ofFn

theorem vec_ofFn_get {n : Nat} (f : Fin n → U8) (h : (List.ofFn f).length ≤ Usize.max) {a : Nat}
    (ha : a < n) : (alloc.vec.Vec.from (List.ofFn f) h).val[a]! = f ⟨a, ha⟩ := by
  rw [alloc.vec.Vec.from_val]
  rw [getElem!_pos (List.ofFn f) a (by rw [List.length_ofFn]; exact ha), List.getElem_ofFn]

theorem arr_ofFn_get (f : Fin 22 → U64) {w : Nat} (hw : w < 22) :
    (Std.Array.make 22#usize (List.ofFn f)).val[w]! = f ⟨w, hw⟩ := by
  show (List.ofFn f)[w]! = _
  rw [getElem!_pos (List.ofFn f) w (by rw [List.length_ofFn]; exact hw), List.getElem_ofFn]

theorem readBack_bufs (h64 : 2 ^ 32 < Usize.max) (s : ArmState) :
    BufsAt target L s (readBack L h64 s).1 (readBack L h64 s).2 := by
  refine ⟨vec_ofFn_length _ _, vec_ofFn_length _ _, fun a ha => ?_, fun k hk => ?_, fun w hw => ?_⟩
  · show read_mem _ s = _
    rw [show (readBack L h64 s).1.region = alloc.vec.Vec.from
        (List.ofFn (n := 2 ^ 32) fun a => (⟨read_mem (L.memBase + BitVec.ofNat 64 a.val) s⟩ : U8))
        (by rw [List.length_ofFn]; omega) from rfl, vec_ofFn_get _ _ ha]
  · show read_mem _ s = _
    rw [show (readBack L h64 s).1.perms = alloc.vec.Vec.from
        (List.ofFn (n := 2 ^ 20) fun k => (⟨read_mem (L.permBase + BitVec.ofNat 64 k.val) s⟩ : U8))
        (by rw [List.length_ofFn]; omega) from rfl, vec_ofFn_get _ _ hk]
  · rw [show (readBack L h64 s).2.w = Std.Array.make 22#usize
        (List.ofFn (n := 22) fun w => (⟨target.isa.readWord s (L.ctxWord w.val)⟩ : U64)) from rfl,
      arr_ofFn_get _ (by omega)]

/-- **The model's call behaves as the model at `L`**: for buffers of the runtime's shape there is a
    state agreeing with them, `Fixed` at `L`, at the entry stub; if the model returns from it, the
    call returns the buffers as the model holds them at its first return, and keeps its state. -/
theorem modelCall_ok {C : Type} (hd : LayoutDisjoint L) (hc : L.code.length % 4 = 0)
    (h64 : 2 ^ 32 < Usize.max) (c : C) (mem : native_mem.NativeMem) (ctx : host_loop.Ctx)
    (dj : Slice U64) (ca : U64) (hl : mem.region.length = 2 ^ 32) (hp : mem.perms.length = 2 ^ 20) :
    ∃ s, Fixed target L s ∧ target.isa.pc s = L.callAddr ∧ BufsAt target L s mem ctx ∧
      ((∃ k, target.isa.pc (target.isa.run k s) = L.exitAddr) →
        (modelCall L h64).call c mem ctx dj ca ⦃ r => r.1 = c ∧
          ∃ k, (∀ j, j < k → target.isa.pc (target.isa.run j s) ≠ L.exitAddr) ∧
            target.isa.pc (target.isa.run k s) = L.exitAddr ∧
            BufsAt target L (target.isa.run k s) r.2.1 r.2.2 ⦄) := by
  have D := disj_of L hd
  refine ⟨stateOf L mem ctx, ⟨codeAt_stateOf D.k hc mem ctx, fun k hk => djump_stateOf D mem ctx hk,
    ?_, ?_, ?_, ?_, ?_, err_stateOf mem ctx⟩, pc_stateOf mem ctx,
    ⟨hl, hp, fun a ha => memOf_mem mem ctx ha ▸ read_mem_stateOf mem ctx _,
     fun k hk => memOf_perm D mem ctx hk ▸ read_mem_stateOf mem ctx _,
     fun w hw => ctxWord_stateOf D mem ctx hw⟩, fun hreach => ?_⟩
  · show read_gpr 64 memBaseReg (stateOf L mem ctx) = L.memBase
    rw [gpr_stateOf]; simp (config := { decide := true }) [X, memBaseReg, exitReg, ctxBaseReg, djumpBaseReg, permBaseReg]
  · show read_gpr 64 permBaseReg (stateOf L mem ctx) = L.permBase
    rw [gpr_stateOf]; simp (config := { decide := true }) [X, memBaseReg, exitReg, ctxBaseReg, djumpBaseReg, permBaseReg]
  · show read_gpr 64 djumpBaseReg (stateOf L mem ctx) = L.djumpBase
    rw [gpr_stateOf]; simp (config := { decide := true }) [X, memBaseReg, exitReg, ctxBaseReg, djumpBaseReg, permBaseReg]
  · show read_gpr 64 ctxBaseReg (stateOf L mem ctx) = L.ctxBase
    rw [gpr_stateOf]; simp (config := { decide := true }) [X, memBaseReg, exitReg, ctxBaseReg, djumpBaseReg, permBaseReg]
  · show read_gpr 64 exitReg (stateOf L mem ctx) = L.exitAddr
    rw [gpr_stateOf]; simp
  unfold modelCall
  simp only [dif_pos hreach, WP.spec_ok]
  exact ⟨trivial, Nat.find hreach, fun j hj => Nat.find_min hreach hj, Nat.find_spec hreach,
    readBack_bufs h64 _⟩

/-! ## The model runtime -/

/-- The model runtime's code base, 2^34. -/
def cb₀ : BitVec 64 := 17179869184#64
/-- Its return address, 2^34 − 4 (just below the code). -/
def ex₀ : BitVec 64 := 17179869180#64
/-- Its djump table base, 2^34 + 2^62. -/
def db₀ : BitVec 64 := 4611686035607257088#64

/-- The layout the model call runs at: the installed code at `cb₀`, the region at 0, the page
    table at 2^32, the context block at 2^33, the djump buffer `dj` at `db₀`, the return address
    `ex₀` and the entry stub `ca`. The entry tables are not read by the model call. -/
def layOf (code : List (BitVec 8)) (dj : List (BitVec 64)) (ca : BitVec 64) : Layout where
  code := code
  codeBase := cb₀
  memBase := 0
  permBase := 4294967296#64
  ctxBase := 8589934592#64
  djumpBase := db₀
  djumpTable := dj
  entryL _ := 0
  entryC _ := 0
  exitAddr := ex₀
  callAddr := ca

/-- **The model runtime**: its state is the installed code. `install` records the code and returns
    (`cb₀`, `ex₀`); a call runs `modelCall` at `layOf` of the installed code, the djump buffer and the
    entry stub's address, and keeps the state. -/
def modelRuntime (h64 : 2 ^ 32 < Usize.max) : psi_m.Runtime (List (BitVec 8)) where
  host_loopCallInst :=
    { call := fun c mem ctx dj ca =>
        (modelCall (layOf c (dj.val.map (·.bv)) ca.bv) h64).call c mem ctx dj ca }
  install := fun _ code => .ok ((⟨cb₀⟩, ⟨ex₀⟩), code.val.map (·.bv))

theorem modelRuntime_call (h64 : 2 ^ 32 < Usize.max) (c : List (BitVec 8))
    (mem : native_mem.NativeMem) (ctx : host_loop.Ctx) (dj : Slice U64) (ca : U64) :
    (modelRuntime h64).host_loopCallInst.call c mem ctx dj ca =
      (modelCall (layOf c (dj.val.map (·.bv)) ca.bv) h64).call c mem ctx dj ca := rfl

open Refines.JamRecompArm64 Bridge.Recomp in
/-- The model's data bases are accepted for every module meeting `ModOK`. -/
theorem model_basesOK (M : ModuleL) (hM : ModOK M) :
    BasesOK M (bAt cb₀ ex₀ 0 4294967296#64 8589934592#64 db₀) := by
  have e : bAt cb₀ ex₀ 0 4294967296#64 8589934592#64 db₀ = Bridge.RecompRt.basesOf
      ⟨17179869184#u64, 0#u64, 4294967296#u64, 8589934592#u64, 4611686035607257088#u64,
        17179869180#u64⟩ := rfl
  rw [e, ← basesProp_iff]
  obtain ⟨-, hc, hd⟩ := hM
  have e1 : (17179869184#u64).val = 17179869184 := rfl
  have e2 : (0#u64).val = 0 := rfl
  have e3 : (4294967296#u64).val = 4294967296 := rfl
  have e4 : (8589934592#u64).val = 8589934592 := rfl
  have e5 : (4611686035607257088#u64).val = 4611686035607257088 := rfl
  have e6 : (17179869180#u64).val = 17179869180 := rfl
  simp only [BasesProp, e1, e2, e3, e4, e5, e6, and_true]
  omega

/-- Two layouts agree on everything but the entry tables, which neither `Fixed`, `BufsAt` nor
    `LayoutDisjoint` reads. -/
structure Agree (L L' : Layout) : Prop where
  code : L.code = L'.code
  codeBase : L.codeBase = L'.codeBase
  memBase : L.memBase = L'.memBase
  permBase : L.permBase = L'.permBase
  ctxBase : L.ctxBase = L'.ctxBase
  djumpBase : L.djumpBase = L'.djumpBase
  djumpTable : L.djumpTable = L'.djumpTable
  exitAddr : L.exitAddr = L'.exitAddr
  callAddr : L.callAddr = L'.callAddr

theorem Agree.fixed {L L' : Layout} (h : Agree L L') {s : ArmState} (hF : Fixed target L s) :
    Fixed target L' s := by
  obtain ⟨c, cb, mb, pb, xb, db, dt, ea, ca⟩ := h
  rcases L with ⟨_, _, _, _, _, _, _, _, _, _, _⟩
  rcases L' with ⟨_, _, _, _, _, _, _, _, _, _, _⟩
  dsimp only at c cb mb pb xb db dt ea ca
  subst c cb mb pb xb db dt ea ca
  exact hF

theorem Agree.bufsAt {L L' : Layout} (h : Agree L L') {s : ArmState} {mem : native_mem.NativeMem}
    {ctx : host_loop.Ctx} (hB : BufsAt target L s mem ctx) : BufsAt target L' s mem ctx := by
  obtain ⟨c, cb, mb, pb, xb, db, dt, ea, ca⟩ := h
  rcases L with ⟨_, _, _, _, _, _, _, _, _, _, _⟩
  rcases L' with ⟨_, _, _, _, _, _, _, _, _, _, _⟩
  dsimp only at c cb mb pb xb db dt ea ca
  subst c cb mb pb xb db dt ea ca
  exact hB

theorem Agree.disj {L L' : Layout} (h : Agree L L') (hd : LayoutDisjoint L') : LayoutDisjoint L := by
  obtain ⟨c, cb, mb, pb, xb, db, dt, ea, ca⟩ := h
  rcases L with ⟨_, _, _, _, _, _, _, _, _, _, _⟩
  rcases L' with ⟨_, _, _, _, _, _, _, _, _, _, _⟩
  dsimp only at c cb mb pb xb db dt ea ca
  subst c cb mb pb xb db dt ea ca
  exact hd

open Refines.JamRecompArm64 Bridge.Recomp in
/-- **`NativeCallAt` is satisfiable**: the model runtime's call, from the state holding `M`'s code,
    meets `NativeCallAt` for `M` at (`cb₀`, `ex₀`), for every module meeting `ModOK`. -/
theorem model_nativeCallAt (M : ModuleL) (hM : ModOK M) (h64 : 2 ^ 32 < Usize.max) :
    NativeCallAt target M cb₀ ex₀ (modelRuntime h64).host_loopCallInst (· = M.code) := by
  intro c mem ctx dj ca hP hl hp hdj hca _
  subst hP
  have hb := model_basesOK M hM
  refine ⟨0, 4294967296#64, 8589934592#64, db₀, hb, ?_⟩
  have hA : Agree (layOf M.code (dj.val.map (·.bv)) ca.bv)
      (place M (bAt cb₀ ex₀ 0 4294967296#64 8589934592#64 db₀)) :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, by rw [hdj]; rfl, rfl, by rw [hca]; rfl⟩
  obtain ⟨s, hF, hpc, hB, himp⟩ := modelCall_ok (L := layOf M.code (dj.val.map (·.bv)) ca.bv)
    (hA.disj hb.1) hM.1 h64 M.code mem ctx dj ca hl hp
  have hF' := hA.fixed hF
  have hB' := hA.bufsAt hB
  have hpc' := hpc.trans hA.callAddr
  refine ⟨s, hF', hpc', hB', fun hreach => ?_⟩
  rw [modelRuntime_call]
  refine WP.spec_mono (himp hreach) ?_
  rintro r ⟨h1, k, h2, h3, h4⟩
  exact ⟨h1, k, h2, h3, hA.bufsAt h4⟩

open Refines.JamRecompArm64 Bridge.Recomp in
/-- **`NativeRuntime′` is satisfiable**: the model runtime meets it, given only h64. -/
theorem modelRuntime_ok (h64 : 2 ^ 32 < Usize.max) : NativeRuntime' target (modelRuntime h64) := by
  intro c code m _ _ hcode hM
  simp only [modelRuntime, WP.spec_ok]
  have hb := model_basesOK (moduleOf m) hM
  refine ⟨hb.2, (· = (moduleOf m).code), hcode, ?_⟩
  exact model_nativeCallAt (moduleOf m) hM h64

/-! ## The theorems applied to the witness -/

open Bridge.Recomp Bridge.RecompRt Bridge.Pvm Refines.JamRecompArm64 in
/-- **`psi_h_native_arm64` is not vacuous**: on ARM64, with the model runtime's call (meeting
    `NativeCallAt` by `model_nativeCallAt`) from the state holding the module's code, at the code
    base and return address the model installs at (which `place_code` accepts), and the
    `CountingHost` handler (meeting `HostRefinesWith` on the native memory by
    `counting_host_native`), the native host loop returns jam-lean's Ψ*_H. The only hypotheses left
    are a compiled module, memory representing μ, and `h64`. -/
theorem psi_h_native_model_counting (blob : Slice U8) (m : jam_recomp_arm64.module.Module)
    (hm : jam_recomp_arm64.compile.compile blob = .ok m) (pl : place.Placed)
    (hpl : place.place_code m ⟨cb₀⟩ ⟨ex₀⟩ = .ok (some pl)) (ctx : host_loop.Ctx)
    (mem : native_mem.NativeMem) (μ : PVM.Memory) (hμ : nativeRel mem μ) (i gas : U64) (ch : Bool)
    (regs : Std.Array U64 13#usize) (x : jam_pvm.psi_h.CountingHost) (h64 : 2 ^ 32 < Usize.max) :
    host_loop.psi_h_native (modelRuntime h64).host_loopCallInst
      (jam_pvm.psi_h.CountingHost.Insts.Jam_pvmPsi_hHost native_mem.NativeMem.Insts.Jam_pvmMemMem)
      blob pl (moduleOf m).code ctx mem i gas ch regs x ⦃ r =>
      statusOf r.1.1 = (PVM.psiHStar (byteArray blob) i.val (UInt64.ofNat gas.val) ch
        (regsOf regs) μ Refines.JamPvm.countingHostFn x).status ∧
      nativeRel r.2.2.2.1 (PVM.psiHStar (byteArray blob) i.val (UInt64.ofNat gas.val) ch
        (regsOf regs) μ Refines.JamPvm.countingHostFn x).mem ⦄ := by
  have hM := compilerOK_arm64 h64 blob
  rw [hm, WP.spec_ok] at hM
  have hcall := model_nativeCallAt (moduleOf m) hM.1 h64
  apply WP.spec_mono (psi_h_native_arm64 _ blob m hm ⟨cb₀⟩ ⟨ex₀⟩ pl hpl _ hcall _ _
    Refines.JamPvm.countingHostFn_gasNonIncreasing counting_host_native _ rfl ctx mem μ hμ i gas ch
    regs x h64)
  rintro r ⟨h1, -, -, -, -, -, h7⟩
  exact ⟨h1, h7⟩

open Bridge.Pvm in
/-- **`psi_m_native_arm64` is not vacuous**: with the model runtime (meeting `NativeRuntime′` by
    `modelRuntime_ok`) and the `CountingHost` handler, `psi_m_native` returns jam-lean's Ψ_M (gas
    used, output and handler context) for every blob, entry, gas and argument. Only hypothesis:
    `h64`. -/
theorem psi_m_native_model_counting (rt : List (BitVec 8)) (b a : Slice U8) (i : Usize) (gas : U64)
    (x : jam_pvm.psi_h.CountingHost) (h64 : 2 ^ 32 < Usize.max) :
    psi_m.psi_m_native (modelRuntime h64)
      (jam_pvm.psi_h.CountingHost.Insts.Jam_pvmPsi_hHost native_mem.NativeMem.Insts.Jam_pvmMemMem)
      rt b i gas a x ⦃ r =>
      r.1.1.val = (Refines.JamPvm.psiMOf Refines.JamPvm.countingHostFn b i gas a x).1 ∧
      invOutputOf r.1.2 = (Refines.JamPvm.psiMOf Refines.JamPvm.countingHostFn b i gas a x).2.1 ∧
      r.2.2 = (Refines.JamPvm.psiMOf Refines.JamPvm.countingHostFn b i gas a x).2.2 ⦄ :=
  psi_m_native_arm64 _ (modelRuntime_ok h64) _ _ Refines.JamPvm.countingHostFn_gasNonIncreasing
    counting_host_native rt b a i gas x h64

/-- **`InvokeRefines` for the recompiler is satisfiable**: over the model runtime, `Recomp` meets
    accumulation's `Invoke` contract on the native memory. Only hypothesis: `h64`. -/
theorem invokeRefines_recomp_model (h64 : 2 ^ 32 < Usize.max) :
    Refines.JamAccumulate.InvokeRefines
      (invoke.Recomp.Insts.Jam_accumulateInvokeInvokeNativeMem (modelRuntime h64)) nativeRel :=
  invokeRefines_recomp_arm64 _ (modelRuntime_ok h64) h64

/-- **`InvokeRefinesInv` for the recompiler is satisfiable**: over the model runtime. Only
    hypothesis: `h64`. -/
theorem invokeRefinesInv_recomp_model (h64 : 2 ^ 32 < Usize.max) :
    Refines.JamAccumulate.InvokeRefinesInv
      (invoke.Recomp.Insts.Jam_accumulateInvokeInvokeNativeMem (modelRuntime h64)) nativeRel :=
  invokeRefinesInv_recomp_arm64 _ (modelRuntime_ok h64) h64

end

end Recomp.Arm64.Model
