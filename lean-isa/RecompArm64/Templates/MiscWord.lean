import RecompArm64.Templates.MiscInsts
import Mathlib.Tactic.IntervalCases
import PVMLemmas.Memory

/-!
# Words in memory: what the stubs' 64-bit loads and stores do to the core's `readWord`

Kernel-only (no LNSym lemma proved by `bv_decide` is used: the byte lemmas are
`PVMLemmas.read_mem_write_mem_bytes_eq/_ne`).
-/

namespace Recomp.Arm64.Misc

open Recomp.Arm64 RecompilerCore

/-- The core's little-endian word, byte by byte. -/
theorem readWord_bytes (s : ArmState) (a : BitVec 64) :
    target.isa.readWord s a =
      (List.range 8).foldr (fun k (acc : BitVec 64) => (acc <<< 8) ||| (read_mem (a + BitVec.ofNat 64 k) s).zeroExtend 64) (0 : BitVec 64) :=
  rfl

/-- Reassembling the eight bytes of a word gives the word. -/
theorem assemble_extract (v : BitVec 64) :
    (List.range 8).foldr (fun k (acc : BitVec 64) => (acc <<< 8) ||| (v.extractLsb' (8 * k) 8).zeroExtend 64) (0 : BitVec 64) = v := by
  simp only [List.range, List.range.loop, List.foldr]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.zeroExtend_eq_setWidth,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp

/-- Two words' bytes agree, so the words agree. -/
theorem readWord_congr {s s' : ArmState} {a : BitVec 64}
    (h : ∀ k, k < 8 → read_mem (a + BitVec.ofNat 64 k) s' = read_mem (a + BitVec.ofNat 64 k) s) :
    target.isa.readWord s' a = target.isa.readWord s a := by
  simp only [Isa.readWord, List.range, List.range.loop, List.foldr]
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide),
    h 5 (by decide), h 6 (by decide), h 7 (by decide)]

/-- A 64-bit store, read back. -/
theorem readWord_write_same (s : ArmState) (a v : BitVec 64) :
    target.isa.readWord (write_mem_bytes 8 a v s) a = v := by
  rw [readWord_bytes]
  conv => rhs; rw [← assemble_extract v]
  simp only [List.range, List.range.loop, List.foldr]
  have hb := fun k (hk : k < 8) => PVMLemmas.read_mem_write_mem_bytes_eq 8 k a v s hk (by decide)
  rw [hb 0 (by decide), hb 1 (by decide), hb 2 (by decide), hb 3 (by decide), hb 4 (by decide),
    hb 5 (by decide), hb 6 (by decide), hb 7 (by decide)]

/-- A 64-bit store leaves a word whose bytes are all at least 8 past it alone. -/
theorem readWord_write_other (s : ArmState) (a b v : BitVec 64)
    (h : ∀ k, k < 8 → 8 ≤ (b + BitVec.ofNat 64 k - a).toNat) :
    target.isa.readWord (write_mem_bytes 8 a v s) b = target.isa.readWord s b :=
  readWord_congr fun k hk => PVMLemmas.read_mem_write_mem_bytes_ne 8 _ a v s (h k hk)

/-- LNSym's 8-byte load is the core's little-endian `readWord` (as group 2c's `readWord_eq`). -/
theorem readWord_eq_bytes (s : ArmState) (a : BitVec 64) :
    target.isa.readWord s a = read_mem_bytes 8 a s := by
  simp only [Isa.readWord, List.range, List.range.loop, List.foldr, read_mem_bytes,
    BitVec.add_assoc]
  simp only [show (1#64 : BitVec 64) + 1#64 = 2#64 by decide, show (1#64 : BitVec 64) + 2#64 = 3#64 by decide,
    show (1#64 : BitVec 64) + 3#64 = 4#64 by decide, show (1#64 : BitVec 64) + 4#64 = 5#64 by decide,
    show (1#64 : BitVec 64) + 5#64 = 6#64 by decide, show (1#64 : BitVec 64) + 6#64 = 7#64 by decide]
  rw [show a + 0#64 = a by simp]
  generalize read_mem (a + 7#64) s = b7
  generalize read_mem (a + 6#64) s = b6
  generalize read_mem (a + 5#64) s = b5
  generalize read_mem (a + 4#64) s = b4
  generalize read_mem (a + 3#64) s = b3
  generalize read_mem (a + 2#64) s = b2
  generalize read_mem (a + 1#64) s = b1
  generalize read_mem a s = b0
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_zero]
  interval_cases i <;> simp

end Recomp.Arm64.Misc
