import RecompArm64.Templates.MemTemplate

/-!
# The shared memory slow path (group 2b): its code

Placed at `S = stubBase + stubs.mem_slow`. Word layout (offsets from `S`):

| words | what |
|---|---|
| 0–15 | entry `j = slowIndex n w`: `MOVZ X16, #n ; B common_w` |
| 16–30 | `common_r` (loads): two page checks, then the octet loop into X15, `RET` |
| 31–46 | `common_w` (stores): two page checks, then the octet loop from X15, `RET` |
| 47–49 | `bad2`: X17 := (a + n − 1) mod 2^32, `B exc` |
| 50 | `bad1`: X17 := a (falls into `exc`) |
| 51–58 | `exc`: X17 := page base; below 2^16 `B.LO` the panic stub; else X13 := 4 (F), X15 := ı, X14 := page base, `B` the exit stub |

Inputs (`SlowPathOK`): X13 = a, X14 = ı, X15 = the value (stores), X16 is overwritten with n,
X30 = the return address. Scratch: X13–X17. Addresses are 32-bit sums (`ADD W`), so the 2^32 wrap
is free. Branches to the panic and exit stubs use offset fields given by the layout
(`panicF` for the `B.LO` at word 54, `exitF` for the `B` at word 58).
-/

namespace Recomp.Arm64.Mem

open RecompilerCore Spec.Recomp

/-- Word-offset field for a branch from word `from` to word `to` of the stub. -/
def off19 (fr dst : Nat) : BitVec 19 := BitVec.ofInt 19 ((dst : Int) - fr)
def off26 (fr dst : Nat) : BitVec 26 := BitVec.ofInt 26 ((dst : Int) - fr)

/-- Entry `j` (words `2j`, `2j + 1`). -/
def stubEntry (j : Nat) : List ArmInst :=
  let n := match j % 4 with | 0 => 1 | 1 => 2 | 2 => 4 | _ => 8
  let target := if j < 4 then 16 else 31
  [movz (X 16) 0 (BitVec.ofNat 16 n), bImm (off26 (2 * j + 1) target)]

/-- `common_r` (words 16–30). -/
def commonR : List ArmInst :=
  [lsrImm (X 17) (X 13) 12#6, ldstReg 0#2 1#2 (X 17) permBaseReg (X 17), cbzW (X 17) (off19 18 50),
   addRegW (X 17) (X 13) (X 16), subImmW (X 17) (X 17) 1#12, lsrImm (X 17) (X 17) 12#6,
   ldstReg 0#2 1#2 (X 17) permBaseReg (X 17), cbzW (X 17) (off19 23 47),
   movz (X 15) 0 0#16,
   -- loop (words 25–29)
   subImmW (X 16) (X 16) 1#12, addRegW (X 17) (X 13) (X 16),
   ldstReg 0#2 1#2 (X 17) memBaseReg (X 17), orrLsl (X 15) (X 17) (X 15) 8#6,
   cbnzW (X 16) (off19 29 25),
   retReg linkReg]

/-- `common_w` (words 31–46). -/
def commonW : List ArmInst :=
  [lsrImm (X 17) (X 13) 12#6, ldstReg 0#2 1#2 (X 17) permBaseReg (X 17), cmpImm (X 17) 2#12 0#1,
   bCond 0b0001#4 (off19 34 50),
   addRegW (X 17) (X 13) (X 16), subImmW (X 17) (X 17) 1#12, lsrImm (X 17) (X 17) 12#6,
   ldstReg 0#2 1#2 (X 17) permBaseReg (X 17), cmpImm (X 17) 2#12 0#1,
   bCond 0b0001#4 (off19 40 47),
   -- loop (words 41–45)
   ldstReg 0#2 0#2 (X 15) memBaseReg (X 13), addImmW (X 13) (X 13) 1#12,
   lsrImm (X 15) (X 15) 8#6, subImmW (X 16) (X 16) 1#12, cbnzW (X 16) (off19 45 41),
   retReg linkReg]

/-- `bad2`, `bad1`, `exc` (words 47–58). -/
def excCode (panicF : BitVec 19) (exitF : BitVec 26) : List ArmInst :=
  [addRegW (X 17) (X 13) (X 16), subImmW (X 17) (X 17) 1#12, bImm (off26 49 51),
   lsrImm (X 17) (X 13) 0#6,
   lsrImm (X 17) (X 17) 12#6, lslImm (X 17) (X 17) 12#6, cmpImm (X 17) 16#12 1#1,
   bCond 0b0011#4 panicF,
   movz (X 13) 0 4#16, lsrImm (X 15) (X 14) 0#6, lsrImm (X 14) (X 17) 0#6, bImm exitF]

/-- **The slow-path stub.** -/
def slowStub (panicF : BitVec 19) (exitF : BitVec 26) : List ArmInst :=
  ((List.range 8).flatMap stubEntry) ++ commonR ++ commonW ++ excCode panicF exitF

theorem slowStub_length (panicF : BitVec 19) (exitF : BitVec 26) :
    (slowStub panicF exitF).length = 59 := by
  simp [slowStub, stubEntry, commonR, commonW, excCode, List.range_succ]

/-- The entry of (n, w): word `2 · slowIndex n w`. -/
def slowEntryAt (S : BitVec 64) (n : Nat) (w : Bool) : BitVec 64 :=
  S + BitVec.ofNat 64 (8 * slowIndex n w)

end Recomp.Arm64.Mem
