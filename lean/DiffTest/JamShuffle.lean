import DiffTest.Common
import Generated.JamShuffle.Funs
import JAM.Shuffle

/-! Differential cases for `crates/jam-shuffle` (written by `crates/jam-difftest/src/shuffle.rs`). -/

open Aeneas Aeneas.Std

namespace DiffTest.JamShuffle

open DiffTest

/-- The case tags this module checks. -/
def tags : List String :=
  ["shuffle", "seq_from_hash", "shuffle_hash"]

/-- The hash parameter of `jam_shuffle` on the Lean side: jam-lean's own $\mathcal{H}$
    (`JAM.Blake2b.hash256`), so these cases also check the proved Rust `jam_hash::Blake2b` against it. -/
def blake2bInst : jam_hash.Blake2b256 Unit where
  hash256 m :=
    let d := (JAM.Blake2b.hash256
      ⟨(m.val.map fun b => UInt8.ofNat b.val).toArray⟩).toList.map
        fun b => (⟨BitVec.ofNat 8 b.toNat⟩ : U8)
    if h : d.length = (32#usize).val then .ok (Array.make 32#usize d h) else .fail .panic

/-- Run one case (its words); `none` if it does not parse, else whether Lean agrees with Rust. -/
def runCase (ws : List String) : Option Bool :=
  match ws with
  | ["shuffle", sv, rv, out] => do
    let out ← parseNums out
    let r := jam_shuffle.shuffle core.marker.CopyU32 (← vecU32 (← parseNums sv))
      (← sliceU32 (← parseNums rv))
    pure (okU32s r == some out)
  | ["seq_from_hash", l, h, out] => do
    let out ← parseNums out
    let r := jam_shuffle.seq_from_hash blake2bInst ⟨BitVec.ofNat _ (← l.toNat?)⟩
      (← sliceOf (← parseHex h))
    pure (okU32s r == some out)
  | ["shuffle_hash", n, h, out] => do
    let out ← parseNums out
    let r := jam_shuffle.shuffle_hash core.marker.CopyU32 blake2bInst
      (← vecU32 (List.range (← n.toNat?))) (← sliceOf (← parseHex h))
    pure (okU32s r == some out)
  | _ => none

end DiffTest.JamShuffle
