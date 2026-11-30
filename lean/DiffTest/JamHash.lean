import DiffTest.Common
import Generated.JamHash.Funs
import JAM.Blake2b
import JamCrypto.RingTranscript
import JAM.Keccak
import JAM.Sha512

/-! Differential cases for `crates/jam-hash` (written by `crates/jam-difftest/src/hash.rs`). -/

open Aeneas Aeneas.Std

namespace DiffTest.JamHash

open DiffTest

/-- The case tags this module checks. -/
def tags : List String :=
  ["blake2b256", "keccak256", "shake128", "sha512"]

/-- The octets of an `ok` array result. -/
def okArr {n : Usize} (r : Result (Array U8 n)) : Option (List Nat) :=
  match r.match with
  | .ok v => some (v.val.map (·.val))
  | _ => none

/-- Run one case (its words); `none` if it does not parse, else whether Lean agrees with Rust:
    the generated function and jam-lean's (`JAM.Blake2b.hash256`, `JAM.Keccak.keccak256`) must both
    give the Rust digest. -/
def runCase (ws : List String) : Option Bool :=
  match ws with
  | ["blake2b256", m, out] => do
    let bs ← parseHex m
    let out ← parseHex out
    let r := jam_hash.blake2b.hash256 (← sliceOf bs)
    let spec := (JAM.Blake2b.hash256 ⟨(bs.map UInt8.ofNat).toArray⟩).toList.map (·.toNat)
    pure (okArr r == some out && spec == out)
  | ["keccak256", m, out] => do
    let bs ← parseHex m
    let out ← parseHex out
    let r := jam_hash.keccak.keccak256 (← sliceOf bs)
    let spec := (JAM.Keccak.keccak256 ⟨(bs.map UInt8.ofNat).toArray⟩).toList.map (·.toNat)
    pure (okArr r == some out && spec == out)
  | ["shake128", m, n, out] => do
    let bs ← parseHex m
    let out ← parseHex out
    let n ← n.toNat?
    let r := jam_hash.shake.shake128 (← sliceOf bs) ⟨BitVec.ofNat _ n⟩
    let spec := (JamCrypto.Ring.shake128 (bs.map UInt8.ofNat) n).map (·.toNat)
    pure (okBytes r == some out && spec == out)
  | ["sha512", m, out] => do
    let bs ← parseHex m
    let out ← parseHex out
    let r := jam_hash.sha512.sha512 (← sliceOf bs)
    let spec := (JAM.Sha512.hash (bs.map UInt8.ofNat)).map (·.toNat)
    pure (okArr r == some out && spec == out)
  | _ => none

end DiffTest.JamHash
