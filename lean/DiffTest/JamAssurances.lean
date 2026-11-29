import DiffTest.JamBlocks
import DiffTest.JamShuffle
import Generated.JamAssurances.Funs

/-! Differential cases for `crates/jam-assurances` (written by
`crates/jam-difftest/src/assurances.rs`). Blake2b is jam-lean's (`DiffTest.JamShuffle.blake2bInst`);
`EdVerify` is the stub of the Rust side (the signature's first octet is the key's). -/

open Aeneas Aeneas.Std

namespace DiffTest.JamAssurances

open DiffTest DiffTest.JamCodec DiffTest.JamBlocks

/-- The case tags this module checks. -/
def tags : List String := ["assurances"]

/-- The stub `EdVerify`: accepts exactly when the signature's first octet equals the key's. -/
def stubEd : jam_ed25519.EdVerify Unit where
  ed_verify k _ s := .ok (match k.val, s.val with
    | a :: _, b :: _ => a.val == b.val
    | _, _ => false)

/-- An assurance from `bits:v:sig`. -/
def assuranceOf (s : String) : Option jam_codec.Assurance :=
  match s.splitOn ":" with
  | [bs, v, sg] => do
    pure { bitfield := ← vecBool (← bitsOf bs), assurer := ← u16Of v, signature := ← sigOf (← parseHex sg) }
  | _ => none

/-- Run one case (its words); `none` if it does not parse, else whether Lean agrees with Rust. -/
def runCase (ws : List String) : Option Bool :=
  match ws with
  | ["assurances", timeout, slot, parent, keys, post, rho, xs, out] => do
    let i : jam_assurances.AssurancesInput := {
      slot := ← u32Of slot, parent := ← hashOf (← parseHex parent), active_ed := ← hashVecOf keys,
      post_active_count := ← u32Of post }
    let xs ← vecOfList xs assuranceOf
    let r := jam_assurances.assurances DiffTest.JamShuffle.blake2bInst stubEd (← u32Of timeout) i (← rhoOf rho)
      (alloc.vec.Vec.deref xs)
    match r.match with
    | .ok (.Err e) => pure (out == s!"err:{e.ctorIdx}")
    | .ok (.Ok (rs, rho')) => do
      let rsS ← if rs.val.isEmpty then some "." else do
        let es ← rs.val.mapM (encHex jam_codec.WorkReport.Insts.Jam_codecEncode.encode)
        pure (",".intercalate es)
      pure (out == s!"ok:{rsS};{← rhoEncoding rho'.val}")
    | _ => pure false
  | _ => none

end DiffTest.JamAssurances
