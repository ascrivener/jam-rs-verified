import DiffTest.JamCodec
import DiffTest.JamBlocks
import DiffTest.JamAssurances
import DiffTest.JamDisputes
import Generated.JamBlock.Funs
import Bridge.JamCodec
import JAM.BlockImport

/-! Differential cases for `crates/jam-block` (written by `crates/jam-difftest/src/block.rs`). -/

open Aeneas Aeneas.Std

namespace DiffTest.JamBlock

open DiffTest

/-- The case tags this module checks. -/
def tags : List String :=
  ["header_hash", "extrinsic", "block"]

/-- The octets of an `ok` array result. -/
def okArr {n : Usize} (r : Result (Array U8 n)) : Option (List Nat) :=
  match r.match with
  | .ok v => some (v.val.map (·.val))
  | _ => none

/-- Items of a list token: `-` for none, else `sep`-separated. -/
def itemsOf {α : Type} (sep : String) (s : String) (f : String → Option α) : Option (alloc.vec.Vec α) := do
  let l ← if s == "-" then some [] else (s.splitOn sep).mapM f
  DiffTest.JamDisputes.toVec l

def ticketProofOf (s : String) : Option jam_codec.TicketProof :=
  match s.splitOn ":" with
  | [a, p] => do pure { attempt := ⟨BitVec.ofNat _ (← a.toNat?)⟩, proof := ← DiffTest.JamDisputes.toArr (← parseHex p) }
  | _ => none

def preimageOf (s : String) : Option jam_codec.Preimage :=
  match s.splitOn ":" with
  | [r, d] => do pure { requester := ← DiffTest.JamBlocks.u32Of r, blob := ← vecOf (← parseHex d) }
  | _ => none

/-- An extrinsic from its seven text fields (as `crates/jam-difftest/src/block.rs` writes them). -/
def extrinsicOf : List String → Option jam_codec.Extrinsic
  | [ts, ps, gs, as_, vs, cs, fs] => do
    pure {
      tickets := ← itemsOf "," ts ticketProofOf, preimages := ← itemsOf "," ps preimageOf,
      guarantees := ← itemsOf "~" gs DiffTest.JamBlocks.guaranteeOf,
      assurances := ← itemsOf "," as_ DiffTest.JamAssurances.assuranceOf,
      disputes := { verdicts := ← itemsOf "," vs DiffTest.JamDisputes.verdictOf,
                    culprits := ← itemsOf "," cs DiffTest.JamDisputes.culpritOf,
                    faults := ← itemsOf "," fs DiffTest.JamDisputes.faultOf } }
  | _ => none

/-- Run one case (its words); `none` if it does not parse, else whether Lean agrees with Rust:
    the generated `header_hash` (with the generated `jam_hash::Blake2b`) and jam-lean's
    `JAM.Header.hash` of the bridged header must both give the Rust hash. -/
def runCase (ws : List String) : Option Bool :=
  match ws with
  | ["header_hash", p, r, x, slot, e, wm, o, a, v, sl, out] => do
    let h ← DiffTest.JamCodec.headerOf [p, r, x, slot, e, wm, o, a, v, sl]
    let out ← parseHex out
    let res := jam_block.encode.header_hash jam_hash.blake2b.Blake2b.Insts.Jam_hashBlake2b256 h
    let spec := (JAM.Header.hash (Bridge.header h)).map (·.toNat)
    pure (okArr res == some out && spec == out)
  | ["extrinsic", ts, ps, gs, as_, vs, cs, fs, enc, hash] => do
    let x ← extrinsicOf [ts, ps, gs, as_, vs, cs, fs]
    let enc ← parseHex enc
    let hash ← parseHex hash
    let e := okBytes
      (jam_codec.Extrinsic.Insts.Jam_codecEncode.encode x (alloc.vec.Vec.new U8))
    let espec := (Bridge.extrinsic x).encode.map (·.toNat)
    let h := jam_block.encode.extrinsic_hash jam_hash.blake2b.Blake2b.Insts.Jam_hashBlake2b256 x
    let hspec := (JAM.Extrinsic.hash (Bridge.extrinsic x)).map (·.toNat)
    pure (e == some enc && espec == enc && okArr h == some hash && hspec == hash)
  | ["block", p, r, x, slot, e, wm, o, a, v, sl, ts, ps, gs, as_, vs, cs, fs, enc] => do
    let header ← DiffTest.JamCodec.headerOf [p, r, x, slot, e, wm, o, a, v, sl]
    let extrinsic ← extrinsicOf [ts, ps, gs, as_, vs, cs, fs]
    let b : jam_codec.Block := { header, extrinsic }
    let enc ← parseHex enc
    let out := okBytes (jam_codec.Block.Insts.Jam_codecEncode.encode b (alloc.vec.Vec.new U8))
    pure (out == some enc && (Bridge.block b).encode.map (·.toNat) == enc)
  | _ => none

end DiffTest.JamBlock
