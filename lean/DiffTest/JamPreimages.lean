import DiffTest.JamAccount
import Generated.JamPreimages.Funs

/-! Differential cases for `crates/jam-preimages` (written by `crates/jam-difftest/src/preimages.rs`).
The hash parameter is jam-lean's own $\mathcal{H}$ (`DiffTest.JamAccount.blake2bInst`). -/

open Aeneas Aeneas.Std

namespace DiffTest.JamPreimages

open DiffTest DiffTest.JamAccount jam_preimages

/-- The case tags this module checks. -/
def tags : List String := ["pre"]

def hashOf (bs : List Nat) : Option (Array U8 32#usize) := do okv (blake2bInst.hash256 (← sliceOf bs))

/-- Accounts built from requests `s.data.hist`, as the Rust side builds them. -/
def build (s : String) : Option (jam_collections.SortedMap U32 jam_account.ServiceAccount) := do
  let es := if s == "-" then [] else s.splitOn ","
  es.foldlM (fun d e => do
    let [sv, data, t] := e.splitOn "." | none
    let s ← u32Of sv
    let bs ← parseHex data
    let ts ← if t == "-" then some [] else (t.splitOn ":").mapM String.toNat?
    let d ← if (← okv (jam_collections.SortedMap.contains jam_collections.U32.Insts.Jam_collectionsKey d s))
      then some d
      else okv (jam_collections.SortedMap.insert jam_collections.U32.Insts.Jam_collectionsKey d s emptyAccount)
    let (o, back) ← okv (jam_collections.SortedMap.get_mut jam_collections.U32.Insts.Jam_collectionsKey d s)
    let a ← o
    let (_, a') ← okv (jam_account.ServiceAccount.request_set blake2bInst a (← hashOf bs)
      ⟨BitVec.ofNat 32 bs.length⟩ (← sliceU32 ts))
    pure (back (some a')))
    (alloc.vec.Vec.new _)

def preimageOf (e : String) : Option jam_codec.Preimage := do
  let [sv, data] := e.splitOn "." | none
  pure { requester := ← u32Of sv, blob := ← vecOf (← parseHex data) }

def errIndex : PreimageError → Nat
  | .NotSortedUnique => 0 | .Unneeded => 1 | .TooMany => 2 | .TooMuchData => 3

/-- Run one case (its words); `none` if it does not parse, else whether Lean agrees with Rust. -/
def runCase (ws : List String) : Option Bool :=
  match ws with
  | ["pre", slot, prior, post, xs, out] => do
    let ps ← if xs == "-" then some [] else (xs.splitOn ",").mapM preimageOf
    let r ← okv (preimages blake2bInst (← build prior) (← build post) (← sliceOf' ps) (← u32Of slot))
    match r with
    | .Err e => pure (out == s!"e{errIndex e}")
    | .Ok d => do
      let parts ← ps.mapM fun p => do
        let h ← hashOf (p.blob.val.map (·.val))
        match ← okv (jam_collections.SortedMap.get jam_collections.U32.Insts.Jam_collectionsKey d p.requester) with
        | none => pure "n"
        | some a => do
          let q ← okv (jam_account.ServiceAccount.request_get blake2bInst a h
            ⟨BitVec.ofNat 64 p.blob.val.length⟩)
          let held ← okv (jam_collections.SortedMap.contains
            jam_collections.ArrayU832.Insts.Jam_collectionsKey a.preimages h)
          pure s!"{optSlots q}p{if held then 1 else 0}"
      pure (out == "o" ++ ",".intercalate parts)
  | _ => none
where
  sliceOf' (l : List jam_codec.Preimage) : Option (Slice jam_codec.Preimage) :=
    if h : l.length ≤ Usize.max then some (Slice.from l h) else none

end DiffTest.JamPreimages
