import Generated.JamCodec.Funs
import Generated.JamShuffle.Funs

/-! Differential test: the executable Lean that Aeneas generated against the compiled Rust.

`cargo run -p jam-difftest > cases.txt` writes the Rust outputs; then
`lake env lean --run DiffTest.lean cases.txt` runs the generated functions (`Generated/`) on the
same inputs and exits non-zero on any difference, or if a case does not parse.

This checks the trusted base (rustc, Charon, Aeneas and its standard-library models) empirically:
the proofs in `Refines/` are about the generated Lean, and this shows it computes what the Rust
binary computes on the tested inputs. -/

open Aeneas Aeneas.Std

namespace DiffTest

/-- Octets from hex; `-` is the empty string. -/
def parseHex (s : String) : Option (List Nat) :=
  if s == "-" then some [] else
  let cs := s.toList
  if cs.length % 2 != 0 then none else
  let digit (c : Char) : Option Nat :=
    if c.isDigit then some (c.toNat - '0'.toNat)
    else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10) else none
  let rec go : List Char → Option (List Nat)
    | a :: b :: rest => do pure (((← digit a) * 16 + (← digit b)) :: (← go rest))
    | _ => some []
  go cs

/-- An Aeneas `u8` vector holding `bs`; `none` if it would be longer than `usize::MAX`. -/
def vecOf (bs : List Nat) : Option (alloc.vec.Vec U8) :=
  let l := bs.map (fun b => (⟨BitVec.ofNat 8 b⟩ : U8))
  if h : l.length ≤ Usize.max then some (alloc.vec.Vec.from l h) else none

/-- An Aeneas `u8` slice holding `bs`; `none` if it would be longer than `usize::MAX`. -/
def sliceOf (bs : List Nat) : Option (Slice U8) :=
  let l := bs.map (fun b => (⟨BitVec.ofNat 8 b⟩ : U8))
  if h : l.length ≤ Usize.max then some (Slice.from l h) else none

/-- A comma-separated list of `u32`s as an Aeneas slice (`-` is empty). -/
def u32SliceOf (s : String) : Option (Slice U32) := do
  let ns ← if s == "-" then some [] else (s.splitOn ",").mapM String.toNat?
  let l := ns.map (fun n => (⟨BitVec.ofNat 32 n⟩ : U32))
  if h : l.length ≤ Usize.max then some (Slice.from l h) else none

/-- An Aeneas `u8` array of length 32 holding `bs`, if `bs` has 32 octets. -/
def hashOf (bs : List Nat) : Option (Std.Array U8 32#usize) :=
  let l := bs.map (fun b => (⟨BitVec.ofNat 8 b⟩ : U8))
  if h : l.length = (32#usize).val then some (.from l h) else none

/-- A comma-separated list of hashes (`-` if empty) as an Aeneas vector. -/
def hashVecOf (s : String) : Option (alloc.vec.Vec (Std.Array U8 32#usize)) := do
  let hs ← if s == "-" then some [] else (s.splitOn ",").mapM (fun t => do hashOf (← parseHex t))
  if h : hs.length ≤ Usize.max then some (alloc.vec.Vec.from hs h) else none

/-- A comma-separated list (`-` if empty) parsed element-wise into an Aeneas vector. -/
def vecOfList {α : Type} (s : String) (f : String → Option α) : Option (alloc.vec.Vec α) := do
  let xs ← if s == "-" then some [] else (s.splitOn ",").mapM f
  if h : xs.length ≤ Usize.max then some (alloc.vec.Vec.from xs h) else none

/-- An imported segment from `r:<hash>:<i>` or `p:<hash>:<i>`. -/
def importOf (s : String) : Option jam_codec.ImportSpec :=
  match s.splitOn ":" with
  | [k, h, i] => do
    let h ← hashOf (← parseHex h)
    let root ← if k == "r" then some (.Root h) else if k == "p" then some (.Package h) else none
    pure { root, index := ⟨BitVec.ofNat _ (← i.toNat?)⟩ }
  | _ => none

/-- An extrinsic reference from `<hash>:<len>`. -/
def extrinsicOf (s : String) : Option jam_codec.ExtrinsicSpec :=
  match s.splitOn ":" with
  | [h, l] => do pure { hash := ← hashOf (← parseHex h), len := ⟨BitVec.ofNat _ (← l.toNat?)⟩ }
  | _ => none

/-- A work result from `ok:<hex>` or `err:<1..6>`. -/
def workResultOf (s : String) : Option jam_codec.WorkResult :=
  match s.splitOn ":" with
  | ["ok", o] => do pure (.Ok (← vecOf (← parseHex o)))
  | ["err", "1"] => some (.Err .OutOfGas)
  | ["err", "2"] => some (.Err .Panic)
  | ["err", "3"] => some (.Err .BadExports)
  | ["err", "4"] => some (.Err .Oversize)
  | ["err", "5"] => some (.Err .Bad)
  | ["err", "6"] => some (.Err .Big)
  | _ => none

/-- A work digest from its 10 fields (see `jam-difftest`). -/
def workDigestOf : List String → Option jam_codec.WorkDigest
  | [s, c, y, g, l, u, i, x, z, e] => do
    let n (t : String) : Option U64 := do pure ⟨BitVec.ofNat _ (← t.toNat?)⟩
    let d : jam_codec.WorkDigest := {
      service := ⟨BitVec.ofNat _ (← s.toNat?)⟩, code_hash := ← hashOf (← parseHex c),
      payload_hash := ← hashOf (← parseHex y), gas_limit := ← n g, result := ← workResultOf l,
      gas_used := ← n u, import_count := ← n i, extrinsic_count := ← n x,
      extrinsic_size := ← n z, export_count := ← n e }
    pure d
  | _ => none

/-- A refinement context from its 8 fields (see `jam-difftest`). -/
def refineContextOf : List String → Option jam_codec.RefineContext
  | [a, n, s, b, l, t, r, p] => do
    let x : jam_codec.RefineContext := {
      anchor_hash := ← hashOf (← parseHex a), anchor_slot := ⟨BitVec.ofNat _ (← n.toNat?)⟩,
      anchor_state_root := ← hashOf (← parseHex s), anchor_acc_out_log := ← hashOf (← parseHex b),
      lookup_anchor_hash := ← hashOf (← parseHex l),
      lookup_anchor_slot := ⟨BitVec.ofNat _ (← t.toNat?)⟩,
      lookup_anchor_state_root := ← hashOf (← parseHex r), prerequisites := ← hashVecOf p }
    pure x
  | _ => none

/-- An availability specification from its 6 fields. -/
def availabilitySpecOf : List String → Option jam_codec.AvailabilitySpec
  | [p, l, u, k, e, n] => do
    let x : jam_codec.AvailabilitySpec := {
      package_hash := ← hashOf (← parseHex p), bundle_length := ⟨BitVec.ofNat _ (← l.toNat?)⟩,
      erasure_root := ← hashOf (← parseHex u), erasure_shards := ⟨BitVec.ofNat _ (← k.toNat?)⟩,
      segment_root := ← hashOf (← parseHex e), segment_count := ⟨BitVec.ofNat _ (← n.toNat?)⟩ }
    pure x
  | _ => none

/-- An Aeneas `u8` array of length 96 (a signature) holding `bs`, if `bs` has 96 octets. -/
def sigOf (bs : List Nat) : Option (Std.Array U8 96#usize) :=
  let l := bs.map (fun b => (⟨BitVec.ofNat 8 b⟩ : U8))
  if h : l.length = (96#usize).val then some (.from l h) else none

/-- An epoch marker from `-` or `<entropy>/<tickets_entropy>/<keys>`. -/
def epochMarkOf (s : String) : Option (Option jam_codec.EpochMark) :=
  if s == "-" then some none else
  match s.splitOn "/" with
  | [e, t, ks] => do
    let keyOf (k : String) : Option jam_codec.ValidatorKeys := match k.splitOn ":" with
      | [b, d] => do pure { bandersnatch := ← hashOf (← parseHex b), ed25519 := ← hashOf (← parseHex d) }
      | _ => none
    let m : jam_codec.EpochMark := {
      entropy := ← hashOf (← parseHex e), tickets_entropy := ← hashOf (← parseHex t),
      validators := ← vecOfList ks keyOf }
    pure (some m)
  | _ => none

/-- A winning-tickets marker from `-` or `w` then `:<id>:<attempt>` repeated. -/
def winnersOf (s : String) : Option (Option (alloc.vec.Vec jam_codec.Ticket)) :=
  if s == "-" then some none else
  match s.splitOn ":" with
  | "w" :: rest => do
    let rec go : List String → Option (List jam_codec.Ticket)
      | i :: a :: more => do
        let t : jam_codec.Ticket := { id := ← hashOf (← parseHex i), attempt := ⟨BitVec.ofNat _ (← a.toNat?)⟩ }
        pure (t :: (← go more))
      | [] => some []
      | _ => none
    let ts ← go rest
    if h : ts.length ≤ Usize.max then some (some (alloc.vec.Vec.from ts h)) else none
  | _ => none

/-- A list's last element and the rest. -/
def splitLast (xs : List String) : Option (List String × String) := do
  pure (xs.dropLast, ← xs.getLast?)

/-- The octets of an `ok` result; `none` for a panic or divergence. -/
def okBytes (r : Result (alloc.vec.Vec U8)) : Option (List Nat) :=
  match r.match with
  | .ok v => some (v.val.map (·.val))
  | _ => none

/-- Comma-separated decimals; `-` is the empty list. -/
def parseNums (s : String) : Option (List Nat) :=
  if s == "-" then some [] else (s.splitOn ",").mapM String.toNat?

/-- `u32` values as Aeneas scalars; `none` if one is out of range. -/
def u32s (xs : List Nat) : Option (List U32) :=
  xs.mapM fun x => if x < 2 ^ 32 then some ⟨BitVec.ofNat 32 x⟩ else none

/-- An Aeneas `u32` vector holding `xs`. -/
def vecU32 (xs : List Nat) : Option (alloc.vec.Vec U32) := do
  let l ← u32s xs
  if h : l.length ≤ Usize.max then some (alloc.vec.Vec.from l h) else none

/-- An Aeneas `u32` slice holding `xs`. -/
def sliceU32 (xs : List Nat) : Option (Slice U32) := do
  let l ← u32s xs
  if h : l.length ≤ Usize.max then some (Slice.from l h) else none

/-- The values of an `ok` `u32` vector; `none` for a panic or divergence. -/
def okU32s (r : Result (alloc.vec.Vec U32)) : Option (List Nat) :=
  match r.match with
  | .ok v => some (v.val.map (·.val))
  | _ => none

/-- Run one case; `none` if it does not parse, else whether Lean agrees with Rust. -/
def runCase (line : String) : Option Bool :=
  match line.splitOn " " with
  | ["encode_fixed", l, x, pre, out] => do
    let pre ← parseHex pre
    let out ← parseHex out
    let r := jam_codec.encode_fixed ⟨BitVec.ofNat _ (← l.toNat?)⟩ ⟨BitVec.ofNat _ (← x.toNat?)⟩
      (← vecOf pre)
    pure (okBytes r == some out)
  | ["shuffle", sv, rv, out] => do
    let out ← parseNums out
    let r := jam_shuffle.shuffle core.marker.CopyU32 (← vecU32 (← parseNums sv))
      (← sliceU32 (← parseNums rv))
    pure (okU32s r == some out)
  | ["encode_nat", x, pre, out] => do
    let pre ← parseHex pre
    let out ← parseHex out
    let r := jam_codec.encode_nat ⟨BitVec.ofNat _ (← x.toNat?)⟩ (← vecOf pre)
    pure (okBytes r == some out)
  | ["encode_var", b, pre, out] => do
    let b ← parseHex b
    let pre ← parseHex pre
    let out ← parseHex out
    pure (okBytes (jam_codec.encode_var (← sliceOf b) (← vecOf pre)) == some out)
  | ["encode_var_seq_u32", xs, pre, out] => do
    let pre ← parseHex pre
    let out ← parseHex out
    let r := jam_codec.encode_var_seq jam_codec.U32.Insts.Jam_codecEncode (← u32SliceOf xs) (← vecOf pre)
    pure (okBytes r == some out)
  | ["decode_nat", bs, pos, res] => do
    let bs ← parseHex bs
    let pos ← pos.toNat?
    let expected : Option (Nat × Nat) ← if res == "-" then some none else
      match res.splitOn "," with
      | [x, p] => do pure (some ((← x.toNat?), (← p.toNat?)))
      | _ => none
    let r := jam_codec.decode_nat (← sliceOf bs) ⟨BitVec.ofNat _ pos⟩
    match r.match with
    | .ok v => pure (v.map (fun p => (p.1.val, p.2.val)) == expected)
    | _ => pure false
  | "work_digest" :: rest => do
    let (fs, out) ← splitLast rest
    let d ← workDigestOf fs
    pure (okBytes (jam_codec.WorkDigest.Insts.Jam_codecEncode.encode d (alloc.vec.Vec.new U8)) ==
      some (← parseHex out))
  | "refine_context" :: rest => do
    let (fs, out) ← splitLast rest
    let x ← refineContextOf fs
    pure (okBytes (jam_codec.RefineContext.Insts.Jam_codecEncode.encode x (alloc.vec.Vec.new U8)) ==
      some (← parseHex out))
  | ["work_report", sp, cx, core, a, g, t, l, ds, out] => do
    let spec ← availabilitySpecOf (sp.splitOn "/")
    let context ← refineContextOf (cx.splitOn "/")
    let pairOf (e : String) : Option jam_codec.HashPair := match e.splitOn ":" with
      | [k, v] => do pure { key := ← hashOf (← parseHex k), value := ← hashOf (← parseHex v) }
      | _ => none
    let r : jam_codec.WorkReport := {
      spec, context, core := ⟨BitVec.ofNat _ (← core.toNat?)⟩,
      authorizer_hash := ← hashOf (← parseHex a), auth_gas_used := ⟨BitVec.ofNat _ (← g.toNat?)⟩,
      auth_trace := ← vecOf (← parseHex t), segment_root_lookup := ← vecOfList l pairOf,
      digests := ← vecOfList ds (fun d => workDigestOf (d.splitOn "/")) }
    pure (okBytes (jam_codec.WorkReport.Insts.Jam_codecEncode.encode r (alloc.vec.Vec.new U8)) ==
      some (← parseHex out))
  | ["work_item", sv, c, g, a, e, y, is, xs, out] => do
    let w : jam_codec.WorkItem := {
      service := ⟨BitVec.ofNat _ (← sv.toNat?)⟩, code_hash := ← hashOf (← parseHex c),
      payload := ← vecOf (← parseHex y), refine_gas_limit := ⟨BitVec.ofNat _ (← g.toNat?)⟩,
      accumulate_gas_limit := ⟨BitVec.ofNat _ (← a.toNat?)⟩,
      export_count := ⟨BitVec.ofNat _ (← e.toNat?)⟩, import_segments := ← vecOfList is importOf,
      extrinsics := ← vecOfList xs extrinsicOf }
    let out ← parseHex out
    pure (okBytes (jam_codec.WorkItem.Insts.Jam_codecEncode.encode w (alloc.vec.Vec.new U8)) ==
      some out)
  | ["header", p, r, x, slot, e, wm, o, a, v, sl, out] => do
    let h : jam_codec.Header := {
      parent := ← hashOf (← parseHex p), prior_state_root := ← hashOf (← parseHex r),
      extrinsic_hash := ← hashOf (← parseHex x), slot := ⟨BitVec.ofNat _ (← slot.toNat?)⟩,
      epoch_mark := ← epochMarkOf e, winners_mark := ← winnersOf wm,
      offenders_mark := ← hashVecOf o, author_index := ⟨BitVec.ofNat _ (← a.toNat?)⟩,
      vrf_sig := ← sigOf (← parseHex v), seal_sig := ← sigOf (← parseHex sl) }
    pure (okBytes (jam_codec.Header.Insts.Jam_codecEncode.encode h (alloc.vec.Vec.new U8)) ==
      some (← parseHex out))
  | _ => none

end DiffTest

def main (args : List String) : IO UInt32 := do
  let [path] := args | IO.eprintln "usage: DiffTest.lean CASES"; return 2
  let lines := (← IO.FS.lines path).filter (· ≠ "")
  let mut bad := 0
  for line in lines do
    match DiffTest.runCase line with
    | some true => pure ()
    | some false => bad := bad + 1; IO.eprintln s!"MISMATCH {line}"
    | none => bad := bad + 1; IO.eprintln s!"UNPARSED {line}"
  IO.println s!"{lines.size} cases, {bad} failures"
  return if bad == 0 && lines.size > 0 then 0 else 1
