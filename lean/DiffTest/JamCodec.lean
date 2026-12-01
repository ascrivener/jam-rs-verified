import DiffTest.Common
import Generated.JamCodec.Funs

/-! Differential cases for `crates/jam-codec` (written by `crates/jam-difftest/src/codec.rs`). -/

open Aeneas Aeneas.Std

namespace DiffTest.JamCodec

open DiffTest

/-- The case tags this module checks. -/
def tags : List String :=
  ["encode_fixed", "encode_nat", "encode_var", "encode_var_seq_u32", "decode_nat", "work_digest",
   "refine_context", "work_report", "work_item", "header",
   "decode_header", "decode_extrinsic", "decode_block"]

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
def bsSigOf (bs : List Nat) : Option (Std.Array U8 96#usize) :=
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

/-- A header from its ten text fields, as `crates/jam-difftest/src/codec.rs` writes them
    (`gen_header`). Shared with `DiffTest.JamBlock`. -/
def headerOf : List String → Option jam_codec.Header
  | [p, r, x, slot, e, wm, o, a, v, sl] => do
    pure {
      parent := ← hashOf (← parseHex p), prior_state_root := ← hashOf (← parseHex r),
      extrinsic_hash := ← hashOf (← parseHex x), slot := ⟨BitVec.ofNat _ (← slot.toNat?)⟩,
      epoch_mark := ← epochMarkOf e, winners_mark := ← winnersOf wm,
      offenders_mark := ← hashVecOf o, author_index := ⟨BitVec.ofNat _ (← a.toNat?)⟩,
      vrf_sig := ← bsSigOf (← parseHex v), seal_sig := ← bsSigOf (← parseHex sl) }
  | _ => none

/-- Run one case (its words); `none` if it does not parse, else whether Lean agrees with Rust. -/
def runCase (ws : List String) : Option Bool :=
  match ws with
  | ["encode_fixed", l, x, pre, out] => do
    let pre ← parseHex pre
    let out ← parseHex out
    let r := jam_codec.encode_fixed ⟨BitVec.ofNat _ (← l.toNat?)⟩ ⟨BitVec.ofNat _ (← x.toNat?)⟩
      (← vecOf pre)
    pure (okBytes r == some out)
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
    let h ← headerOf [p, r, x, slot, e, wm, o, a, v, sl]
    pure (okBytes (jam_codec.Header.Insts.Jam_codecEncode.encode h (alloc.vec.Vec.new U8)) ==
      some (← parseHex out))
  | ["decode_header", e, bs, res] => do
    let r := jam_codec.decode_header (← sliceOf (← parseHex bs)) ⟨BitVec.ofNat _ (← e.toNat?)⟩
    match r.match with
    | .ok none => pure (res == "none")
    | .ok (some h) =>
      if res == "none" then pure false else
      pure (okBytes (jam_codec.Header.Insts.Jam_codecEncode.encode h (alloc.vec.Vec.new U8)) ==
        some (← parseHex res))
    | _ => pure false
  | ["decode_extrinsic", c, bs, res] => do
    let r := jam_codec.decode_extrinsic (← sliceOf (← parseHex bs)) ⟨BitVec.ofNat _ (← c.toNat?)⟩
    match r.match with
    | .ok none => pure (res == "none")
    | .ok (some x) =>
      if res == "none" then pure false else
      pure (okBytes (jam_codec.Extrinsic.Insts.Jam_codecEncode.encode x (alloc.vec.Vec.new U8)) ==
        some (← parseHex res))
    | _ => pure false
  | ["decode_block", e, c, bs, res] => do
    let r := jam_codec.decode_block (← sliceOf (← parseHex bs)) ⟨BitVec.ofNat _ (← e.toNat?)⟩
      ⟨BitVec.ofNat _ (← c.toNat?)⟩
    match r.match with
    | .ok none => pure (res == "none")
    | .ok (some b) =>
      if res == "none" then pure false else
      pure (okBytes (jam_codec.Block.Insts.Jam_codecEncode.encode b (alloc.vec.Vec.new U8)) ==
        some (← parseHex res))
    | _ => pure false
  | _ => none

end DiffTest.JamCodec
