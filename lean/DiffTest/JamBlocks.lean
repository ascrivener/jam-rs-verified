import DiffTest.Common
import DiffTest.JamCodec

/-! Differential cases for jam-codec's block and state entries (written by
`crates/jam-difftest/src/blocks.rs`), and the text forms of reports, guarantees and ρ that the
assurances and reports cases share. -/

open Aeneas Aeneas.Std

namespace DiffTest.JamBlocks

open DiffTest DiffTest.JamCodec

/-- The case tags this module checks. -/
def tags : List String := ["encode_bits", "credential", "assurance", "guarantee", "avail_assignment"]

/-- Lower-case hex of octets; `-` for none (as the Rust `hex`). -/
def hexOf (bs : List Nat) : String :=
  if bs.isEmpty then "-" else
  let d (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)
  String.ofList (bs.flatMap fun b => [d (b / 16), d (b % 16)])

/-- Bits from a string of `0`/`1` (`-` if empty). -/
def bitsOf (s : String) : Option (List Bool) :=
  if s == "-" then some [] else s.toList.mapM fun c =>
    if c == '0' then some false else if c == '1' then some true else none

def sliceBool (bs : List Bool) : Option (Slice Bool) :=
  if h : bs.length ≤ Usize.max then some (Slice.from bs h) else none

def vecBool (bs : List Bool) : Option (alloc.vec.Vec Bool) :=
  if h : bs.length ≤ Usize.max then some (alloc.vec.Vec.from bs h) else none

/-- An Aeneas `u8` array of length 64 (a signature). -/
def sigOf (bs : List Nat) : Option (Std.Array U8 64#usize) :=
  let l := bs.map (fun b => (⟨BitVec.ofNat 8 b⟩ : U8))
  if h : l.length = (64#usize).val then some (.from l h) else none

def u16Of (s : String) : Option U16 := do pure ⟨BitVec.ofNat _ (← s.toNat?)⟩
def u32Of (s : String) : Option U32 := do pure ⟨BitVec.ofNat _ (← s.toNat?)⟩

/-- A report from its one-token form (`blocks::report_text`). -/
def reportOf (s : String) : Option jam_codec.WorkReport :=
  match s.splitOn "|" with
  | [sp, cx, core, a, g, t, l, ds] => do
    let pairOf (e : String) : Option jam_codec.HashPair := match e.splitOn ":" with
      | [k, v] => do pure { key := ← hashOf (← parseHex k), value := ← hashOf (← parseHex v) }
      | _ => none
    let r : jam_codec.WorkReport := {
      spec := ← availabilitySpecOf (sp.splitOn "/"), context := ← refineContextOf (cx.splitOn "/"),
      core := ← u16Of core, authorizer_hash := ← hashOf (← parseHex a),
      auth_gas_used := ⟨BitVec.ofNat _ (← g.toNat?)⟩, auth_trace := ← vecOf (← parseHex t),
      segment_root_lookup := ← vecOfList l pairOf,
      digests := ← vecOfList ds (fun d => workDigestOf (d.splitOn "/")) }
    pure r
  | _ => none

def credentialOf (s : String) : Option jam_codec.Credential :=
  match s.splitOn ":" with
  | [v, sg] => do pure { validator := ← u16Of v, signature := ← sigOf (← parseHex sg) }
  | _ => none

/-- A guarantee from `report#slot#credentials`. -/
def guaranteeOf (s : String) : Option jam_codec.Guarantee :=
  match s.splitOn "#" with
  | [r, t, cs] => do
    pure { report := ← reportOf r, slot := ← u32Of t, credential := ← vecOfList cs credentialOf }
  | _ => none

/-- An assignment of ρ: `-` for none, else `guarantee@time`. -/
def assignmentOf (s : String) : Option (Option jam_codec.AvailAssignment) :=
  if s == "-" then some none else
  match s.splitOn "@" with
  | [g, t] => do pure (some { guarantee := ← guaranteeOf g, time := ← u32Of t })
  | _ => none

/-- ρ from `~`-separated assignments (`.` if empty). -/
def rhoOf (s : String) : Option (alloc.vec.Vec (Option jam_codec.AvailAssignment)) := do
  let xs ← if s == "." then some [] else (s.splitOn "~").mapM assignmentOf
  if h : xs.length ≤ Usize.max then some (alloc.vec.Vec.from xs h) else none

/-- The encoding of a value, by its `Encode` instance's `encode`, in hex. -/
def encHex {T : Type} (enc : T → alloc.vec.Vec U8 → Result (alloc.vec.Vec U8)) (x : T) : Option String := do
  pure (hexOf (← okBytes (enc x (alloc.vec.Vec.new U8))))

/-- ρ's encodings as `blocks::rho_encoding` writes them. -/
def rhoEncoding (rho : List (Option jam_codec.AvailAssignment)) : Option String := do
  if rho.isEmpty then pure "." else
  let es ← rho.mapM fun a => match a with
    | none => some "-"
    | some a => encHex jam_codec.AvailAssignment.Insts.Jam_codecEncode.encode a
  pure (",".intercalate es)

/-- Run one case (its words); `none` if it does not parse, else whether Lean agrees with Rust. -/
def runCase (ws : List String) : Option Bool :=
  match ws with
  | ["encode_bits", bs, pre, out] => do
    let r := jam_codec.encode_bits (← sliceBool (← bitsOf bs)) (← vecOf (← parseHex pre))
    pure (okBytes r == some (← parseHex out))
  | ["credential", v, sg, out] => do
    let c ← credentialOf (v ++ ":" ++ sg)
    pure ((← encHex jam_codec.Credential.Insts.Jam_codecEncode.encode c) == out)
  | ["assurance", bs, v, sg, out] => do
    let a : jam_codec.Assurance := {
      bitfield := ← vecBool (← bitsOf bs), assurer := ← u16Of v, signature := ← sigOf (← parseHex sg) }
    pure ((← encHex jam_codec.Assurance.Insts.Jam_codecEncode.encode a) == out)
  | ["guarantee", g, out] => do
    pure ((← encHex jam_codec.Guarantee.Insts.Jam_codecEncode.encode (← guaranteeOf g)) == out)
  | ["avail_assignment", a, out] => do
    let a ← (← assignmentOf a)
    pure ((← encHex jam_codec.AvailAssignment.Insts.Jam_codecEncode.encode a) == out)
  | _ => none

end DiffTest.JamBlocks
