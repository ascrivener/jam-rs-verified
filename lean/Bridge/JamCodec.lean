import Generated.JamCodec.Funs
import Bridge.Bytes
import JAM.Work

/-! # The Rust codec's types read as jam-lean's

Each Rust type of `crates/jam-codec` (as Aeneas translates it) is read as the jam-lean term it
stands for: fixed-width integers as `Nat`, octet arrays and vectors as `ByteArray`, and the enums
and structs field by field. The refinement theorems say that the Rust encoder appends jam-lean's
encoding of this reading. -/

open Aeneas Aeneas.Std

namespace Bridge

/-- The `ByteArray` holding the octets of an Aeneas `u8` array (a Rust `[u8; n]`, e.g. a hash). -/
def ablob {n : Usize} (a : Std.Array Std.U8 n) : ByteArray :=
  ⟨(a.val.map (fun b => UInt8.ofNat b.val)).toArray⟩

/-- The `ByteArray` holding the octets of an Aeneas `u8` vector (a Rust `Vec<u8>`). -/
def vblob (v : alloc.vec.Vec Std.U8) : ByteArray := ⟨(bytes v).toArray⟩

@[simp] theorem ablob_toList {n : Usize} (a : Std.Array Std.U8 n) :
    (ablob a).toList = a.val.map (fun b => UInt8.ofNat b.val) := by simp [ablob]

@[simp] theorem vblob_toList (v : alloc.vec.Vec Std.U8) : (vblob v).toList = bytes v := by
  simp [vblob]

@[simp] theorem vblob_size (v : alloc.vec.Vec Std.U8) : (vblob v).size = v.val.length := by
  simp [vblob, ByteArray.size]

/-- A hash's octets, as an element of jam-lean's sets of octet sequences. -/
def hashList (h : Std.Array Std.U8 32#usize) : List UInt8 := (ablob h).toList

/-- A Rust set of hashes (a strictly ascending `Vec<Hash>`) as jam-lean's `OctetSet`. -/
def hashSet (v : alloc.vec.Vec (Std.Array Std.U8 32#usize)) : JAM.OctetSet :=
  Std.ExtTreeSet.ofList (v.val.map hashList)

/-- A Rust `RefineContext` as jam-lean's $\mathbb{C}$. -/
def refineContext (x : jam_codec.RefineContext) : JAM.RefineContext where
  anchorHash := ablob x.anchor_hash
  anchorSlot := x.anchor_slot.val
  anchorStateRoot := ablob x.anchor_state_root
  anchorAccOutLog := ablob x.anchor_acc_out_log
  lookupAnchorHash := ablob x.lookup_anchor_hash
  lookupAnchorSlot := x.lookup_anchor_slot.val
  lookupAnchorStateRoot := ablob x.lookup_anchor_state_root
  prerequisites := hashSet x.prerequisites

/-- A Rust `ImportSpec` as jam-lean's imported-segment pair. -/
def importSpec (x : jam_codec.ImportSpec) : JAM.SegmentRoot × Nat :=
  (match x.root with
    | .Root h => .root (ablob h)
    | .Package r => .package (ablob r), x.index.val)

/-- A Rust `ExtrinsicSpec` as jam-lean's (hash, length) pair. -/
def extrinsicSpec (x : jam_codec.ExtrinsicSpec) : JAM.Hash × Nat := (ablob x.hash, x.len.val)

/-- A Rust `WorkItem` as jam-lean's $\mathbb{W}$. -/
def workItem (w : jam_codec.WorkItem) : JAM.WorkItem where
  service := w.service.val
  codeHash := ablob w.code_hash
  payload := vblob w.payload
  refineGasLimit := w.refine_gas_limit.val
  accumulateGasLimit := w.accumulate_gas_limit.val
  exportCount := w.export_count.val
  importSegments := w.import_segments.val.map importSpec
  extrinsics := w.extrinsics.val.map extrinsicSpec

/-- A Rust `WorkError` as jam-lean's $\mathbb{E}$. -/
def workError : jam_codec.WorkError → JAM.WorkError
  | .OutOfGas => .outOfGas
  | .Panic => .panic
  | .BadExports => .badExports
  | .Oversize => .oversize
  | .Bad => .bad
  | .Big => .big

/-- A Rust `WorkResult` as jam-lean's work result. -/
def workResult : jam_codec.WorkResult → JAM.WorkResult
  | .Ok o => .ok (vblob o)
  | .Err e => .err (workError e)

/-- A Rust `WorkDigest` as jam-lean's $\mathbb{D}$. -/
def workDigest (d : jam_codec.WorkDigest) : JAM.WorkDigest where
  service := d.service.val
  codeHash := ablob d.code_hash
  payloadHash := ablob d.payload_hash
  gasLimit := d.gas_limit.val
  result := workResult d.result
  gasUsed := d.gas_used.val
  importCount := d.import_count.val
  extrinsicCount := d.extrinsic_count.val
  extrinsicSize := d.extrinsic_size.val
  exportCount := d.export_count.val

end Bridge
