import Generated.JamCodec.Funs
import Bridge.Bytes
import JAM.Work
import JAM.Disputes
import JAM.Block
import Spec.Sets
import JAM.Block
import JAM.History
import Bridge.JamCollections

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

/-- A dictionary entry's octets, as an entry of jam-lean's dictionaries of octet sequences. -/
def hashPair (p : jam_codec.HashPair) : List UInt8 × List UInt8 := (hashList p.key, hashList p.value)

/-- A Rust dictionary of hashes (entries in strictly ascending key order) as jam-lean's `OctetDict`. -/
def hashDict (v : alloc.vec.Vec jam_codec.HashPair) : JAM.OctetDict :=
  Std.ExtTreeMap.ofList (v.val.map hashPair)

/-- A Rust `AvailabilitySpec` as jam-lean's $\mathbb{Y}$. -/
def availabilitySpec (x : jam_codec.AvailabilitySpec) : JAM.AvailabilitySpec where
  packageHash := ablob x.package_hash
  bundleLength := x.bundle_length.val
  erasureRoot := ablob x.erasure_root
  erasureShards := x.erasure_shards.val
  segmentRoot := ablob x.segment_root
  segmentCount := x.segment_count.val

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

/-- A Rust `WorkReport` as jam-lean's $\mathbb{R}$. -/
def workReport (r : jam_codec.WorkReport) : JAM.WorkReport where
  spec := availabilitySpec r.spec
  context := refineContext r.context
  core := r.core.val
  authorizerHash := ablob r.authorizer_hash
  authGasUsed := r.auth_gas_used.val
  authTrace := vblob r.auth_trace
  segmentRootLookup := hashDict r.segment_root_lookup
  digests := r.digests.val.map workDigest

/-- A Rust credential entry $(v, s)$ as jam-lean's `(Nat × Blob)`. -/
def credential (c : jam_codec.Credential) : Nat × JAM.Blob := (c.validator.val, ablob c.signature)

/-- A Rust `Guarantee` as jam-lean's $\mathbb{G}$. -/
def guarantee (g : jam_codec.Guarantee) : JAM.Guarantee where
  report := workReport g.report
  slot := g.slot.val
  credential := g.credential.val.map credential

/-- A Rust `Assurance` as jam-lean's. -/
def assurance (a : jam_codec.Assurance) : JAM.Assurance where
  bitfield := a.bitfield.val
  assurer := a.assurer.val
  signature := ablob a.signature

/-- A Rust `AvailAssignment` as jam-lean's. -/
def availAssignment (a : jam_codec.AvailAssignment) : JAM.AvailAssignment where
  guarantee := guarantee a.guarantee
  time := a.time.val

/-- A tickets-extrinsic entry: the entry index and the ring proof's octets. -/
def ticketProof (p : jam_codec.TicketProof) : JAM.TicketProof where
  attempt := p.attempt.val
  proof := ablob p.proof

/-- A Rust `Judgment` as jam-lean's. -/
def judgment (j : jam_codec.Judgment) : JAM.Judgment where
  valid := j.valid
  index := j.index.val
  signature := ablob j.signature

/-- A Rust `Verdict` as jam-lean's. -/
def verdict (v : jam_codec.Verdict) : JAM.Verdict where
  target := ablob v.target
  age := v.age.val
  votes := v.votes.val.map judgment

/-- A Rust `Culprit` as jam-lean's. -/
def culprit (c : jam_codec.Culprit) : JAM.Culprit where
  target := ablob c.target
  key := ablob c.key
  signature := ablob c.signature

/-- A Rust `Fault` as jam-lean's. -/
def fault (f : jam_codec.Fault) : JAM.Fault where
  target := ablob f.target
  valid := f.valid
  key := ablob f.key
  signature := ablob f.signature

/-- A Rust `Disputes` extrinsic as jam-lean's $\mathbf{E}_D$. -/
def disputes (x : jam_codec.Disputes) : JAM.Disputes where
  verdicts := x.verdicts.val.map verdict
  culprits := x.culprits.val.map culprit
  faults := x.faults.val.map fault

/-! ## The bridges lose nothing

Each bridge is injective, so a theorem about the bridged value is a theorem about the Rust value.
`hashSet` and `hashDict` (and the records holding them) read a `Vec` as an extensional set or
dictionary, which forgets order and duplicates; they are injective on strictly ascending values,
which are exactly those the Rust API builds (`Refines.JamCodec.hashSet_from_sorted_spec`,
`hashDict_from_sorted_spec`). -/

theorem scalar_val_injective {ty : UScalarTy} {x y : UScalar ty} (h : x.val = y.val) : x = y :=
  UScalar.eq_of_val_eq h

/-- `ablob` is injective. -/
theorem ablob_injective {n : Usize} : Function.Injective (ablob (n := n)) := by
  intro a b h
  apply Std.Array.ext
  apply (map_ofNat_inj _ _).mp
  have := congrArg ByteArray.toList h
  simpa using this

/-- `vblob` is injective. -/
theorem vblob_injective : Function.Injective vblob := by
  intro a b h
  apply bytes_injective
  have := congrArg ByteArray.toList h
  simpa using this

/-- `hashList` is injective. -/
theorem hashList_injective : Function.Injective hashList := by
  intro a b h
  apply ablob_injective
  have := congrArg (fun l : List UInt8 => (⟨l.toArray⟩ : ByteArray)) h
  simpa [hashList, ablob] using this

/-- `hashPair` is injective. -/
theorem hashPair_injective : Function.Injective hashPair := by
  rintro ⟨k, v⟩ ⟨k', v'⟩ h
  simp only [hashPair, Prod.mk.injEq] at h
  rw [hashList_injective h.1, hashList_injective h.2]

/-- `hashSet` is injective on strictly ascending values. -/
theorem hashSet_injective_of_sorted {v w : alloc.vec.Vec (Std.Array Std.U8 32#usize)}
    (hv : (v.val.map hashList).Pairwise (fun a b => compare a b = .lt))
    (hw : (w.val.map hashList).Pairwise (fun a b => compare a b = .lt))
    (h : hashSet v = hashSet w) : v = w := by
  have := congrArg Std.ExtTreeSet.toList h
  simp only [hashSet, Spec.toList_ofList_of_sorted _ hv, Spec.toList_ofList_of_sorted _ hw] at this
  exact alloc.vec.Vec.ext _ _ (List.map_injective_iff.mpr hashList_injective this)

/-- `hashDict` is injective on values with strictly ascending keys. -/
theorem hashDict_injective_of_sorted {v w : alloc.vec.Vec jam_codec.HashPair}
    (hv : (v.val.map hashPair).Pairwise (fun a b => compare a.1 b.1 = .lt))
    (hw : (w.val.map hashPair).Pairwise (fun a b => compare a.1 b.1 = .lt))
    (h : hashDict v = hashDict w) : v = w := by
  have := congrArg Std.ExtTreeMap.toList h
  simp only [hashDict, Spec.toList_ofList_of_sorted_keys _ hv,
    Spec.toList_ofList_of_sorted_keys _ hw] at this
  exact alloc.vec.Vec.ext _ _ (List.map_injective_iff.mpr hashPair_injective this)

/-- `workError` is injective. -/
theorem workError_injective : Function.Injective workError := by
  intro a b h; cases a <;> cases b <;> simp_all [workError]

/-- `workResult` is injective. -/
theorem workResult_injective : Function.Injective workResult := by
  intro a b h
  cases a <;> cases b <;> simp only [workResult, JAM.WorkResult.ok.injEq, JAM.WorkResult.err.injEq,
    reduceCtorEq] at h
  · rw [vblob_injective h]
  · rw [workError_injective h]

/-- `workDigest` is injective. -/
theorem workDigest_injective : Function.Injective workDigest := by
  rintro ⟨_, _, _, _, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _, _, _, _⟩ h
  simp only [workDigest, JAM.WorkDigest.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  rw [scalar_val_injective h1, ablob_injective h2, ablob_injective h3, scalar_val_injective h4,
    workResult_injective h5, scalar_val_injective h6, scalar_val_injective h7,
    scalar_val_injective h8, scalar_val_injective h9, scalar_val_injective h10]

/-- `importSpec` is injective. -/
theorem importSpec_injective : Function.Injective importSpec := by
  rintro ⟨r, i⟩ ⟨r', i'⟩ h
  cases r <;> cases r' <;> simp only [importSpec, Prod.mk.injEq, JAM.SegmentRoot.root.injEq,
    JAM.SegmentRoot.package.injEq, reduceCtorEq, false_and] at h
  · rw [ablob_injective h.1, scalar_val_injective h.2]
  · rw [ablob_injective h.1, scalar_val_injective h.2]

/-- `extrinsicSpec` is injective. -/
theorem extrinsicSpec_injective : Function.Injective extrinsicSpec := by
  rintro ⟨h, l⟩ ⟨h', l'⟩ e
  simp only [extrinsicSpec, Prod.mk.injEq] at e
  rw [ablob_injective e.1, scalar_val_injective e.2]

/-- `workItem` is injective. -/
theorem workItem_injective : Function.Injective workItem := by
  rintro ⟨_, _, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _, _⟩ h
  simp only [workItem, JAM.WorkItem.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  rw [scalar_val_injective h1, ablob_injective h2, vblob_injective h3, scalar_val_injective h4,
    scalar_val_injective h5, scalar_val_injective h6,
    alloc.vec.Vec.ext _ _ (List.map_injective_iff.mpr importSpec_injective h7),
    alloc.vec.Vec.ext _ _ (List.map_injective_iff.mpr extrinsicSpec_injective h8)]

/-- `availabilitySpec` is injective. -/
theorem availabilitySpec_injective : Function.Injective availabilitySpec := by
  rintro ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, _⟩ h
  simp only [availabilitySpec, JAM.AvailabilitySpec.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  rw [ablob_injective h1, scalar_val_injective h2, ablob_injective h3, scalar_val_injective h4,
    ablob_injective h5, scalar_val_injective h6]

/-- `refineContext` is injective on contexts whose prerequisite set is strictly ascending. -/
theorem refineContext_injective_of_sorted {x y : jam_codec.RefineContext}
    (hx : (x.prerequisites.val.map hashList).Pairwise (fun a b => compare a b = .lt))
    (hy : (y.prerequisites.val.map hashList).Pairwise (fun a b => compare a b = .lt))
    (h : refineContext x = refineContext y) : x = y := by
  have hp := hashSet_injective_of_sorted hx hy
    (by simpa [refineContext] using congrArg JAM.RefineContext.prerequisites h)
  obtain ⟨_, _, _, _, _, _, _, p⟩ := x
  obtain ⟨_, _, _, _, _, _, _, p'⟩ := y
  simp only [refineContext, JAM.RefineContext.mk.injEq] at h
  simp only at hp
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := h
  rw [ablob_injective h1, scalar_val_injective h2, ablob_injective h3, ablob_injective h4,
    ablob_injective h5, scalar_val_injective h6, ablob_injective h7, hp]

/-- `workReport` is injective on reports whose context's prerequisite set and segment-root lookup are
    strictly ascending. -/
theorem workReport_injective_of_sorted {r s : jam_codec.WorkReport}
    (hr : (r.context.prerequisites.val.map hashList).Pairwise (fun a b => compare a b = .lt))
    (hs : (s.context.prerequisites.val.map hashList).Pairwise (fun a b => compare a b = .lt))
    (hr' : (r.segment_root_lookup.val.map hashPair).Pairwise (fun a b => compare a.1 b.1 = .lt))
    (hs' : (s.segment_root_lookup.val.map hashPair).Pairwise (fun a b => compare a.1 b.1 = .lt))
    (h : workReport r = workReport s) : r = s := by
  have hc := refineContext_injective_of_sorted hr hs
    (by simpa [workReport] using congrArg JAM.WorkReport.context h)
  have hd := hashDict_injective_of_sorted hr' hs'
    (by simpa [workReport] using congrArg JAM.WorkReport.segmentRootLookup h)
  obtain ⟨_, _, _, _, _, _, _, _⟩ := r
  obtain ⟨_, _, _, _, _, _, _, _⟩ := s
  simp only [workReport, JAM.WorkReport.mk.injEq] at h
  simp only at hc hd
  obtain ⟨h1, -, h3, h4, h5, h6, -, h8⟩ := h
  rw [availabilitySpec_injective h1, hc, scalar_val_injective h3, ablob_injective h4,
    scalar_val_injective h5, vblob_injective h6, hd,
    alloc.vec.Vec.ext _ _ (List.map_injective_iff.mpr workDigest_injective h8)]

/-- `credential` is injective. -/
theorem credential_injective : Function.Injective credential := by
  rintro ⟨_, _⟩ ⟨_, _⟩ h
  simp only [credential, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  rw [scalar_val_injective h1, ablob_injective h2]

/-- `assurance` is injective. -/
theorem assurance_injective : Function.Injective assurance := by
  rintro ⟨_, _, _⟩ ⟨_, _, _⟩ h
  simp only [assurance, JAM.Assurance.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  rw [alloc.vec.Vec.ext _ _ h1, scalar_val_injective h2, ablob_injective h3]

/-- `judgment` is injective. -/
theorem judgment_injective : Function.Injective judgment := by
  rintro ⟨_, _, _⟩ ⟨_, _, _⟩ h
  simp only [judgment, JAM.Judgment.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  rw [h1, scalar_val_injective h2, ablob_injective h3]

/-- `verdict` is injective. -/
theorem verdict_injective : Function.Injective verdict := by
  rintro ⟨_, _, _⟩ ⟨_, _, _⟩ h
  simp only [verdict, JAM.Verdict.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  rw [ablob_injective h1, scalar_val_injective h2,
    alloc.vec.Vec.ext _ _ (List.map_injective_iff.mpr judgment_injective h3)]

/-- `culprit` is injective. -/
theorem culprit_injective : Function.Injective culprit := by
  rintro ⟨_, _, _⟩ ⟨_, _, _⟩ h
  simp only [culprit, JAM.Culprit.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  rw [ablob_injective h1, ablob_injective h2, ablob_injective h3]

/-- `fault` is injective. -/
theorem fault_injective : Function.Injective fault := by
  rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h
  simp only [fault, JAM.Fault.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [ablob_injective h1, h2, ablob_injective h3, ablob_injective h4]

/-- `disputes` is injective. -/
theorem disputes_injective : Function.Injective disputes := by
  rintro ⟨_, _, _⟩ ⟨_, _, _⟩ h
  simp only [disputes, JAM.Disputes.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  rw [alloc.vec.Vec.ext _ _ (List.map_injective_iff.mpr verdict_injective h1),
    alloc.vec.Vec.ext _ _ (List.map_injective_iff.mpr culprit_injective h2),
    alloc.vec.Vec.ext _ _ (List.map_injective_iff.mpr fault_injective h3)]

/-- The order invariants of a work report that its bridge needs to be injective (and its encoder
    needs): prerequisites and segment-root-lookup keys strictly ascending. -/
def ReportSorted (r : jam_codec.WorkReport) : Prop :=
  (r.context.prerequisites.val.map hashList).Pairwise (fun a b => compare a b = .lt) ∧
  (r.segment_root_lookup.val.map hashPair).Pairwise (fun a b => compare a.1 b.1 = .lt)

/-- `guarantee` is injective on guarantees whose reports carry the order invariants. -/
theorem guarantee_injective_of_sorted {g h : jam_codec.Guarantee}
    (hg : ReportSorted g.report) (hh : ReportSorted h.report) (e : guarantee g = guarantee h) :
    g = h := by
  obtain ⟨_, _, _⟩ := g
  obtain ⟨_, _, _⟩ := h
  simp only [guarantee, JAM.Guarantee.mk.injEq] at e
  simp only at hg hh
  obtain ⟨h1, h2, h3⟩ := e
  rw [workReport_injective_of_sorted hg.1 hh.1 hg.2 hh.2 h1, scalar_val_injective h2,
    alloc.vec.Vec.ext _ _ (List.map_injective_iff.mpr credential_injective h3)]

/-- `availAssignment` is injective on assignments whose reports carry the order invariants. -/
theorem availAssignment_injective_of_sorted {a b : jam_codec.AvailAssignment}
    (ha : ReportSorted a.guarantee.report) (hb : ReportSorted b.guarantee.report)
    (e : availAssignment a = availAssignment b) : a = b := by
  obtain ⟨_, _⟩ := a
  obtain ⟨_, _⟩ := b
  simp only [availAssignment, JAM.AvailAssignment.mk.injEq] at e
  simp only at ha hb
  obtain ⟨h1, h2⟩ := e
  rw [guarantee_injective_of_sorted ha hb h1, scalar_val_injective h2]
/-- A Rust `ValidatorKeys` as jam-lean's (Bandersnatch, Ed25519) key pair. -/
def validatorKeys (k : jam_codec.ValidatorKeys) : JAM.Hash × JAM.Hash :=
  (ablob k.bandersnatch, ablob k.ed25519)

/-- A Rust `EpochMark` as jam-lean's $\mathbf{H}_E$. -/
def epochMark (m : jam_codec.EpochMark) : JAM.EpochMark where
  entropy := ablob m.entropy
  ticketsEntropy := ablob m.tickets_entropy
  validators := m.validators.val.map validatorKeys

/-- A Rust `Ticket` as jam-lean's $\mathbb{T}$. -/
def ticket (t : jam_codec.Ticket) : JAM.Ticket where
  id := ablob t.id
  attempt := t.attempt.val

/-- A Rust `Header` as jam-lean's $\mathbf{H}$. -/
def header (h : jam_codec.Header) : JAM.Header where
  parent := ablob h.parent
  priorStateRoot := ablob h.prior_state_root
  extrinsicHash := ablob h.extrinsic_hash
  slot := h.slot.val
  epochMark := h.epoch_mark.map epochMark
  winnersMark := h.winners_mark.map (fun ts => ts.val.map ticket)
  offendersMark := h.offenders_mark.val.map ablob
  authorIndex := h.author_index.val
  vrfSig := ablob h.vrf_sig
  sealSig := ablob h.seal_sig

theorem validatorKeys_injective : Function.Injective validatorKeys := by
  rintro ⟨_, _⟩ ⟨_, _⟩ h
  simp only [validatorKeys, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  rw [ablob_injective h1, ablob_injective h2]

theorem epochMark_injective : Function.Injective epochMark := by
  rintro ⟨_, _, v⟩ ⟨_, _, w⟩ h
  simp only [epochMark, JAM.EpochMark.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  rw [ablob_injective h1, ablob_injective h2,
    alloc.vec.Vec.ext _ _ (List.map_injective_iff.mpr validatorKeys_injective h3)]

theorem ticket_injective : Function.Injective ticket := by
  rintro ⟨_, _⟩ ⟨_, _⟩ h
  simp only [ticket, JAM.Ticket.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  rw [ablob_injective h1, scalar_val_injective h2]

theorem header_injective : Function.Injective header := by
  rintro ⟨_, _, _, _, e, w, o, _, _, _⟩ ⟨_, _, _, _, e', w', o', _, _, _⟩ h
  simp only [header, JAM.Header.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  have he : e = e' := Option.map_injective epochMark_injective h5
  have hw : w = w' := by
    refine Option.map_injective ?_ h6
    intro a b hab
    exact alloc.vec.Vec.ext _ _ (List.map_injective_iff.mpr ticket_injective hab)
  have ho : o = o' := alloc.vec.Vec.ext _ _ (List.map_injective_iff.mpr ablob_injective h7)
  rw [ablob_injective h1, ablob_injective h2, ablob_injective h3, scalar_val_injective h4, he, hw, ho,
    scalar_val_injective h8, ablob_injective h9, ablob_injective h10]

/-- `ticketProof` is injective. -/
theorem ticketProof_injective : Function.Injective ticketProof := by
  rintro ⟨_, _⟩ ⟨_, _⟩ h
  simp only [ticketProof, JAM.TicketProof.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  rw [scalar_val_injective h1, ablob_injective h2]

/-! ## Recent blocks -/

section RecentBlock

open Bridge.JamCollections

/-- `hashList` is jam-collections' `octets32` (the key bridge of a map of hashes). -/
theorem hashList_eq_octets32 : hashList = octets32 := by
  funext h; simp [hashList, octets32]

/-- A recent-block entry $\beta_H[i]$ as jam-lean's `RecentBlock`, field by field; the reported
    packages through jam-collections' map bridge (jam-lean's `ofList` of the entries). -/
def recentBlock (b : jam_codec.RecentBlock) : JAM.RecentBlock where
  headerHash := hashList b.header_hash
  stateRoot := hashList b.state_root
  accRoot := hashList b.acc_root
  slot := b.slot.val
  reported := sortedMap octets32 octets32 b.reported

/-- `recentBlock` is injective on entries whose reported map carries the map invariant (strictly
    ascending keys), which every map built through jam-collections' API does. -/
theorem recentBlock_injective_of_inv {a b : jam_codec.RecentBlock}
    (ha : MapInv octets32 a.reported) (hb : MapInv octets32 b.reported)
    (h : recentBlock a = recentBlock b) : a = b := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := a
  obtain ⟨b1, b2, b3, b4, b5⟩ := b
  simp only [recentBlock, JAM.RecentBlock.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  rw [hashList_injective h1, hashList_injective h2, hashList_injective h3, scalar_val_injective h4,
    sortedMap_injective octets32 octets32 octets32_injective octets32_injective a5 b5 ha hb h5]

end RecentBlock

/-- A pair $(s, \mathbf{d})$ of the preimages extrinsic $\mathbf{E}_P$: the service index and the
    data's octets (the pair jam-lean's statistics and preimage transitions read). -/
def preimage (p : jam_codec.Preimage) : Nat × List UInt8 := (p.requester.val, bytes p.blob)

/-- `preimage` is injective. -/
theorem preimage_injective : Function.Injective preimage := by
  rintro ⟨_, _⟩ ⟨_, _⟩ h
  simp only [preimage, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have : (bytes _ = bytes _) := h2
  rw [scalar_val_injective h1, bytes_injective this]

/-! ## The extrinsic and the block -/

/-- A preimages-extrinsic item as jam-lean's `Preimage` (the requesting service, the data), field by
    field. -/
def preimageItem (p : jam_codec.Preimage) : JAM.Preimage where
  requester := p.requester.val
  blob := vblob p.blob

/-- `preimageItem` is injective. -/
theorem preimageItem_injective : Function.Injective preimageItem := by
  rintro ⟨_, _⟩ ⟨_, _⟩ h
  simp only [preimageItem, JAM.Preimage.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  rw [scalar_val_injective h1, vblob_injective h2]

/-- A Rust `Extrinsic` as jam-lean's $\mathbf{E}$, field by field. -/
def extrinsic (x : jam_codec.Extrinsic) : JAM.Extrinsic where
  tickets := x.tickets.val.map ticketProof
  disputes := disputes x.disputes
  preimages := x.preimages.val.map preimageItem
  assurances := x.assurances.val.map assurance
  guarantees := x.guarantees.val.map guarantee

/-- The order invariants an extrinsic's bridge (and its encoder) needs: every guaranteed report
    carries `ReportSorted` (established by the `HashSet`/`HashDict` constructors). -/
def ExtrinsicSorted (x : jam_codec.Extrinsic) : Prop := ∀ g ∈ x.guarantees.val, ReportSorted g.report

/-- `List.map` of a function injective on the elements satisfying `P` is injective on lists of such
    elements. -/
theorem map_injective_on {α β : Type} {P : α → Prop} {f : α → β}
    (hf : ∀ a b, P a → P b → f a = f b → a = b) :
    ∀ (l m : List α), (∀ a ∈ l, P a) → (∀ b ∈ m, P b) → l.map f = m.map f → l = m
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | a :: l, b :: m, hl, hm, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [hf a b (hl a (by simp)) (hm b (by simp)) h.1,
      map_injective_on hf l m (fun x hx => hl x (by simp [hx])) (fun x hx => hm x (by simp [hx])) h.2]

/-- `extrinsic` is injective on extrinsics with the order invariants. -/
theorem extrinsic_injective_of_sorted {x y : jam_codec.Extrinsic}
    (hx : ExtrinsicSorted x) (hy : ExtrinsicSorted y) (e : extrinsic x = extrinsic y) : x = y := by
  obtain ⟨_, _, _, _, _⟩ := x
  obtain ⟨_, _, _, _, _⟩ := y
  simp only [extrinsic, JAM.Extrinsic.mk.injEq] at e
  simp only [ExtrinsicSorted] at hx hy
  obtain ⟨h1, h2, h3, h4, h5⟩ := e
  rw [alloc.vec.Vec.ext _ _ (List.map_injective_iff.mpr ticketProof_injective h1), disputes_injective h2,
    alloc.vec.Vec.ext _ _ (List.map_injective_iff.mpr preimageItem_injective h3),
    alloc.vec.Vec.ext _ _ (List.map_injective_iff.mpr assurance_injective h4),
    alloc.vec.Vec.ext _ _ (map_injective_on (fun a b ha hb => guarantee_injective_of_sorted ha hb) _ _ hx hy h5)]

/-- A Rust `Block` as jam-lean's $\mathbf{B}$, field by field. -/
def block (b : jam_codec.Block) : JAM.Block where
  header := header b.header
  extrinsic := extrinsic b.extrinsic

/-- `block` is injective on blocks whose extrinsic has the order invariants. -/
theorem block_injective_of_sorted {a b : jam_codec.Block}
    (ha : ExtrinsicSorted a.extrinsic) (hb : ExtrinsicSorted b.extrinsic) (e : block a = block b) :
    a = b := by
  obtain ⟨_, _⟩ := a
  obtain ⟨_, _⟩ := b
  simp only [block, JAM.Block.mk.injEq] at e
  simp only at ha hb
  rw [header_injective e.1, extrinsic_injective_of_sorted ha hb e.2]

end Bridge
