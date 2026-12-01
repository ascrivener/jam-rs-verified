import Refines.JamBlock.Discharge
import Refines.JamAccumulate.InvokeInv
import Refines.JamPvm.Mem
import Refines.JamHistory
import Bridge.Hash
import Bridge.JamSafrole
import Spec.BlockWitness

/-! # A witness for block import: every hypothesis of `import_block_with_spec` at one instance

`import_block_with_spec_witness` applies `Refines.JamBlock.Discharge.import_block_with_spec` to one
concrete chain state `s0` and block `b0` at the tiny parameters, discharging every hypothesis except the
64-bit target `h64`, so the theorem is visibly non-vacuous:

* the parameters `rpTiny`, a Rust `jam_work::Params` whose bridge is jam-lean's `Params.tiny`;
* the state `s0`: ρ, α, φ and χ_A with C entries (empty, Q zero hashes, empty, 0), ω and ξ with E empty
  entries, κ, λ, ι and γ_P six zero keys, η four zero hashes, γ_S E zero keys, everything else empty or 0;
* the block `b0`: an empty extrinsic and a header at slot 1 whose H_R and H_X are the state's root and the
  extrinsic's hash, with no ancestors;
* the crypto `c0 = shapeWitness` (rejecting verifiers, all-zero VRF outputs) with model instances computing
  it, jam-lean's own Blake2b and Keccak, and the PVM interpreter over the page memory for Ψ_M.

Each hypothesis is its own lemma (`witness_hI`, `witness_hs`, `witness_hBA`, …). -/

namespace Refines.JamBlock.Witness

open Aeneas Aeneas.Std Result Bridge Bridge.Block Bridge.JamCollections

/-! ## The Rust values -/

/-- An empty `Vec`. -/
abbrev vnil {α : Type} : alloc.vec.Vec α := alloc.vec.Vec.new α

theorem usize_ge : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac

/-- `n` copies of `x` (`n` below 2^32). -/
def vrep {α : Type} (n : Nat) (x : α) (h : n ≤ 2 ^ 32 - 1 := by decide) : alloc.vec.Vec α :=
  alloc.vec.Vec.from (List.replicate n x) (by simp; exact Nat.le_trans h usize_ge)

@[simp] theorem vrep_val {α : Type} (n : Nat) (x : α) (h : n ≤ 2 ^ 32 - 1) :
    (vrep n x h).val = List.replicate n x := by simp [vrep]

/-- `n` zero octets as an array. -/
def zeros (n : Usize) : Std.Array U8 n := Std.Array.make n (List.replicate n.val 0#u8) (by simp)

@[simp] theorem zeros_val (n : Usize) : (zeros n).val = List.replicate n.val 0#u8 := by
  simp [zeros]

/-- The tiny chain's parameters (jam-lean's `Params.tiny`), field by field. -/
def rpTiny : jam_work.Params where
  item_deposit := 10#u64
  byte_deposit := 1#u64
  base_deposit := 100#u64
  core_count := 2#u32
  expunge_period := 32#u32
  epoch_len := 12#u32
  report_acc_gas := 47000000#u64
  package_auth_gas := 235000000#u64
  package_ref_gas := 1000000000#u64
  block_acc_gas := 20000000#u64
  recent_history_len := 8#u32
  max_package_items := 16#u32
  max_report_deps := 8#u32
  max_block_tickets := 3#u32
  max_lookup_anchor_age := 24#u32
  auth_pool_size := 8#u32
  slot_seconds := 6#u32
  auth_queue_size := 80#u32
  rotation_period := 4#u32
  max_package_xts := 128#u32
  assurance_timeout := 5#u32
  max_auth_code_size := 196608#u32
  max_input_size := 13791360#u32
  max_service_code_size := 4000000#u32
  max_package_imports := 3072#u32
  max_report_var_size := 49152#u32
  memo_size := 128#u32
  max_package_exports := 3072#u32
  epoch_tail_start := 10#u32

theorem paramsOf_rpTiny : Work.paramsOf rpTiny = JAM.Params.tiny := rfl

/-- The witness state (module docstring). -/
def s0 : jam_block.state.State where
  auth_pools := vrep 2 vnil
  auth_queue := vrep 2 (vrep 80 (zeros 32#usize))
  recent_history := vnil
  belt := vnil
  last_acc_out := vnil
  pending := vrep 6 (zeros 336#usize)
  ring_root := vnil
  seal_keys := .Keys (vrep 12 (zeros 32#usize))
  accumulator := vnil
  accounts := vnil
  eta := Std.Array.make 4#usize (List.replicate 4 (zeros 32#usize)) (by simp)
  staging := vrep 6 (zeros 336#usize)
  active := vrep 6 (zeros 336#usize)
  prev := vrep 6 (zeros 336#usize)
  avail := vrep 2 none
  tau := 0#u32
  manager := 0#u32
  assigners := vrep 2 0#u32
  delegator := 0#u32
  registrar := 0#u32
  always_acc := vnil
  disputes := ⟨vnil, vnil, vnil, vnil⟩
  val_stats := vnil
  val_stats_last := vnil
  core_stats := vnil
  service_stats := vnil
  ready := vrep 12 vnil
  accumulated := vrep 12 vnil

/-! ## The state's hypotheses -/

theorem witness_hs : StateInvR s0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [s0, Account.AccountsInv, MapInv, SetInv, Bridge.StateInv, RhoInv, Acc.HashSetSorted,
      Spec.Collections.Asc]

theorem witness_hk : Import.KnownFits s0 := by
  simp [Import.KnownFits, Import.pkList, s0]

theorem witness_hcap : Bridge.StateCap s0.disputes := by
  have := usize_ge
  simp only [Bridge.StateCap, s0]
  simp; omega

/-! ## The block -/

/-- A 32-octet list as an array (zeros on any other length). -/
def arr32 (l : List UInt8) : Std.Array U8 32#usize :=
  if h : (u8l l).length = (32#usize).val then Std.Array.make 32#usize (u8l l) h else zeros 32#usize

theorem hashList_arr32 (l : List UInt8) (hl : l.length = 32) : hashList (arr32 l) = l := by
  have h : (u8l l).length = (32#usize).val := by simp [u8l, hl]
  simp only [arr32, h, _root_.dite_true, hashList, ablob_toList, Std.Array.make, Std.Array.from_val]
  exact map_ofNat_u8l l

/-- The empty extrinsic. -/
def x0 : jam_codec.Extrinsic := ⟨vnil, vnil, vnil, vnil, ⟨vnil, vnil, vnil⟩⟩

/-- $\mathbf{H}_R$: σ's state root, as an array. -/
def root0 : Std.Array U8 32#usize := arr32 (stateOf s0).root

/-- $\mathbf{H}_X$: the empty extrinsic's hash, as an array. -/
def xh0 : Std.Array U8 32#usize := arr32 (extrinsicOf x0).hash

/-- The header: slot 1, H_R and H_X correct, no markers, author 0, zero signatures. -/
def h0 : jam_codec.Header where
  parent := zeros 32#usize
  prior_state_root := root0
  extrinsic_hash := xh0
  slot := 1#u32
  epoch_mark := none
  winners_mark := none
  offenders_mark := vnil
  author_index := 0#u16
  vrf_sig := zeros 96#usize
  seal_sig := zeros 96#usize

/-- The witness block. -/
def b0 : jam_codec.Block := ⟨h0, x0⟩

/-- The witness chain: no retained headers. -/
def chain0 : JAM.Chain := ⟨[]⟩

/-- No retained headers, as a slice. -/
def anc0 : Slice jam_codec.Header := Slice.new jam_codec.Header

theorem witness_hanc : chain0.ancestors = anc0.val.map header := rfl

theorem witness_hroot : hashList root0 = (stateOf s0).root :=
  hashList_arr32 _ (Spec.BlockWitness.root_length _)

theorem witness_hxh : hashList xh0 = (blockOf b0).extrinsic.hash :=
  hashList_arr32 _ (Spec.BlockWitness.extrinsic_hash_length _)

theorem witness_hsort : BlockSorted b0 := by simp [BlockSorted, b0, x0]

theorem witness_hall : ∀ g ∈ b0.extrinsic.guarantees.val, Refines.JamReports.GuaranteeOk g := by
  simp [b0, x0]

theorem ablob_length {n : Usize} (a : Std.Array U8 n) : (JAM.Codec.blob (ablob a)).length = n.val := by
  simp [JAM.Codec.blob]

theorem header_h0_encodeUnsigned_length : (header h0).encodeUnsigned.length = 201 := by
  simp only [header, h0, JAM.Header.encodeUnsigned, JAM.encodeEpochMark, List.length_append, ablob_length,
    Option.map_none]
  have h1 : (JAM.Codec.fixed 4 1).length = 4 := by decide
  have h2 : (JAM.Codec.nat 0).length = 1 := by decide
  have h3 : (JAM.Codec.opt (JAM.Codec.seq JAM.Ticket.encode) none).length = 1 := by decide
  have h4 : (JAM.Codec.fixed 2 0).length = 2 := by decide
  have h5 : (JAM.Codec.varSeq JAM.Codec.blob []).length = 1 := by decide
  simp [h1, h2, h3, h4, h5]

theorem witness_hfit : ∀ g ∈ anc0.val ++ [b0.header], (header g).encode.length ≤ Usize.max := by
  have := usize_ge
  intro g hg
  simp only [anc0, Slice.new_val, List.nil_append, List.mem_singleton] at hg
  subst hg
  simp only [b0, JAM.Header.encode, List.length_append, header_h0_encodeUnsigned_length]
  simp [header, h0, JAM.Codec.blob]
  omega

theorem witness_hu : (header b0.header).encodeUnsigned.length + 300 ≤ Usize.max := by
  have := usize_ge
  simp only [b0, header_h0_encodeUnsigned_length]
  omega

theorem extrinsic_x0_encode_length : (extrinsicOf x0).encode.length = 7 := by
  simp only [extrinsicOf, x0, JAM.Extrinsic.encode, List.length_append]
  have h1 : (JAM.encodeTickets []).length = 1 := by decide
  have h2 : (JAM.encodePreimages []).length = 1 := by decide
  have h3 : (JAM.encodeGuarantees []).length = 1 := by decide
  have h4 : (JAM.encodeAssurances []).length = 1 := by decide
  have h5 : (disputes { verdicts := vnil, culprits := vnil, faults := vnil }).encode.length = 3 := by
    simp [disputes]; decide
  simp [h1, h2, h3, h4, h5]

theorem witness_hxfit : (blockOf b0).extrinsic.encode.length ≤ Usize.max := by
  have := usize_ge
  simp only [blockOf, b0, extrinsic_x0_encode_length]
  omega

/-! ## The crypto and Ψ_M instances -/

/-- The crypto parameter: `shapeWitness` (rejecting verifiers, all-zero VRF outputs). -/
abbrev c0 : JAM.Crypto := shapeWitness

/-- A model `EdVerify` instance computing a crypto parameter's own Ed25519 verifier. -/
def modelEd (c : JAM.Crypto) : jam_ed25519.EdVerify Unit where
  ed_verify k m s := ok (c.edVerify (sbytes k) (sbytes m) (sbytes s))

theorem modelEd_refines (c : JAM.Crypto) : EdVerifyRefines (modelEd c).ed_verify c :=
  fun _ _ _ _ => by simp [modelEd, WP.spec_ok]

/-- jam-lean's Blake2b as a `Blake2b256` and as a shuffle `Hasher`. -/
def blakeInst : jam_hash.Blake2b256 Unit := ⟨model⟩
def hasherInst : jam_shuffle.Hasher Unit := ⟨model⟩

/-! ## An accumulation with nothing to do meets `BlockAccOK`'s and `AcctCap`'s conditions -/

section
open Spec.Acc Spec.BlockWitness Refines.JamBlock.Discharge

theorem allJ_nil (P : JAM.Params) (entropy : List UInt8) (slot fuel : Nat) (g : Int) (e : JAM.PartialState) :
    AllJ P entropy slot (fuel + 1) g [] [] e ∅ := by
  unfold AllJ
  rw [roundSplit_nil]
  exact Or.inl rfl

variable (P : JAM.Params) (A : JAM.AccState) (slot : Nat)

/-- **No reports, an empty ready queue and no free services: `BlockAccOK`'s four conditions**, given that
    the accumulation gas $g$ is below $2^{32}$ and there are no accounts. -/
theorem blockAcc_empty (hr : ∀ q ∈ A.ready, q = []) (ha : A.pstate.alwaysAcc = ∅)
    (hd : A.pstate.accounts = ∅) (hg : (accPrep P A slot []).2.1 < 2 ^ 32) :
    Refines.JamAccumulate.Stf.AccGasBound P A slot [] ∧ BlockRoom P A slot [] ∧
    AllJ P A.entropy slot (accPrep P A slot []).2.2 (accPrep P A slot []).2.1 [] (accPrep P A slot []).1
      A.pstate A.pstate.alwaysAcc ∧
    ∀ res, JAM.accumulate P A slot [] = .ok res →
      ∀ k a, res.state.pstate.accounts.get? k = some a → a.preimages.size + 256 ≤ Usize.max := by
  obtain ⟨n, hn⟩ := accPrep_rounds P A slot []
  have h1 := accPrep_empty P A slot hr
  refine ⟨hg, ?_, ?_, ?_⟩
  · unfold BlockRoom
    rcases hp : accPrep P A slot [] with ⟨r, g, m⟩
    rw [hp] at h1 hn
    dsimp only at h1 hn ⊢
    subst h1 hn
    rw [ha]
    exact seqRoom_nil P A.entropy slot n g A.pstate
  · rw [hn, h1, ha]
    exact allJ_nil P A.entropy slot n _ A.pstate
  · intro res hres k a hk
    rw [accumulate_empty_accounts P A slot hr ha hres, hd] at hk
    simp at hk

/-- **No reports, an empty ready queue and no free services: `AcctCap`'s condition** when the starting
    accounts meet `FootprintInv`. -/
theorem acctCap_empty (hr : ∀ q ∈ A.ready, q = []) (ha : A.pstate.alwaysAcc = ∅)
    (hf : FootprintInv A.pstate.accounts) :
    AllRounds P A.entropy slot (fun e => FootprintInv e.accounts) (accPrep P A slot []).2.2
      (accPrep P A slot []).2.1 [] (accPrep P A slot []).1 A.pstate A.pstate.alwaysAcc := by
  obtain ⟨n, hn⟩ := accPrep_rounds P A slot []
  rw [hn, accPrep_empty P A slot hr, ha]
  exact allRounds_nil P A.entropy slot _ n _ A.pstate hf

end

/-! ## `BlockAccOK`, `AcctCap` and `hκ` at the witness -/

section
open Spec.BlockImport Spec.StateInv Refines.JamBlock.Discharge

theorem s0_ready : ∀ q ∈ (stateOf s0).ready, q = [] := by
  intro q hq; simp [stateOf, s0] at hq; exact hq

theorem s0_alwaysAcc : (stateOf s0).alwaysAcc = ∅ := by
  simp [stateOf, s0, sortedMap]

theorem s0_accounts : (stateOf s0).accounts = ∅ := by
  simp [stateOf, s0, Account.accountsOf, sortedMap]

theorem b0_assurances : (blockOf b0).extrinsic.assurances = [] := by
  simp [blockOf, b0, x0, extrinsicOf]

theorem witness_hBA (c : JAM.Crypto) (chain : JAM.Chain) :
    BlockAccOK JAM.Params.tiny c chain (stateOf s0) (blockOf b0) := by
  intro p hp
  rw [Spec.BlockWitness.throughGuarantees_avail_nil b0_assurances hp]
  refine blockAcc_empty _ _ _ s0_ready s0_alwaysAcc s0_accounts ?_
  simp only [Spec.Acc.accPrep, accPreOf, JAM.State.partialState, s0_alwaysAcc]
  simp
  decide

theorem witness_hAC (c : JAM.Crypto) (chain : JAM.Chain) :
    AcctCap JAM.Params.tiny c chain (stateOf s0) (blockOf b0) := by
  intro p hp
  rw [Spec.BlockWitness.throughGuarantees_avail_nil b0_assurances hp]
  refine acctCap_empty _ _ _ s0_ready s0_alwaysAcc ?_
  intro k a h
  simp only [accPreOf, JAM.State.partialState, s0_accounts] at h
  simp at h

theorem witness_hκ (c : JAM.Crypto) : ∀ d saf', disputesStage JAM.Params.tiny c (stateOf s0) (blockOf b0) = .ok d →
    safroleStage JAM.Params.tiny c (stateOf s0) (blockOf b0) d = .ok saf' → saf'.active.length < 2 ^ 32 := by
  intro d saf' _ hs
  rcases Spec.BlockWitness.safroleStage_active hs with h | h <;> rw [h] <;> simp [stateOf, s0]

end

/-! ## `StateInv` at the witness -/

section
open Spec.StateInv

theorem s0_avail : (stateOf s0).avail = List.replicate 2 none := by
  simp [stateOf, s0, availAssignments]

theorem s0_disputes : (stateOf s0).disputes = {} := by
  simp [stateOf, s0, disputesState, sortedSet]

theorem s0_ready_eq : (stateOf s0).ready = List.replicate 12 [] := by
  simp [stateOf, s0]

theorem s0_accumulated : (stateOf s0).accumulated = List.replicate 12 ∅ := by
  simp [stateOf, s0, hashSet]

theorem witness_hI : StateInv JAM.Params.tiny (stateOf s0) where
  rho := by
    rw [s0_avail]
    exact ⟨List.length_replicate .., fun o ho a hoa => by rw [List.eq_of_mem_replicate ho] at hoa; cases hoa⟩
  psi := by rw [s0_disputes]; exact psiBound_empty _
  belt := by unfold BeltBound; simp [stateOf, s0, History.mmr]
  ready := by
    refine ⟨?_, fun q hq => ?_⟩
    · simp only [accView, s0_ready_eq, List.length_replicate]; rfl
    · simp only [accView, s0_ready_eq] at hq; rw [List.eq_of_mem_replicate hq]; simp
  stats := Spec.BlockStats.statsBound_of_zero _ _ (fun r hr => by simp [stateOf, s0] at hr)
    (fun r hr => by simp [stateOf, s0] at hr)
  readyDeps := fun q hq e he => by
    rw [s0_ready_eq] at hq; rw [List.eq_of_mem_replicate hq] at he; cases he
  accumulated := by
    rw [s0_accumulated]
    exact ⟨List.length_replicate .., fun x hx => by rw [List.eq_of_mem_replicate hx]; simp⟩
  balance := by
    unfold Spec.Acc.BalanceBound Spec.Acc.total; rw [s0_accounts]
    rw [Std.ExtTreeMap.toList_eq_nil_iff.mpr rfl]; decide
  deposit := fun k a h => by rw [s0_accounts] at h; simp at h
  footprint := fun k a h => by rw [s0_accounts] at h; simp at h
  alwaysAccSize := by rw [s0_alwaysAcc]; simp
  lengths := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [stateOf, s0, JAM.Params.tiny, Spec.Acc.validKeyCount_eq] <;> decide

end

/-! ## The witness corollary -/

open jam_block Refines.JamBlock.Import Spec.BlockImport

/-- **`import_block_with_spec` at the witness, for any shape crypto `c`**: every hypothesis except the
    64-bit target `h64` is discharged, for the state `s0`, the block `b0` and the tiny parameters, with
    model instances computing `c` and the PVM interpreter over the page memory for Ψ_M. So the theorem's
    hypotheses are jointly satisfiable. -/
theorem witness_spec (c : JAM.Crypto) (hc : BsShape c) (h64 : 2 ^ 32 < Usize.max) :
    import.import_block_with blakeInst hasherInst Refines.JamHistory.keccakInst (modelEd c) (modelVrf c) (modelRing c)
      jam_accumulate.invoke.Interp.Insts.Jam_accumulateInvokeInvokeMemory
      jam_pvm.memory.Memory.Insts.Jam_pvmMemMem rpTiny () () anc0 root0 xh0 s0 b0 ⦃ p =>
      Lifts (fun st : state.State × jam_block.ImportTrace => (stateOf st.1, importTrace st.2)) p.1
        (JAM.importBlockWith JAM.Params.tiny c chain0 (stateOf s0) (blockOf b0)) ⦄ := by
  have hP : Refines.JamBlock.ParamsOK (Work.paramsOf rpTiny) := by
    rw [paramsOf_rpTiny]; exact Refines.JamBlock.paramsOK_tiny
  have hI : Spec.StateInv.StateInv (Work.paramsOf rpTiny) (stateOf s0) := by
    rw [paramsOf_rpTiny]; exact witness_hI
  have hBA : Refines.JamBlock.Discharge.BlockAccOK (Work.paramsOf rpTiny) c chain0 (stateOf s0) (blockOf b0) := by
    rw [paramsOf_rpTiny]; exact witness_hBA c chain0
  have hAC : Refines.JamBlock.Discharge.AcctCap (Work.paramsOf rpTiny) c chain0 (stateOf s0) (blockOf b0) := by
    rw [paramsOf_rpTiny]; exact witness_hAC c chain0
  have hκ := witness_hκ c
  rw [← paramsOf_rpTiny] at hκ
  have := Refines.JamBlock.Discharge.import_block_with_spec blakeInst hasherInst Refines.JamHistory.keccakInst (modelEd c)
    (modelVrf c) (modelRing c) jam_accumulate.invoke.Interp.Insts.Jam_accumulateInvokeInvokeMemory
    jam_pvm.memory.Memory.Insts.Jam_pvmMemMem hashRefines_model rpTiny () () c chain0 anc0 witness_hanc
    root0 xh0 s0 b0 witness_hfit witness_hroot witness_hxh witness_hsort witness_hs witness_hk witness_hcap
    (modelEd_refines c) (bsRingRefines_model c hc) (bsVrfRefines_model c hc)
    witness_hu hashRefines_model Bridge.Pvm.memRel (Refines.JamAccumulate.invokeRefinesInv_interp h64)
    Refines.JamPvm.memory_memOK keccakRefines_model h64 hP witness_hall hI hBA hAC hκ witness_hxfit
  rwa [paramsOf_rpTiny] at this

/-- **The witness, rejecting variant**: the shape witness crypto `c0`, whose verifiers return false (so
    jam-lean rejects b0 at the seal check). Hypotheses that only constrain accepted imports hold here
    without being exercised; see the accepting variant below. -/
theorem import_block_with_spec_witness (h64 : 2 ^ 32 < Usize.max) :
    import.import_block_with blakeInst hasherInst Refines.JamHistory.keccakInst (modelEd c0) (modelVrf c0) (modelRing c0)
      jam_accumulate.invoke.Interp.Insts.Jam_accumulateInvokeInvokeMemory
      jam_pvm.memory.Memory.Insts.Jam_pvmMemMem rpTiny () () anc0 root0 xh0 s0 b0 ⦃ p =>
      Lifts (fun st : state.State × jam_block.ImportTrace => (stateOf st.1, importTrace st.2)) p.1
        (JAM.importBlockWith JAM.Params.tiny c0 chain0 (stateOf s0) (blockOf b0)) ⦄ :=
  witness_spec c0 shapeWitness_shape h64

/-! ## Accepting variant -/

/-- An accepting shape crypto: every signature and VRF proof verifies; VRF outputs and the ring root are
    the shape witness's fixed-length zeros. -/
def cA : JAM.Crypto :=
  { shapeWitness with
    edVerify := fun _ _ _ => true
    bsVerify := fun _ _ _ _ => true
    bsRingVerify := fun _ _ _ _ => true }

theorem cA_shape : BsShape cA :=
  ⟨fun _ => by simp [cA, shapeWitness], fun _ => by simp [cA, shapeWitness],
   fun _ => by simp [cA, shapeWitness]⟩

/-- The header stage accepts b0 (it does not use the crypto). -/
theorem hdr_ok : headerStage chain0 (stateOf s0) (blockOf b0) = .ok () := by
  have h1 := witness_hroot
  have h2 := witness_hxh
  simp only [hashList, blockOf] at h1 h2
  unfold headerStage hdr
  simp [chain0, blockOf, b0, h0, header, h1, h2]
  rfl

/-- **jam-lean's import accepts (σ0, b0) under `cA`**. After the header stage (`hdr_ok`, which discharges
    H_R and H_X without evaluating a hash), the remaining stages are decided by the kernel. -/
theorem import_isOk :
    (JAM.importBlockWith JAM.Params.tiny cA chain0 (stateOf s0) (blockOf b0)).isOk = true := by
  rw [importBlockWith_eq, throughGuarantees_stages, hdr_ok]
  decide +kernel

theorem lifts_ok {α β : Type} {f : α → β} {r : core.result.Result α jam_block.import.BlockError}
    {e : Except JAM.BlockError β} (h : Lifts f r e) (he : e.isOk = true) :
    ∃ a, r = .Ok a ∧ e = .ok (f a) := by
  cases r with
  | Ok a => exact ⟨a, rfl, h⟩
  | Err x =>
    obtain ⟨y, -, rfl⟩ := h
    simp [Except.isOk, Except.toBool] at he

/-- **The witness, accepting variant**: under the accepting crypto `cA`, with model instances computing it,
    the Rust import of b0 on s0 returns `Ok st`, and jam-lean's import is `ok` with the bridged `st`. -/
theorem import_block_with_spec_witness_accepting (h64 : 2 ^ 32 < Usize.max) :
    import.import_block_with blakeInst hasherInst Refines.JamHistory.keccakInst (modelEd cA) (modelVrf cA)
      (modelRing cA) jam_accumulate.invoke.Interp.Insts.Jam_accumulateInvokeInvokeMemory
      jam_pvm.memory.Memory.Insts.Jam_pvmMemMem rpTiny () () anc0 root0 xh0 s0 b0 ⦃ p =>
      ∃ st, p.1 = .Ok st ∧ JAM.importBlockWith JAM.Params.tiny cA chain0 (stateOf s0) (blockOf b0)
        = .ok (stateOf st.1, importTrace st.2) ⦄ :=
  WP.spec_mono (witness_spec cA cA_shape h64) fun _ h => lifts_ok h import_isOk

end Refines.JamBlock.Witness
