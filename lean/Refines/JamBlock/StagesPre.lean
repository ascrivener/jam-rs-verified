import Refines.JamBlock.ImportHelpers
import Refines.JamBlock.Encode
import Refines.JamBlock.Params
import Refines.JamDisputes
import Refines.JamSafrole
import Refines.JamAssurances
import Bridge.JamBlockError
import Bridge.JamBlockType
import Spec.BlockImport
import Spec.BlockImportStages

/-! # Block import, stages 2–5: disputes, Safrole, the seal, assurances

Each Rust stage of `crates/jam-block/src/import.rs` before guarantees, proved to be jam-lean's stage
of `Spec.BlockImport` (`docs/block-import-stages.md`): `Bridge.Block.Lifts bridge r (stage …)`, so
success is jam-lean's result through `bridge`, failure is jam-lean's error through `blockErrorOf`,
and `Err Internal` is unreachable. The Rust arguments are the pieces of the pre-state `s` and block
`b` that jam-lean reads; derived pieces (the Ed25519 key lists) come with their helper spec's
postcondition. Each theorem carries its component theorem's hypotheses unchanged. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamBlock.StagesPre

open jam_block Bridge Bridge.Block Bridge.JamSafrole Refines.JamBlock.Import

/-- `(header h).offendersMark` as `hashes_eq` reads it. -/
theorem offendersMark_list (h : jam_codec.Header) :
    (header h).offendersMark.map (·.toList) = h.offenders_mark.val.map hashList := by
  simp [header, hashList, List.map_map, Function.comp_def]

theorem hashList_fun : hashList = fun x : Std.Array U8 32#usize => x.val.map (fun b => UInt8.ofNat b.val) := by
  funext x; simp [hashList]

/-- **Stage 2, disputes** (jam-lean `disputesStage`): §10 on $\psi$ and $\rho$, then
$\mathbf{H}_O$. `active_ed` and `prev_ed` are $(\kappa)_e$ and $(\lambda)_e$ (`eds_spec`). -/
theorem disputes_stage_spec {Hs E : Type} (hinst : jam_hash.Blake2b256 Hs) (einst : jam_ed25519.EdVerify E)
    (hH : HashRefines hinst.hash256) (c : JAM.Crypto) (hE : EdVerifyRefines einst.ed_verify c)
    (rp : jam_work.Params) (s : state.State) (b : jam_codec.Block) (active_ed prev_ed : Slice Hash32)
    (hae : active_ed.val.map alist = (s.active.val.map alist).map JAM.ValidatorKey.ed)
    (hpe : prev_ed.val.map alist = (s.prev.val.map alist).map JAM.ValidatorKey.ed)
    (hψ : StateInv s.disputes) (hcap : StateCap s.disputes)
    (hρ : RhoInv s.avail.val) :
    import.disputes_stage hinst einst rp s.tau active_ed prev_ed s.disputes s.avail b.extrinsic.disputes
      b.header ⦃ r =>
      Lifts disputesOutput r (Spec.BlockImport.disputesStage (Work.paramsOf rp) c (stateOf s) (blockOf b)) ∧
      ∀ o, r = .Ok o → StateInv o.state ⦄ := by
  have hin : disputesInput s.tau active_ed prev_ed =
      { slot := (stateOf s).tau, activeEd := (stateOf s).active.map JAM.ValidatorKey.ed,
        previousEd := (stateOf s).prev.map JAM.ValidatorKey.ed } := by
    simp only [disputesInput, stateOf]
    rw [← hae, ← hpe]; rfl
  unfold import.disputes_stage Spec.BlockImport.disputesStage
  step with Refines.JamDisputes.disputes_transition_spec hinst einst hH c hE (Work.paramsOf rp) rp.epoch_len
    s.tau rfl active_ed prev_ed s.disputes hψ hcap s.avail hρ b.extrinsic.disputes as ⟨r, hr, hinv⟩
  rw [hin] at hr
  have hd : (stateOf s).disputes = disputesState s.disputes := rfl
  have ha : (stateOf s).avail = availAssignments s.avail.val := rfl
  have hx : (blockOf b).extrinsic.disputes = disputes b.extrinsic.disputes := rfl
  rw [hd, ha, hx, ← hr]
  cases r with
  | Ok o =>
    simp only [disputesResult, Except.mapError, Bind.bind, Except.bind]
    step with hashes_eq_spec as ⟨bb, hb⟩
    have hbb : ((blockOf b).header.offendersMark.map (fun x => ByteArray.toList x) ==
        (disputesOutput o).offendersMark) = bb := by
      rw [hb]; simp [blockOf, header, disputesOutput, alloc.vec.Vec.deref, List.map_map,
        Function.comp_def, hashList_fun]
    rw [hbb]
    cases bb with
    | true =>
      simp only [ite_true, WP.spec_ok, Spec.BlockImport.hdr, pure, Except.pure]
      exact ⟨rfl, fun o' ho' => by cases ho'; exact hinv o rfl⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false, WP.spec_ok, Spec.BlockImport.hdr, throw, throwThe,
        MonadExceptOf.throw]
      exact ⟨⟨_, rfl, rfl⟩, fun o' ho' => by cases ho'⟩
  | Err e =>
    simp only [WP.spec_ok]
    refine ⟨⟨_, rfl, ?_⟩, fun o' ho' => by cases ho'⟩
    simp [disputesResult, Except.mapError, Bind.bind, Except.bind]

/-- `(stateOf s).safrole` is the Rust `SafroleState` built from `s`'s nine Safrole fields, through
`Bridge.JamSafrole.state`. -/
theorem stateOf_safrole (s : state.State) :
    (stateOf s).safrole = Bridge.JamSafrole.state ⟨s.tau, s.eta, s.prev, s.active, s.pending, s.staging,
      s.accumulator, s.seal_keys, s.ring_root⟩ := by
  rw [Spec.BlockImportStages.state_safrole]; rfl

/-- The safrole stage's `ParamsAgree`: `safrole_params` copies the three fields. -/
theorem paramsAgree (rp : jam_work.Params) :
    Refines.JamSafrole.ParamsAgree (Work.paramsOf rp) ⟨rp.epoch_len, rp.epoch_tail_start, rp.max_block_tickets⟩ :=
  ⟨rfl, rfl, rfl⟩

/-- **Stage 3, Safrole** (jam-lean `safroleStage`): §6 on the Safrole part of σ with
$\mathcal{Y}(\mathbf{H}_V)$ as entropy and the disputes stage's offenders, then $\mathbf{H}_E$ and
$\mathbf{H}_W$. `d` is the Rust disputes stage's output, whose offender set is ascending (`hd`, the
disputes stage's postcondition). -/
theorem safrole_stage_spec {Hs V R : Type} (hinst : jam_hash.Blake2b256 Hs) (vinst : jam_safrole.BsVrf V)
    (rinst : jam_safrole.BsRing R) (ring : R) (hH : HashRefines hinst.hash256) (c : JAM.Crypto)
    (hR : BsRingRefines rinst ring c) (hV : BsVrfRefines vinst c)
    (rp : jam_work.Params) (s : state.State) (b : jam_codec.Block) (d : jam_disputes.DisputesOutput)
    (hd : StateInv d.state) :
    import.safrole_stage hinst vinst rinst ring rp
      ⟨s.tau, s.eta, s.prev, s.active, s.pending, s.staging, s.accumulator, s.seal_keys, s.ring_root⟩
      b.header b.extrinsic.tickets (alloc.vec.Vec.deref d.state.offenders) ⦃ r =>
      Lifts Bridge.JamSafrole.state r
        (Spec.BlockImport.safroleStage (Work.paramsOf rp) c (stateOf s) (blockOf b) (disputesOutput d)) ⦄ := by
  unfold import.safrole_stage Spec.BlockImport.safroleStage
  step as ⟨s1, hs1⟩
  step with hV.2 s1 as ⟨a, ha⟩
  step with copy_hashes_spec as ⟨v, hv⟩
  simp only [import.safrole_params]
  step with Refines.JamSafrole.safrole_spec hinst vinst rinst hH c ring hR (Work.paramsOf rp) _ (paramsAgree rp) as ⟨r, hr⟩
  have hoff : (disputesOutput d).state.offenders.toList = v.val.map alist := by
    simp only [disputesOutput, disputesState]
    rw [Bridge.JamCollections.sortedSet_toList Bridge.JamCollections.octets32 _ hd.2.2.2, hv]
    simp [alloc.vec.Vec.deref, alist_eq_hashList, Bridge.hashList_eq_octets32]
  have hent : c.bsOut (blockOf b).header.vrfSig.toList = alist a := by
    rw [ha]; simp [blockOf, header, sbytes, hs1]
  have hin : Bridge.JamSafrole.input (jam_safrole.SafroleInput.mk b.header.slot a b.extrinsic.tickets v) =
      JAM.SafroleInput.mk (blockOf b).header.slot (c.bsOut (blockOf b).header.vrfSig.toList)
        (blockOf b).extrinsic.tickets (disputesOutput d).state.offenders.toList := by
    rw [hent, hoff]; rfl
  rw [hin, ← stateOf_safrole] at hr
  rw [← hr]
  cases r with
  | Ok o =>
    obtain ⟨saf, so⟩ := o
    simp only [Bridge.JamSafrole.result, Except.mapError, Bind.bind, Except.bind]
    step with epoch_mark_eq_spec as ⟨b1, hb1⟩
    clear hr hin hent hoff
    cases b1 with
    | false =>
      simp only [Bool.false_eq_true, ite_false, WP.spec_ok]
      simp only [blockOf, header, Bridge.JamSafrole.output, Spec.BlockImport.hdr]
      split_ifs with h1
      · exfalso
        revert h1 hb1
        cases b.header.epoch_mark <;> cases so.epoch_mark <;> simp
      · simp [h1, Lifts, blockErrorOf, headerMsg, throw, throwThe, MonadExceptOf.throw]
    | true =>
      simp only [ite_true]
      step with tickets_mark_eq_spec as ⟨b2, hb2⟩
      simp only [blockOf, header, Bridge.JamSafrole.output, Spec.BlockImport.hdr]
      cases b2 with
      | false =>
        simp only [Bool.false_eq_true, ite_false, WP.spec_ok]
        split_ifs with h1
        · simp only [h1, ite_true, pure, Except.pure]
          split_ifs with h2
          · exfalso
            revert h2 hb2
            cases b.header.winners_mark <;> cases so.tickets_mark <;> simp
          · simp [h2, Lifts, blockErrorOf, headerMsg, throw, throwThe, MonadExceptOf.throw]
        · exfalso
          revert h1 hb1
          cases b.header.epoch_mark <;> cases so.epoch_mark <;> simp
      | true =>
        simp only [ite_true, WP.spec_ok]
        split_ifs with h1
        · simp only [h1, ite_true, pure, Except.pure]
          split_ifs with h2
          · simp [h2, Lifts]
          · exfalso
            revert h2 hb2
            cases b.header.winners_mark <;> cases so.tickets_mark <;> simp
        · exfalso
          revert h1 hb1
          cases b.header.epoch_mark <;> cases so.epoch_mark <;> simp
  | Err e =>
    simp only [WP.spec_ok]
    exact ⟨_, rfl, by simp [Bridge.JamSafrole.result, Except.mapError, Bind.bind, Except.bind]⟩

/-- **Stage 4, the seal** (jam-lean `sealStage`): $\mathbf{H}_I$ indexes $\kappa'$, then the seal
and entropy-source signatures (`seal_valid`) under the author's Bandersnatch key. `saf` is the Rust
Safrole stage's result. `hu` is `seal_valid_spec`'s length margin on the unsigned header encoding. -/
theorem seal_stage_spec {V : Type} (vinst : jam_safrole.BsVrf V) (c : JAM.Crypto) (hV : BsVrfRefines vinst c)
    (rp : jam_work.Params) (saf : jam_safrole.SafroleState) (b : jam_codec.Block)
    (hu : (header b.header).encodeUnsigned.length + 300 ≤ Usize.max) :
    import.seal_stage vinst rp saf b.header ⦃ r =>
      Lifts id r (Spec.BlockImport.sealStage (Work.paramsOf rp) c (blockOf b) (Bridge.JamSafrole.state saf)) ⦄ := by
  unfold import.seal_stage Spec.BlockImport.sealStage
  have hci : (UScalar.cast .Usize b.header.author_index).val = b.header.author_index.val := by
    rw [UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt
    have := b.header.author_index.hBounds
    rcases System.Platform.numBits_eq with h' | h' <;> simp [UScalarTy.numBits, h'] at * <;> omega
  simp only [lift, Std.bind_ok]
  have hidx : (blockOf b).header.authorIndex = b.header.author_index.val := rfl
  have hlen : (Bridge.JamSafrole.state saf).active.length = saf.active.val.length := by
    simp [Bridge.JamSafrole.state]
  by_cases hge : UScalar.cast .Usize b.header.author_index >= alloc.vec.Vec.len saf.active
  · have hn : ¬ (blockOf b).header.authorIndex < (Bridge.JamSafrole.state saf).active.length := by
      rw [hidx, hlen, ← hci]; simp at hge; scalar_tac
    simp only [hge, ite_true, WP.spec_ok, Spec.BlockImport.hdr, hn, decide_false, Bool.false_eq_true,
      ite_false, throw, throwThe, MonadExceptOf.throw]
    exact ⟨_, rfl, rfl⟩
  · have hy : (blockOf b).header.authorIndex < (Bridge.JamSafrole.state saf).active.length := by
      rw [hidx, hlen, ← hci]; simp at hge; scalar_tac
    simp only [hge, ite_false, Spec.BlockImport.hdr, hy, decide_true, ite_true]
    step as ⟨a, ha⟩
    step with Refines.JamSafrole.key_bs_spec as ⟨author, hauthor⟩
    step with Refines.JamCodec.header_encode_unsigned_spec b.header (alloc.vec.Vec.new U8) (by simp; omega)
      as ⟨unsigned, hun⟩
    simp only [import.safrole_params]
    step as ⟨a1, ha1⟩
    have hub : (header b.header).encodeUnsigned = sbytes (alloc.vec.Vec.deref unsigned) := by
      rw [show bytes (alloc.vec.Vec.new U8) = [] from rfl, List.nil_append] at hun
      rw [← hun]; simp [sbytes, alloc.vec.Vec.deref]
    have hul : (alloc.vec.Vec.deref unsigned).val.length + 300 ≤ Usize.max := by
      have := congrArg List.length hub; simp [sbytes] at this; simp [alloc.vec.Vec.deref]; omega
    step with Refines.JamSafrole.seal_valid_spec vinst c hV (Work.paramsOf rp)
      ⟨rp.epoch_len, rp.epoch_tail_start, rp.max_block_tickets⟩ rfl saf.seal_keys a1 author
      b.header.slot (alloc.vec.Vec.deref unsigned) b.header.seal_sig b.header.vrf_sig (header b.header)
      rfl hub rfl rfl hul as ⟨bb, hbb⟩
    have heta : (Bridge.JamSafrole.state saf).eta.getD 3 [] = alist a1 := by
      rw [Refines.JamSafrole.eta_getD saf 3 (by decide), ha1]
    have hauth : ((Bridge.JamSafrole.state saf).active.getD (blockOf b).header.authorIndex
        JAM.ValidatorKey.null).bs = alist author := by
      rw [hauthor, ha, List.getD_eq_getElem _ _ hy]; simp [Bridge.JamSafrole.state, hci, hidx]
    simp only [blockOf] at heta hauth ⊢
    simp only [heta, hauth]
    rw [show (Bridge.JamSafrole.state saf).sealKeys = sealKeys saf.seal_keys from rfl, ← hbb]
    cases bb <;> simp [Lifts, blockErrorOf, headerMsg, Except.pure, throw, throwThe, MonadExceptOf.throw,
      Bind.bind, Except.bind]

/-- **Stage 5, assurances** (jam-lean `assurancesStage`): §11.2 on the disputes stage's $\rho^\dagger$
with $(\kappa)_e$ and $|\kappa'|$. `active_ed` is $(\kappa)_e$ (`eds_spec`), `d` the Rust disputes stage's
output and `saf` the Rust Safrole stage's result. The success value goes through the bridge of
`assurances_spec` (`assurancesResult`). `hρ` is `assurances_spec`'s `RhoInv`, which the spine owes from
the disputes output. `hκ`: the Rust passes $|\kappa'|$ as a `u32`, so it must fit. -/
theorem assurances_stage_spec {Hs E : Type} (hinst : jam_hash.Blake2b256 Hs) (einst : jam_ed25519.EdVerify E)
    (hH : HashRefines hinst.hash256) (c : JAM.Crypto) (hE : EdVerifyRefines einst.ed_verify c)
    (rp : jam_work.Params) (s : state.State) (b : jam_codec.Block) (d : jam_disputes.DisputesOutput)
    (saf : jam_safrole.SafroleState) (active_ed : alloc.vec.Vec Hash32)
    (hae : active_ed.val.map alist = (s.active.val.map alist).map JAM.ValidatorKey.ed)
    (hρ : RhoInv d.assignments.val) (hκ : saf.active.val.length < 2 ^ 32) :
    import.assurances_stage hinst einst rp active_ed saf d.assignments
      (alloc.vec.Vec.deref b.extrinsic.assurances) b.header ⦃ r =>
      Lifts (fun p => (p.1.val.map workReport, availAssignments p.2.val)) r
        (Spec.BlockImport.assurancesStage (Work.paramsOf rp) c (stateOf s) (blockOf b) (disputesOutput d)
          (Bridge.JamSafrole.state saf)) ⦄ := by
  unfold import.assurances_stage Spec.BlockImport.assurancesStage
  simp only [lift, Std.bind_ok]
  have hcast : (UScalar.cast .U32 (alloc.vec.Vec.len saf.active)).val = saf.active.val.length := by
    rw [UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt
    simp [UScalarTy.numBits]; omega
  step with Refines.JamAssurances.assurances_spec hinst einst hH c hE (Work.paramsOf rp) rp.assurance_timeout rfl
    _ d.assignments _ hρ as ⟨r, hr⟩
  have hin : assurancesInput (jam_assurances.AssurancesInput.mk b.header.slot b.header.parent active_ed
      (UScalar.cast .U32 (alloc.vec.Vec.len saf.active))) =
      { slot := (blockOf b).header.slot, parent := (blockOf b).header.parent,
        activeEd := (stateOf s).active.map JAM.ValidatorKey.ed,
        postActiveCount := (Bridge.JamSafrole.state saf).active.length } := by
    simp only [assurancesInput, hcast, stateOf, blockOf, header, Bridge.JamSafrole.state, List.length_map]
    rw [← hae]; simp [alist_eq_hashList]
  have hx : (alloc.vec.Vec.deref b.extrinsic.assurances).val.map assurance =
      (blockOf b).extrinsic.assurances := by
    simp [alloc.vec.Vec.deref, blockOf, extrinsicOf]
  rw [hin, hx] at hr
  rw [show (disputesOutput d).assignments = availAssignments d.assignments.val from rfl, ← hr]
  cases r with
  | Ok o =>
    obtain ⟨w, a⟩ := o
    simp [assurancesResult, Except.mapError, Lifts]
  | Err e =>
    simp only [WP.spec_ok]
    exact ⟨_, rfl, by simp [assurancesResult, Except.mapError]⟩

end Refines.JamBlock.StagesPre
