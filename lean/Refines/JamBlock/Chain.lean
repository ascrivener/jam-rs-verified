import Refines.JamBlock.Closed
import Refines.JamBlock.StateInvChain
import Spec.BlockImportChain
import Bridge.JamAccSize

/-! # Block import along a chain of blocks

`importChainR` is the Rust `import_block_with` called block by block, as a caller would: the
`&mut inv` threaded through, the ancestors grown by each imported header, the prior state root from a
caller function `rootOf`, each block paired with its extrinsic hash, stopping at the first `Err`.
`import_chain_core` proves it returns jam-lean's `Spec.BlockImport.importChainWith` through `Lifts`,
from any per-block refinement theorem that also returns `StateInvR` of the posterior state.

What carries from one block to the next: `StateInvR` (the step theorem's postcondition) and jam-lean's
`StateInv` (`Discharge.stateInv_preserved_of`, which needs `0 < E`). What stays per block, at jam-lean's
intermediate state: `BlockAccOK`, `AcctCap` and the root's correctness. The disputes sets' room
(`Bridge.StateCap`) is not a hypothesis: `Discharge.stateCap_of_inv` derives it from `StateInv`. What stays per block on the block alone: `hxh`, `BlockSorted`, the size bounds and
`GuaranteeOk`. -/

open Aeneas Aeneas.Std Result jam_block Bridge Bridge.Block Spec.BlockImportClosed

namespace Refines.JamBlock.Chain

/-- **The generic chain run.** `step inv anc s x` imports block `blk x` with the retained headers `anc`
    on the Rust state `s`; the run imports the list element by element, `anc` grown by each imported
    header, `inv` threaded, stopping at the first `Err`. A list of ancestors longer than `Usize.max`
    (not a slice) fails. `importChainR` (caller-supplied root and extrinsic hash) and
    `Refines.JamBlock.ChainWrapper.importChain` (the `import_block` wrapper) are instances. -/
def runChain {β I : Type}
    (step : I → Slice jam_codec.Header → state.State → β →
      Result (core.result.Result (state.State × jam_block.ImportTrace) import.BlockError × I))
    (blk : β → jam_codec.Block) :
    I → List jam_codec.Header → state.State → List β →
    Result (core.result.Result (state.State × List jam_block.ImportTrace) import.BlockError × I)
  | inv, _, s, [] => ok (.Ok (s, []), inv)
  | inv, anc, s, x :: xs =>
    if h : anc.length ≤ Usize.max then
      Std.bind (step inv (Slice.from anc h) s x)
        fun p => match p.1 with
          | .Err e => ok (.Err e, p.2)
          | .Ok st =>
            Std.bind (runChain step blk p.2 (anc ++ [(blk x).header]) st.1 xs)
              fun q => ok (match q.1 with
                | .Ok r => .Ok (r.1, st.2 :: r.2)
                | .Err e => .Err e, q.2)
    else fail .panic

/-- The generic per-block hypotheses at jam-lean's intermediate states: for each split
    `xs = pre ++ x :: post` such that jam-lean accepts `pre`, `Pre` holds at the retained headers and the
    state `pre` leads to. -/
def ChainOKG {β : Type} (P : JAM.Params) (c : JAM.Crypto) (blk : β → jam_codec.Block)
    (Pre : JAM.Chain → JAM.State → β → Prop) (chain : JAM.Chain) (σ : JAM.State) (xs : List β) : Prop :=
  ∀ pre x post σ' ts, xs = pre ++ x :: post →
    Spec.BlockImport.importChainWith P c chain σ (pre.map (fun x => blockOf (blk x))) = .ok (σ', ts) →
    Pre ⟨chain.ancestors ++ pre.map (fun x => header (blk x).header)⟩ σ' x

theorem chainOKG_head {β : Type} {P c} {blk : β → jam_codec.Block} {Pre chain σ x xs}
    (h : ChainOKG P c blk Pre chain σ (x :: xs)) : Pre chain σ x := by
  have := h [] x xs σ [] rfl rfl
  simpa using this

theorem chainOKG_tail {β : Type} {P c} {blk : β → jam_codec.Block} {Pre chain σ σ' t x xs}
    (h : ChainOKG P c blk Pre chain σ (x :: xs))
    (hi : JAM.importBlockWith P c chain σ (blockOf (blk x)) = .ok (σ', t)) :
    ChainOKG P c blk Pre ⟨chain.ancestors ++ [header (blk x).header]⟩ σ' xs := by
  intro pre y post σ'' ts hb hr
  have := h (x :: pre) y post σ'' (t :: ts) (by simp [hb])
    (by rw [List.map_cons, Spec.BlockImport.importChainWith_cons_ok _ hi]
        show Except.map _ (Spec.BlockImport.importChainWith P c ⟨chain.ancestors ++ [header (blk x).header]⟩ σ' _) = _
        rw [hr]; rfl)
  simpa using this

/-- **The generic chain refinement.** If every step returns jam-lean's `importBlockWith` through `Lifts`
    and `StateInvR` of the posterior, under `hanc`, `hfit`, `StateInvR`, `StateInv`, a block-only
    hypothesis `Q` and a hypothesis `Pre` at jam-lean's state that gives `BlockAccOK` and `AcctCap`
    (`hacc`), then the run returns jam-lean's `importChainWith` through `Lifts`, under `0 < E`, `hanc`,
    `StateInvR` and `StateInv` of the starting state, `hlen`, `hfit` over every header, `Q` at every
    block and `ChainOKG … Pre`. -/
theorem runChain_spec {β I : Type}
    (step : I → Slice jam_codec.Header → state.State → β →
      Result (core.result.Result (state.State × jam_block.ImportTrace) import.BlockError × I))
    (blk : β → jam_codec.Block) (P : JAM.Params) (c : JAM.Crypto) (Q : β → Prop)
    (Pre : JAM.Chain → JAM.State → β → Prop)
    (hstep : ∀ inv chain (anc : Slice jam_codec.Header) s x, chain.ancestors = anc.val.map header →
      (∀ g ∈ anc.val ++ [(blk x).header], (header g).encode.length ≤ Usize.max) → StateInvR s →
      Spec.StateInv.StateInv P (stateOf s) → Q x → Pre chain (stateOf s) x →
      step inv anc s x ⦃ p =>
        Lifts (fun st : state.State × jam_block.ImportTrace => (stateOf st.1, importTrace st.2)) p.1
          (JAM.importBlockWith P c chain (stateOf s) (blockOf (blk x))) ∧
        ∀ st, p.1 = .Ok st → StateInvR st.1 ∧ ∀ r ∈ st.2.available.val, ReportSorted r ⦄)
    (hacc : ∀ chain σ x, Pre chain σ x →
      Discharge.BlockAccOK P c chain σ (blockOf (blk x)) ∧ Discharge.AcctCap P c chain σ (blockOf (blk x)))
    (hE : 0 < P.epochLen) :
    ∀ (xs : List β) (inv : I) (chain : JAM.Chain) (anc : List jam_codec.Header) (s : state.State),
      chain.ancestors = anc.map header → StateInvR s → Spec.StateInv.StateInv P (stateOf s) →
      anc.length + xs.length ≤ Usize.max →
      (∀ g ∈ anc ++ xs.map (fun x => (blk x).header), (header g).encode.length ≤ Usize.max) →
      (∀ x ∈ xs, Q x) → ChainOKG P c blk Pre chain (stateOf s) xs →
      runChain step blk inv anc s xs ⦃ p =>
        Lifts (fun st : state.State × List jam_block.ImportTrace => (stateOf st.1, st.2.map importTrace)) p.1
          (Spec.BlockImport.importChainWith P c chain (stateOf s) (xs.map (fun x => blockOf (blk x)))) ∧
        ∀ st, p.1 = .Ok st → StateInvR st.1 ∧ ∀ tr ∈ st.2, ∀ r ∈ tr.available.val, ReportSorted r ⦄
  | [], inv, chain, anc, s, _, hs, _, _, _, _, _ => by
    simp only [runChain, WP.spec_ok, List.map_nil, Spec.BlockImport.importChainWith_nil]
    refine ⟨rfl, ?_⟩
    rintro ⟨s', ts⟩ hst
    have hst' : (core.result.Result.Ok (s, ([] : List jam_block.ImportTrace)) :
        core.result.Result (state.State × List jam_block.ImportTrace) import.BlockError) = .Ok (s', ts) := hst
    injection hst' with h
    injection h with h1 h2
    subst h1 h2
    exact ⟨hs, fun tr htr => by simp at htr⟩
  | x :: xs, inv, chain, anc, s, hanc, hs, hI, hlen, hfit, hQ, hC => by
    have hl : anc.length ≤ Usize.max := by simp at hlen; omega
    have hpre := chainOKG_head hC
    obtain ⟨hBA, -⟩ := hacc _ _ _ hpre
    rw [runChain, dite_eq_left_of_eq_true (eq_true hl)]
    refine WP.spec_bind (hstep inv chain (Slice.from anc hl) s x
      (by rw [Slice.from_val]; exact hanc)
      (fun g hg => hfit g (by rw [Slice.from_val] at hg; simp at hg ⊢; tauto)) hs hI
      (hQ x (by simp)) hpre) ?_
    rintro ⟨r, inv'⟩ ⟨hL, hR⟩
    cases r with
    | Err e =>
      rw [WP.spec_ok]
      obtain ⟨y, hy, he⟩ := hL
      refine ⟨⟨y, hy, by rw [List.map_cons, Spec.BlockImport.importChainWith_cons_error _ he]⟩, ?_⟩
      intro st' h
      have h' : (core.result.Result.Err e :
          core.result.Result (state.State × List jam_block.ImportTrace) import.BlockError) = .Ok st' := h
      cases h'
    | Ok st =>
      have hL : JAM.importBlockWith P c chain (stateOf s) (blockOf (blk x)) =
          .ok (stateOf st.1, importTrace st.2) := hL
      obtain ⟨hs', hst⟩ := hR st rfl
      have hI' := Discharge.stateInv_preserved_of hE hL hI hBA
      refine WP.spec_bind (runChain_spec step blk P c Q Pre hstep hacc hE xs inv'
        ⟨chain.ancestors ++ [header (blk x).header]⟩ (anc ++ [(blk x).header]) st.1 (by simp [hanc]) hs' hI'
        (by simp at hlen ⊢; omega)
        (fun g hg => hfit g (by simp at hg ⊢; tauto))
        (fun y hy => hQ y (by simp [hy]))
        (chainOKG_tail hC hL)) ?_
      rintro ⟨r', inv''⟩ ⟨hL', hR'⟩
      rw [WP.spec_ok, List.map_cons, Spec.BlockImport.importChainWith_cons_ok _ hL]
      cases r' with
      | Ok r =>
        have : _ = _ := hL'
        refine ⟨?_, ?_⟩
        · simp only [Lifts]; rw [show (blockOf (blk x)).header = header (blk x).header from rfl, this]; rfl
        · rintro ⟨s', ts⟩ h
          have h' : (core.result.Result.Ok (r.1, st.2 :: r.2) :
              core.result.Result (state.State × List jam_block.ImportTrace) import.BlockError) =
              .Ok (s', ts) := h
          injection h' with h''
          injection h'' with h1 h2
          subst h1 h2
          obtain ⟨hr1, hr2⟩ := hR' r rfl
          refine ⟨hr1, fun tr htr => ?_⟩
          rcases List.mem_cons.mp htr with rfl | htr
          · exact hst
          · exact hr2 tr htr
      | Err e =>
        refine ⟨?_, ?_⟩
        · obtain ⟨y, hy, he⟩ := hL'
          refine ⟨y, hy, ?_⟩
          rw [show (blockOf (blk x)).header = header (blk x).header from rfl, he]; rfl
        · intro st' h
          have h' : (core.result.Result.Err e :
              core.result.Result (state.State × List jam_block.ImportTrace) import.BlockError) = .Ok st' := h
          cases h'

/-- The Rust import over a list of blocks: block `i` is imported with the headers retained so far
    (`anc`, grown by each imported header), the prior state root `rootOf s` of the current Rust state,
    and its paired extrinsic hash; `inv` is threaded; the first `Err` ends the run (`runChain`). -/
def importChainR {H K E V R I M : Type} (hB : jam_hash.Blake2b256 H) (kI : jam_hash.Keccak256 K)
    (eI : jam_ed25519.EdVerify E) (vI : jam_safrole.BsVrf V) (rI : jam_safrole.BsRing R)
    (invI : jam_accumulate.invoke.Invoke I M) (memI : jam_pvm.mem.Mem M) (rp : jam_work.Params)
    (ring : R) (rootOf : state.State → Std.Array U8 32#usize) :
    I → List jam_codec.Header → state.State → List (jam_codec.Block × Std.Array U8 32#usize) →
    Result (core.result.Result (state.State × List jam_block.ImportTrace) import.BlockError × I) :=
  runChain (fun inv anc s bx =>
    import.import_block_with hB kI eI vI rI invI memI rp ring inv anc (rootOf s) bx.2 s bx.1) (·.1)

/-- The block-level refinement a chain is built from: jam-lean's `importBlockWith` through `Lifts`,
    and `StateInvR` of the posterior Rust state, under `import_block_spec_pvm`'s hypotheses. -/
def StepSpec {H K E V R I M : Type} (hB : jam_hash.Blake2b256 H) (kI : jam_hash.Keccak256 K)
    (eI : jam_ed25519.EdVerify E) (vI : jam_safrole.BsVrf V) (rI : jam_safrole.BsRing R)
    (invI : jam_accumulate.invoke.Invoke I M) (memI : jam_pvm.mem.Mem M) (rp : jam_work.Params)
    (ring : R) (c : JAM.Crypto) : Prop :=
  ∀ (inv : I) (chain : JAM.Chain) (ancestors : Slice jam_codec.Header)
    (root xh : Std.Array U8 32#usize) (s : state.State) (b : jam_codec.Block),
    chain.ancestors = ancestors.val.map header →
    (∀ g ∈ ancestors.val ++ [b.header], (header g).encode.length ≤ Usize.max) →
    hashList root = (stateOf s).root → hashList xh = (blockOf b).extrinsic.hash →
    BlockSorted b → StateInvR s →
    (header b.header).encodeUnsigned.length + 300 ≤ Usize.max →
    (∀ g ∈ b.extrinsic.guarantees.val, Refines.JamReports.GuaranteeOk g) →
    Spec.StateInv.StateInv (Work.paramsOf rp) (stateOf s) →
    Discharge.BlockAccOK (Work.paramsOf rp) c chain (stateOf s) (blockOf b) →
    Discharge.AcctCap (Work.paramsOf rp) c chain (stateOf s) (blockOf b) →
    (blockOf b).extrinsic.encode.length ≤ Usize.max →
    import.import_block_with hB kI eI vI rI invI memI rp ring inv ancestors root xh s b ⦃ p =>
      Lifts (fun st : state.State × jam_block.ImportTrace => (stateOf st.1, importTrace st.2)) p.1
        (JAM.importBlockWith (Work.paramsOf rp) c chain (stateOf s) (blockOf b)) ∧
      ∀ st, p.1 = .Ok st → StateInvR st.1 ∧ ∀ r ∈ st.2.available.val, ReportSorted r ⦄

/-- The per-block hypotheses that depend on the block only, in order: `hxh` (the paired hash is the
    extrinsic's hash), `hsort` (`BlockSorted`), `hu` (the unsigned header's encoding fits),
    `hall` (`GuaranteeOk` for every guarantee) and `hxfit` (the extrinsic's encoding fits). -/
def BlockOK (bx : jam_codec.Block × Std.Array U8 32#usize) : Prop :=
  hashList bx.2 = (blockOf bx.1).extrinsic.hash ∧ BlockSorted bx.1 ∧
    (header bx.1.header).encodeUnsigned.length + 300 ≤ Usize.max ∧
    (∀ g ∈ bx.1.extrinsic.guarantees.val, Refines.JamReports.GuaranteeOk g) ∧
    (blockOf bx.1).extrinsic.encode.length ≤ Usize.max

/-- The per-block hypotheses at jam-lean's intermediate state `σ` with retained headers `ch`, in order:
    `hBA` (`Discharge.BlockAccOK`), `hAC` (`Discharge.AcctCap`, the undischarged row (A′)) and `hroot` (the
    caller's `rootOf` is the state root `σ.root` at every Rust state bridging to `σ`). -/
def StepOK (P : JAM.Params) (c : JAM.Crypto) (rootOf : state.State → Std.Array U8 32#usize)
    (ch : JAM.Chain) (σ : JAM.State) (b : jam_codec.Block) : Prop :=
  Discharge.BlockAccOK P c ch σ (blockOf b) ∧ Discharge.AcctCap P c ch σ (blockOf b) ∧
    (∀ s', StateInvR s' → stateOf s' = σ → hashList (rootOf s') = σ.root)

/-- The chain-level hypotheses at every block: for each split `blocks = pre ++ bx :: post` such that
    jam-lean accepts `pre`, `StepOK` holds at the state and retained headers `pre` leads to, i.e.
    `hBA`, `hAC` and `hroot` at block `bx` (`ChainOKG`). -/
def ChainOK (P : JAM.Params) (c : JAM.Crypto) (rootOf : state.State → Std.Array U8 32#usize)
    (chain : JAM.Chain) (σ : JAM.State) (blocks : List (jam_codec.Block × Std.Array U8 32#usize)) : Prop :=
  ChainOKG P c (·.1) (fun ch σ bx => StepOK P c rootOf ch σ bx.1) chain σ blocks

/-- **The chain refinement, from any block-level step theorem.** If `step` gives the block-level
    refinement with `StateInvR` of the posterior (`StepSpec`), the Rust chain run returns jam-lean's
    `importChainWith` through `Lifts`, from a Rust state with `StateInvR` and `StateInv`, under `0 < E`,
    the per-block hypotheses on the blocks (`BlockOK`, `hfit`, `hlen`) and at jam-lean's intermediate
    states (`ChainOK`). `runChain_spec` at `importChainR`. -/
theorem import_chain_core {H K E V R I M : Type} (hB : jam_hash.Blake2b256 H) (kI : jam_hash.Keccak256 K)
    (eI : jam_ed25519.EdVerify E) (vI : jam_safrole.BsVrf V) (rI : jam_safrole.BsRing R)
    (invI : jam_accumulate.invoke.Invoke I M) (memI : jam_pvm.mem.Mem M) (rp : jam_work.Params)
    (ring : R) (c : JAM.Crypto) (step : StepSpec hB kI eI vI rI invI memI rp ring c)
    (hE : 0 < (Work.paramsOf rp).epochLen) (rootOf : state.State → Std.Array U8 32#usize) :
    ∀ (blocks : List (jam_codec.Block × Std.Array U8 32#usize)) (inv : I) (chain : JAM.Chain)
      (anc : List jam_codec.Header) (s : state.State),
      chain.ancestors = anc.map header → StateInvR s →
      Spec.StateInv.StateInv (Work.paramsOf rp) (stateOf s) →
      anc.length + blocks.length ≤ Usize.max →
      (∀ g ∈ anc ++ blocks.map (fun bx => bx.1.header), (header g).encode.length ≤ Usize.max) →
      (∀ bx ∈ blocks, BlockOK bx) →
      ChainOK (Work.paramsOf rp) c rootOf chain (stateOf s) blocks →
      importChainR hB kI eI vI rI invI memI rp ring rootOf inv anc s blocks ⦃ p =>
        Lifts (fun st : state.State × List jam_block.ImportTrace => (stateOf st.1, st.2.map importTrace)) p.1
          (Spec.BlockImport.importChainWith (Work.paramsOf rp) c chain (stateOf s)
            (blocks.map (fun bx => blockOf bx.1))) ∧
        ∀ st, p.1 = .Ok st → StateInvR st.1 ∧ ∀ tr ∈ st.2, ∀ r ∈ tr.available.val, ReportSorted r ⦄ :=
  runChain_spec _ (·.1) (Work.paramsOf rp) c BlockOK (fun ch σ bx => StepOK (Work.paramsOf rp) c rootOf ch σ bx.1)
    (fun inv chain anc s bx hanc hfit hs hI hQ hPre => by
      obtain ⟨hxh, hsort, hu, hall, hxfit⟩ := hQ
      obtain ⟨hBA, hAC, hroot⟩ := hPre
      exact step inv chain anc (rootOf s) bx.2 s bx.1 hanc hfit (hroot s hs rfl) hxh hsort hs
        hu hall hI hBA hAC hxfit)
    (fun _ _ _ h => ⟨h.1, h.2.1⟩) hE

/-- **Block import along a chain, crypto a parameter.** `import_chain_core` with the block-level step
    `Discharge.import_block_with_spec_inv`: the Rust run of `import_block_with` over `blocks` returns
    jam-lean's `importChainWith P c` through `Lifts`. Hypotheses: those of `import_block_with_spec`
    that do not depend on the block (the instance refinements, `h64`, `ParamsOK`), `0 < E`, `StateInvR`
    and `StateInv` of the starting state, `hanc`, `hlen` (the ancestors stay a slice), `hfit` over every
    header, `BlockOK` for every block and `ChainOK` (at every block, at jam-lean's intermediate state:
    `hBA`, `hAC`, `hroot`). Ancestors are never truncated (`Spec.BlockImport.importChainWith`). -/
theorem import_chain_with_spec {H K E V R I M : Type} (hB : jam_hash.Blake2b256 H)
    (kI : jam_hash.Keccak256 K) (einst : jam_ed25519.EdVerify E) (vinst : jam_safrole.BsVrf V)
    (rinst : jam_safrole.BsRing R) (invI : jam_accumulate.invoke.Invoke I M) (memI : jam_pvm.mem.Mem M)
    (hHB : HashRefines hB.hash256) (rp : jam_work.Params) (ring : R) (c : JAM.Crypto)
    (hE' : EdVerifyRefines einst.ed_verify c) (hR : BsRingRefines rinst ring c) (hV : BsVrfRefines vinst c)
    (Rm : M → PVM.Memory → Prop)
    (hinv : Refines.JamAccumulate.InvokeRefinesInv invI Rm) (hok : Bridge.Pvm.MemOK memI Rm)
    (hK : KeccakRefines kI.keccak256) (h64 : 2 ^ 32 < Usize.max)
    (hP : Refines.JamBlock.ParamsOK (Work.paramsOf rp)) (hE : 0 < (Work.paramsOf rp).epochLen)
    (rootOf : state.State → Std.Array U8 32#usize)
    (blocks : List (jam_codec.Block × Std.Array U8 32#usize)) (inv : I) (chain : JAM.Chain)
    (anc : List jam_codec.Header) (s : state.State)
    (hanc : chain.ancestors = anc.map header) (hs : StateInvR s)
    (hI : Spec.StateInv.StateInv (Work.paramsOf rp) (stateOf s))
    (hlen : anc.length + blocks.length ≤ Usize.max)
    (hfit : ∀ g ∈ anc ++ blocks.map (fun bx => bx.1.header), (header g).encode.length ≤ Usize.max)
    (hblk : ∀ bx ∈ blocks, BlockOK bx)
    (hC : ChainOK (Work.paramsOf rp) c rootOf chain (stateOf s) blocks) :
    importChainR hB kI einst vinst rinst invI memI rp ring rootOf inv anc s blocks ⦃ p =>
      Lifts (fun st : state.State × List jam_block.ImportTrace => (stateOf st.1, st.2.map importTrace)) p.1
        (Spec.BlockImport.importChainWith (Work.paramsOf rp) c chain (stateOf s)
          (blocks.map (fun bx => blockOf bx.1))) ∧
        ∀ st, p.1 = .Ok st → StateInvR st.1 ∧ ∀ tr ∈ st.2, ∀ r ∈ tr.available.val, ReportSorted r ⦄ :=
  import_chain_core hB kI einst vinst rinst invI memI rp ring c
    (fun inv chain ancestors root xh s b hanc hfit hroot hxh hsort hs hu hall hI hBA hAC hxfit =>
      Discharge.import_block_with_spec_inv_tr hB kI einst vinst rinst invI memI hHB rp ring inv c chain
        ancestors hanc root xh s b hfit hroot hxh hsort hs hE' hR hV hu Rm hinv hok hK h64 hP hall hI
        hBA hAC hxfit)
    hE rootOf blocks inv chain anc s hanc hs hI hlen hfit hblk hC

/-- **Block import along a chain, every cryptographic primitive proved** (Ψ_M a parameter):
    `import_chain_core` with `Closed.import_block_spec_pvm_inv`, targeting jam-lean's
    `importChainWith P (cryptoFor srs (ringDomainOf P))`. -/
theorem import_chain_spec_pvm {I M : Type} (invI : jam_accumulate.invoke.Invoke I M)
    (memI : jam_pvm.mem.Mem M) {S : jam_ring.srs.Srs} {srs : JamCrypto.Ring.Srs}
    (hSrs : Refines.JamRing.SrsRepr S srs) (dom : Usize) (h : jam_hash.sha512.Sha512Impl)
    (k : jam_hash.shake.Shake) (rp : jam_work.Params)
    (hd : dom.val = ringDomainOf (Work.paramsOf rp))
    (Rm : M → PVM.Memory → Prop)
    (hinv : Refines.JamAccumulate.InvokeRefinesInv invI Rm) (hok : Bridge.Pvm.MemOK memI Rm)
    (h64 : 2 ^ 32 < Usize.max)
    (hP : Refines.JamBlock.ParamsOK (Work.paramsOf rp)) (hE : 0 < (Work.paramsOf rp).epochLen)
    (rootOf : state.State → Std.Array U8 32#usize)
    (blocks : List (jam_codec.Block × Std.Array U8 32#usize)) (inv : I) (chain : JAM.Chain)
    (anc : List jam_codec.Header) (s : state.State)
    (hanc : chain.ancestors = anc.map header) (hs : StateInvR s)
    (hI : Spec.StateInv.StateInv (Work.paramsOf rp) (stateOf s))
    (hlen : anc.length + blocks.length ≤ Usize.max)
    (hfit : ∀ g ∈ anc ++ blocks.map (fun bx => bx.1.header), (header g).encode.length ≤ Usize.max)
    (hblk : ∀ bx ∈ blocks, BlockOK bx)
    (hC : ChainOK (Work.paramsOf rp) (JAM.cryptoFor srs (ringDomainOf (Work.paramsOf rp))) rootOf chain
      (stateOf s) blocks) :
    importChainR Closed.blakeProved Closed.keccakProved Closed.edProved Closed.vrfProved Closed.ringProved
        invI memI rp ⟨S, dom, h, k⟩ rootOf inv anc s blocks ⦃ p =>
      Lifts (fun st : state.State × List jam_block.ImportTrace => (stateOf st.1, st.2.map importTrace)) p.1
        (Spec.BlockImport.importChainWith (Work.paramsOf rp)
          (JAM.cryptoFor srs (ringDomainOf (Work.paramsOf rp))) chain (stateOf s)
          (blocks.map (fun bx => blockOf bx.1))) ∧
        ∀ st, p.1 = .Ok st → StateInvR st.1 ∧ ∀ tr ∈ st.2, ∀ r ∈ tr.available.val, ReportSorted r ⦄ :=
  import_chain_core _ _ _ _ _ invI memI rp _ _
    (fun inv chain ancestors root xh s b hanc hfit hroot hxh hsort hs hu hall hI hBA hAC hxfit =>
      Closed.import_block_spec_pvm_inv_tr invI memI hSrs dom h k rp inv hd chain ancestors hanc root xh s b
        hfit hroot hxh hsort hs hu Rm hinv hok h64 hP hall hI hBA hAC hxfit)
    hE rootOf blocks inv chain anc s hanc hs hI hlen hfit hblk hC

/-- **Block import along a chain, fully closed (the PVM interpreter).** `import_chain_spec_pvm` with Ψ_M
    the proved PVM interpreter on the page memory. -/
theorem import_chain_spec_interp {S : jam_ring.srs.Srs} {srs : JamCrypto.Ring.Srs}
    (hSrs : Refines.JamRing.SrsRepr S srs) (dom : Usize) (h : jam_hash.sha512.Sha512Impl)
    (k : jam_hash.shake.Shake) (rp : jam_work.Params)
    (hd : dom.val = ringDomainOf (Work.paramsOf rp)) (h64 : 2 ^ 32 < Usize.max)
    (hP : Refines.JamBlock.ParamsOK (Work.paramsOf rp)) (hE : 0 < (Work.paramsOf rp).epochLen)
    (rootOf : state.State → Std.Array U8 32#usize)
    (blocks : List (jam_codec.Block × Std.Array U8 32#usize)) (inv : jam_accumulate.invoke.Interp)
    (chain : JAM.Chain) (anc : List jam_codec.Header) (s : state.State)
    (hanc : chain.ancestors = anc.map header) (hs : StateInvR s)
    (hI : Spec.StateInv.StateInv (Work.paramsOf rp) (stateOf s))
    (hlen : anc.length + blocks.length ≤ Usize.max)
    (hfit : ∀ g ∈ anc ++ blocks.map (fun bx => bx.1.header), (header g).encode.length ≤ Usize.max)
    (hblk : ∀ bx ∈ blocks, BlockOK bx)
    (hC : ChainOK (Work.paramsOf rp) (JAM.cryptoFor srs (ringDomainOf (Work.paramsOf rp))) rootOf chain
      (stateOf s) blocks) :
    importChainR Closed.blakeProved Closed.keccakProved Closed.edProved Closed.vrfProved Closed.ringProved
        jam_accumulate.invoke.Interp.Insts.Jam_accumulateInvokeInvokeMemory
        jam_pvm.memory.Memory.Insts.Jam_pvmMemMem rp ⟨S, dom, h, k⟩ rootOf inv anc s blocks ⦃ p =>
      Lifts (fun st : state.State × List jam_block.ImportTrace => (stateOf st.1, st.2.map importTrace)) p.1
        (Spec.BlockImport.importChainWith (Work.paramsOf rp)
          (JAM.cryptoFor srs (ringDomainOf (Work.paramsOf rp))) chain (stateOf s)
          (blocks.map (fun bx => blockOf bx.1))) ∧
        ∀ st, p.1 = .Ok st → StateInvR st.1 ∧ ∀ tr ∈ st.2, ∀ r ∈ tr.available.val, ReportSorted r ⦄ :=
  import_chain_spec_pvm _ _ hSrs dom h k rp hd Bridge.Pvm.memRel
    (Refines.JamAccumulate.invokeRefinesInv_interp h64) Refines.JamPvm.memory_memOK h64 hP hE rootOf blocks
    inv chain anc s hanc hs hI hlen hfit hblk hC

end Refines.JamBlock.Chain

namespace Refines.JamBlock.Witness

open Refines.JamBlock.Chain

/-- The chain hypotheses at the one-block witness: only the split `[] ++ [(b0, xh0)]` exists, at σ0. -/
theorem witness_chainOK (c : JAM.Crypto) :
    ChainOK JAM.Params.tiny c (fun _ => root0) chain0 (stateOf s0) [(b0, xh0)] := by
  intro pre bx post σ ts hb hr
  match pre, hb with
  | [], hb =>
    simp only [List.nil_append, List.cons.injEq] at hb
    obtain ⟨rfl, -⟩ := hb
    simp only [List.map_nil, Spec.BlockImport.importChainWith_nil, Except.ok.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, -⟩ := hr
    refine ⟨by simpa using witness_hBA c chain0, by simpa using witness_hAC c chain0, ?_⟩
    intro s' _ _; exact witness_hroot
  | _ :: pre', hb =>
    have := congrArg List.length hb
    simp at this

/-- **The chain hypotheses are satisfiable**: `import_chain_with_spec` at the one-block chain
    `[(b0, xh0)]` from s0, with the model instances of `witness_spec` and `rootOf := fun _ => root0`.
    A one-block witness exercises every hypothesis but not the carry-forward between two blocks. -/
theorem import_chain_spec_witness (c : JAM.Crypto) (hc : BsShape c) (h64 : 2 ^ 32 < Usize.max) :
    importChainR blakeInst Refines.JamHistory.keccakInst (modelEd c) (modelVrf c) (modelRing c)
      jam_accumulate.invoke.Interp.Insts.Jam_accumulateInvokeInvokeMemory
      jam_pvm.memory.Memory.Insts.Jam_pvmMemMem rpTiny () (fun _ => root0) () anc0.val s0 [(b0, xh0)] ⦃ p =>
      Lifts (fun st : state.State × List jam_block.ImportTrace => (stateOf st.1, st.2.map importTrace)) p.1
        (Spec.BlockImport.importChainWith JAM.Params.tiny c chain0 (stateOf s0) [blockOf b0]) ∧
        ∀ st, p.1 = .Ok st → StateInvR st.1 ∧ ∀ tr ∈ st.2, ∀ r ∈ tr.available.val, ReportSorted r ⦄ := by
  have hP : Refines.JamBlock.ParamsOK (Work.paramsOf rpTiny) := by
    rw [paramsOf_rpTiny]; exact Refines.JamBlock.paramsOK_tiny
  have hI : Spec.StateInv.StateInv (Work.paramsOf rpTiny) (stateOf s0) := by
    rw [paramsOf_rpTiny]; exact witness_hI
  have hC : ChainOK (Work.paramsOf rpTiny) c (fun _ => root0) chain0 (stateOf s0) [(b0, xh0)] := by
    rw [paramsOf_rpTiny]; exact witness_chainOK c
  have := import_chain_with_spec blakeInst Refines.JamHistory.keccakInst (modelEd c) (modelVrf c)
    (modelRing c) jam_accumulate.invoke.Interp.Insts.Jam_accumulateInvokeInvokeMemory
    jam_pvm.memory.Memory.Insts.Jam_pvmMemMem hashRefines_model rpTiny () c (modelEd_refines c)
    (bsRingRefines_model c hc) (bsVrfRefines_model c hc) Bridge.Pvm.memRel
    (Refines.JamAccumulate.invokeRefinesInv_interp h64) Refines.JamPvm.memory_memOK keccakRefines_model h64
    hP (by rw [paramsOf_rpTiny]; decide) (fun _ => root0) [(b0, xh0)] () chain0 anc0.val s0 witness_hanc
    witness_hs hI (by simp only [anc0, Slice.new_val, List.length_nil, List.length_singleton]; scalar_tac)
    (fun g hg => witness_hfit g (by simpa using hg))
    (fun bx hbx => by
      simp only [List.mem_singleton] at hbx; subst hbx
      exact ⟨witness_hxh, witness_hsort, witness_hu, witness_hall, witness_hxfit⟩)
    hC
  rwa [paramsOf_rpTiny] at this

end Refines.JamBlock.Witness
