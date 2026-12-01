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
intermediate state: `BlockAccOK`, `AcctCap`, the disputes sets' room (`DisputesCapJ`) and the root's
correctness. What stays per block on the block alone: `hxh`, `BlockSorted`, the size bounds and
`GuaranteeOk`. -/

open Aeneas Aeneas.Std Result jam_block Bridge Bridge.Block Spec.BlockImportClosed

namespace Refines.JamBlock.Chain

/-- The Rust import over a list of blocks: block `i` is imported with the headers retained so far
    (`anc`, grown by each imported header), the prior state root `rootOf s` of the current Rust state,
    and its paired extrinsic hash; `inv` is threaded; the first `Err` ends the run. A list of ancestors
    longer than `Usize.max` (not a slice) fails. -/
def importChainR {H K E V R I M : Type} (hB : jam_hash.Blake2b256 H) (kI : jam_hash.Keccak256 K)
    (eI : jam_ed25519.EdVerify E) (vI : jam_safrole.BsVrf V) (rI : jam_safrole.BsRing R)
    (invI : jam_accumulate.invoke.Invoke I M) (memI : jam_pvm.mem.Mem M) (rp : jam_work.Params)
    (ring : R) (rootOf : state.State → Std.Array U8 32#usize) :
    I → List jam_codec.Header → state.State → List (jam_codec.Block × Std.Array U8 32#usize) →
    Result (core.result.Result (state.State × List jam_block.ImportTrace) import.BlockError × I)
  | inv, _, s, [] => ok (.Ok (s, []), inv)
  | inv, anc, s, (b, xh) :: bs =>
    if h : anc.length ≤ Usize.max then
      Std.bind (import.import_block_with hB kI eI vI rI invI memI rp ring inv (Slice.from anc h) (rootOf s) xh s b)
        fun p => match p.1 with
          | .Err e => ok (.Err e, p.2)
          | .Ok st =>
            Std.bind (importChainR hB kI eI vI rI invI memI rp ring rootOf p.2 (anc ++ [b.header]) st.1 bs)
              fun q => ok (match q.1 with
                | .Ok r => .Ok (r.1, st.2 :: r.2)
                | .Err e => .Err e, q.2)
    else fail .panic

/-- Room in ψ for one block's insertions, on jam-lean's ψ: `Bridge.StateCap` stated on the sets' sizes
    (`stateCap_of` converts under `StateInvR`). -/
def DisputesCapJ (d : JAM.DisputesState) : Prop :=
  d.good.size + 16 ≤ Usize.max ∧ d.bad.size + 16 ≤ Usize.max ∧ d.wonky.size + 16 ≤ Usize.max ∧
    d.offenders.size + 32 ≤ Usize.max

theorem stateCap_of {s : state.State} (hs : StateInvR s) (h : DisputesCapJ (stateOf s).disputes) :
    Bridge.StateCap s.disputes := by
  obtain ⟨h1, h2, h3, h4⟩ := hs.disputes
  simp only [DisputesCapJ, stateOf, disputesState,
    Bridge.JamCollections.sortedSet_size _ _ h1, Bridge.JamCollections.sortedSet_size _ _ h2,
    Bridge.JamCollections.sortedSet_size _ _ h3, Bridge.JamCollections.sortedSet_size _ _ h4] at h
  exact h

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
    BlockSorted b → StateInvR s → Bridge.StateCap s.disputes →
    (header b.header).encodeUnsigned.length + 300 ≤ Usize.max →
    (∀ g ∈ b.extrinsic.guarantees.val, Refines.JamReports.GuaranteeOk g) →
    Spec.StateInv.StateInv (Work.paramsOf rp) (stateOf s) →
    Discharge.BlockAccOK (Work.paramsOf rp) c chain (stateOf s) (blockOf b) →
    Discharge.AcctCap (Work.paramsOf rp) c chain (stateOf s) (blockOf b) →
    (blockOf b).extrinsic.encode.length ≤ Usize.max →
    import.import_block_with hB kI eI vI rI invI memI rp ring inv ancestors root xh s b ⦃ p =>
      Lifts (fun st : state.State × jam_block.ImportTrace => (stateOf st.1, importTrace st.2)) p.1
        (JAM.importBlockWith (Work.paramsOf rp) c chain (stateOf s) (blockOf b)) ∧
      ∀ st, p.1 = .Ok st → StateInvR st.1 ⦄

/-- The per-block hypotheses that depend on the block only, in order: `hxh` (the paired hash is the
    extrinsic's hash), `hsort` (`BlockSorted`), `hu` (the unsigned header's encoding fits),
    `hall` (`GuaranteeOk` for every guarantee) and `hxfit` (the extrinsic's encoding fits). -/
def BlockOK (bx : jam_codec.Block × Std.Array U8 32#usize) : Prop :=
  hashList bx.2 = (blockOf bx.1).extrinsic.hash ∧ BlockSorted bx.1 ∧
    (header bx.1.header).encodeUnsigned.length + 300 ≤ Usize.max ∧
    (∀ g ∈ bx.1.extrinsic.guarantees.val, Refines.JamReports.GuaranteeOk g) ∧
    (blockOf bx.1).extrinsic.encode.length ≤ Usize.max

/-- The per-block hypotheses at jam-lean's intermediate state `σ` with retained headers `ch`, in order:
    `hBA` (`Discharge.BlockAccOK`), `hAC` (`Discharge.AcctCap`, the trusted row (A′)), `hcap`
    (`DisputesCapJ`, room in ψ; a physical-capacity row) and `hroot` (the caller's `rootOf` is the
    state root `σ.root` at every Rust state bridging to `σ`). -/
def StepOK (P : JAM.Params) (c : JAM.Crypto) (rootOf : state.State → Std.Array U8 32#usize)
    (ch : JAM.Chain) (σ : JAM.State) (b : jam_codec.Block) : Prop :=
  Discharge.BlockAccOK P c ch σ (blockOf b) ∧ Discharge.AcctCap P c ch σ (blockOf b) ∧
    DisputesCapJ σ.disputes ∧ (∀ s', StateInvR s' → stateOf s' = σ → hashList (rootOf s') = σ.root)

/-- The chain-level hypotheses at every block: for each split `blocks = pre ++ bx :: post` such that
    jam-lean accepts `pre`, `StepOK` holds at the state and retained headers `pre` leads to, i.e.
    `hBA`, `hAC`, `hcap` (`DisputesCapJ`) and `hroot` at block `bx`. -/
def ChainOK (P : JAM.Params) (c : JAM.Crypto) (rootOf : state.State → Std.Array U8 32#usize)
    (chain : JAM.Chain) (σ : JAM.State) (blocks : List (jam_codec.Block × Std.Array U8 32#usize)) : Prop :=
  ∀ pre bx post σ' ts, blocks = pre ++ bx :: post →
    Spec.BlockImport.importChainWith P c chain σ (pre.map (fun bx => blockOf bx.1)) = .ok (σ', ts) →
    StepOK P c rootOf ⟨chain.ancestors ++ pre.map (fun bx => header bx.1.header)⟩ σ' bx.1

theorem chainOK_head {P c rootOf chain σ} {bx : jam_codec.Block × Std.Array U8 32#usize} {bs}
    (h : ChainOK P c rootOf chain σ (bx :: bs)) : StepOK P c rootOf chain σ bx.1 := by
  have := h [] bx bs σ [] rfl rfl
  simpa using this

theorem chainOK_tail {P c rootOf chain σ σ' t} {bx : jam_codec.Block × Std.Array U8 32#usize} {bs}
    (h : ChainOK P c rootOf chain σ (bx :: bs))
    (hi : JAM.importBlockWith P c chain σ (blockOf bx.1) = .ok (σ', t)) :
    ChainOK P c rootOf ⟨chain.ancestors ++ [header bx.1.header]⟩ σ' bs := by
  intro pre by' post σ'' ts hb hr
  have := h (bx :: pre) by' post σ'' (t :: ts) (by simp [hb])
    (by rw [List.map_cons, Spec.BlockImport.importChainWith_cons_ok _ hi]
        show Except.map _ (Spec.BlockImport.importChainWith P c ⟨chain.ancestors ++ [header bx.1.header]⟩ σ' _) = _
        rw [hr]; rfl)
  simpa using this

/-- **The chain refinement, from any block-level step theorem.** If `step` gives the block-level
    refinement with `StateInvR` of the posterior (`StepSpec`), the Rust chain run returns jam-lean's
    `importChainWith` through `Lifts`, from a Rust state with `StateInvR` and `StateInv`, under `0 < E`,
    the per-block hypotheses on the blocks (`BlockOK`, `hfit`, `hlen`) and at jam-lean's intermediate
    states (`ChainOK`). -/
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
            (blocks.map (fun bx => blockOf bx.1))) ⦄
  | [], inv, chain, anc, s, _, _, _, _, _, _, _ => by
    simp only [importChainR, WP.spec_ok, List.map_nil, Spec.BlockImport.importChainWith_nil]; rfl
  | (b, xh) :: bs, inv, chain, anc, s, hanc, hs, hI, hlen, hfit, hblk, hC => by
    have hl : anc.length ≤ Usize.max := by simp at hlen; omega
    obtain ⟨hBA, hAC, hcap, hroot⟩ := chainOK_head hC
    obtain ⟨hxh, hsort, hu, hall, hxfit⟩ := hblk (b, xh) (by simp)
    rw [importChainR, dite_eq_left_of_eq_true (eq_true hl)]
    refine WP.spec_bind (step inv chain (Slice.from anc hl) (rootOf s) xh s b
      (by rw [Slice.from_val]; exact hanc)
      (fun g hg => hfit g (by rw [Slice.from_val] at hg; simp at hg ⊢; tauto)) (hroot s hs rfl) hxh hsort hs
      (stateCap_of hs hcap) hu hall hI hBA hAC hxfit) ?_
    rintro ⟨r, inv'⟩ ⟨hL, hR⟩
    cases r with
    | Err e =>
      rw [WP.spec_ok]
      obtain ⟨y, hy, he⟩ := hL
      exact ⟨y, hy, by rw [List.map_cons, Spec.BlockImport.importChainWith_cons_error _ he]⟩
    | Ok st =>
      have hL : JAM.importBlockWith _ c chain (stateOf s) (blockOf b) = .ok (stateOf st.1, importTrace st.2) := hL
      have hs' := hR st rfl
      have hI' := Discharge.stateInv_preserved_of hE hL hI hBA hAC
      refine WP.spec_bind (import_chain_core hB kI eI vI rI invI memI rp ring c step hE rootOf bs inv'
        ⟨chain.ancestors ++ [header b.header]⟩ (anc ++ [b.header]) st.1 (by simp [hanc]) hs' hI'
        (by simp at hlen ⊢; omega)
        (fun g hg => hfit g (by simp at hg ⊢; tauto))
        (fun bx hbx => hblk bx (by simp [hbx]))
        (chainOK_tail (bx := (b, xh)) hC hL)) ?_
      rintro ⟨r', inv''⟩ hL'
      rw [WP.spec_ok, List.map_cons, Spec.BlockImport.importChainWith_cons_ok _ hL]
      cases r' with
      | Ok r =>
        have : _ = _ := hL'
        simp only [Lifts]; rw [show (blockOf b).header = header b.header from rfl, this]; rfl
      | Err e =>
        obtain ⟨y, hy, he⟩ := hL'
        refine ⟨y, hy, ?_⟩
        rw [show (blockOf b).header = header b.header from rfl, he]; rfl

end Refines.JamBlock.Chain
