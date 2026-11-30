# Block-import assembly: statement draft (for review; no proof work started)

Owner: the block-import child. Reviewers: the parent and the core child (StateInv).

## 0. Rust surface (jam-block)

```rust
pub struct State { /* one field per field of jam-lean's JAM.State, same order, Rust types already bridged per crate */ }
pub fn import_block<E: EdVerify, V: BsVrf, R: BsRing, B: Blake2b256, K: Keccak256,
                    I: Invoke<M>, M: Mem>(
    params: &Params, ring: &R, inv: &I, chain: &Chain, s: &State, b: &Block,
) -> Result<(State, ImportTrace), BlockError>
```

- `Bridge.Block.stateOf : State → JAM.State`: field by field, calling each component crate's
  existing bridge. It is logic-free and lossless. `Bridge.Block.stateOf_injective` holds under
  `StateInvR`, using only the sorted-map/set conjuncts that the component bridges already need (no
  new length conjuncts, as the core child expects; I will report one if it turns up).
- `Bridge.Block.chainOf`, `blockOf`, `traceOf`, `blockErrorOf` are logic-free and injective.
  `blockOf` and `traceOf` reuse jam-block's existing bridges.

## 1. `Refines.JamBlock.import_block_with_spec` (parametric in crypto `c`)

```lean
structure CryptoRefines (c : JAM.Crypto) (E V R) (ring : R) : Prop where
  ed   : ∀ k m s, E.ed_verify k m s = ok (c.edVerify k m s)        -- via the existing slice bridges
  vrf  : bs_verify ↔ c.bsVerify,  bs_output ↔ c.bsOut
  ring : ring_root ↔ c.bsRingRoot, ring_verify ↔ c.bsRingVerify, ring_output ↔ c.bsRingOut

def ParamsOK (p : JAM.Params) : Prop :=
  p.maxReports * p.coreCount * (p.epochLength + 1) < 2^32   -- I·C·(E+1) (accDigestsFit_of)
  ∧ p.gasTotal < 2^32                                        -- G_T (AccGasBound's max)
  ∧ p.maxBlockTickets < 2^32
theorem paramsOK_full : ParamsOK JAM.Params.full
theorem paramsOK_tiny : ParamsOK JAM.Params.tiny

/-- The per-block assumptions about the values that accumulation actually sees, stated over the
    prefix run `throughGuarantees` (its `pre` carries η′₀ = `pre.saf'.eta[0]` and 𝐑 = `pre.avail`).
    Same form as the core child's `balanceBound_preserved` hypothesis (claude/chain-inv-2,
    Spec/StateInv/Block.lean), so the R3 corollary composes without glue. `accPreOf σ pre` is
    afterGuarantees' accPre. -/
def BlockAccOK params c chain σ B : Prop :=
  ∀ pre, Spec.Block.throughGuarantees params c chain σ B = .ok pre →
    Stf.AccGasBound params (accPreOf σ pre) B.header.slot pre.avail     -- approved by Adam (per-block state assumption)
    ∧ Spec.Acc.BlockRoom params (accPreOf σ pre) B.header.slot pre.avail -- #162's accumulate_total_le hypothesis
    ∧ PreimageCap …                                                      -- option B (Q1 R-a), per run

theorem import_block_with_spec
    (hc : CryptoRefines c E V R ring) (hB : HashRefines B.blake2b) (hK : KeccakRefines K.keccak)
    (hinv : InvokeRefinesInv inv Rt) (hok : MemOK mem Rt)            -- as in accumulate_spec
    (hp : ParamsOK params) (hpar : paramsOfR rp = params)
    (hs : StateInv params (stateOf s)) (hsR : StateInvR s)          -- core child's; StateInvR's source listed in README
    (hblk : BlockAccOK params c (chainOf ch) (stateOf s) (blockOf b)) :
    ∃ r, import_block rp ring inv ch s b = ok r ∧
      r.map stateOf traceOf |>.mapError blockErrorOf
        = JAM.importBlockWith params c (chainOf ch) (stateOf s) (blockOf b)
      ∧ ∀ s' t, r = .ok (s', t) → StateInvR s'
```

`BlockAccOK` quantifies over the prefix run's actual result, so it constrains only this block's
values (parent's decision on balEq). (It replaces the earlier `ReachesAcc` phrasing, with the same content.)

Satisfiability witnesses: the genesis state with an empty block (`stateInv_genesis` from the core
child, plus `BlockAccOK` of the empty block, since R = [] and g = G_T under ParamsOK), at `Params.tiny`.

## 2. Closed `Refines.JamBlock.import_block_spec`

```lean
theorem import_block_spec (srs : JamCrypto.Ring.Srs) (hsrs : ringOf srs = ringR) … (hs) (hblk) :
    … import_block<Zip215, ThinVrf, RingVrf, Blake2bImpl, KeccakImpl, RecompInvoke, PageMem> rp ringR …
      = JAM.importBlock srs params (chainOf ch) (stateOf s) (blockOf b)
```

It instantiates every crypto parameter with a proved instance:

- Zip215 Ed25519 with the proved SHA-512 (#139);
- the crypto child's Thin VRF and Ring VRF instances (the hash-free versions, after trait
  unification);
- jam-hash's Blake2b and Keccak;
- Ψ_M = the arm64 recompiler (`invokeRefinesInv_recomp_arm64`);
- the page memory.

It follows from §1, the instances' `*_refines` theorems and `JAM.importBlock_eq`. The remaining
trust items are:

- **the shipped SRS** (README preconditions row, crypto audit n3);
- the schemes' cryptographic soundness (not proved).

### 2b. `Refines.JamBlock.import_block_spec_interp` (parent, 2026-11-30)

This is the same closed statement, but with Ψ_M given by jam-pvm's interpreter
(`invoke.Interp.Insts.Jam_accumulateInvokeInvokeMemory`) instead of the recompiler. Its contract,
`Refines.JamAccumulate.invokeRefinesInv_interp` (built on `psi_m_spec_inv`), is the same
`InvokeRefinesInv … memRel` that §1 consumes, and its only hypothesis is h64, which §1 already carries.
So it is a second instantiation of §1, at about the cost of §2's own instantiation.

It drops these trust items relative to §2:
- LNSym (the arm64 ISA semantics);
- the recompiler's native-call assumption (NativeCall′, H6);
- the binary-level proof of `jam-recomp-native`.

Remaining trust: the shipped SRS and the schemes' soundness, as in §2. It gets its own README row.

## 3. Refined `Spec.BlockBalance.importBlockWith_balEq`

It names η′₀ and 𝐑 via the `throughGuarantees` prefix run, so #162's `accumulate_total_le` needs `BlockRoom` only at those values.

## 4. Audit n5: the Rust assembly feeds `throughGuarantees_stages` exactly its inputs

- Assurances reads ρ†, the prior κ and |κ′|.
- Guarantees reads σ.accounts, and reads `known` from the pre-disputes σ.avail.
- Safrole's entropy is `c.bsOut H_V`, taken before the seal check.

`import_block_with_spec`'s proof goes through `throughGuarantees_stages`, so a mismatch fails the proof.

## 5. Audit M2: π′_S and π′_C fit

- **Accumulation fields:** `stats_TG_le` with `accDigestsFit_of`, under `AccGasBound` and `ParamsOK`.
- **Refinement, imports, extrinsics, exports:** the safrole/serialize child's `Spec.Reports.LoadOK` /
  `guarantees_ok_load`.
- **π′_C:** `Refines.JamStatistics.coreStats_fits_bridged`, with `av.length ≤ coreCount` from S1 and
  `assurances_ok_length`.
- **New preconditions row, "GP gap A78":** π_S has no width bound in GP v0.8.1 (findings F9). The
  per-block bound comes from `BlockAccOK` and LoadOK, and is not an invariant. I will rewrite
  README:147's π′_S wording.

## 6. StatsBound / README

Extend `Spec.BlockStats.StatsBound` to the per-block π′_C/π′_S obligations above, and add a README
row for each.

## Open questions (need decisions)

- **Q1. Physical capacity and AcctCap.** These are `accumulate_spec`'s `hseq`/`hcap` capacity
  conjuncts and the `RoundOK` (1), (2), (4)–(6) items: vectors fitting `usize`, and the provisions
  room. They are not implied by StateInv as drafted (S1–S6). The options are:
  - (a) the core child adds them to StateInv;
  - (b) a separate per-block `PhysCap` hypothesis, with its own README row;
  - (c) a 64-bit argument (counts are bounded by block limits ≪ 2^64), proved once.

  I recommend (c) where block limits bound the count, and (b) for the rest. The AcctCap row stays a
  trusted crypto row (FootprintInv, Adam's final decision on A79).
- **Q2.** `AccFits` (supply < 2^64) is discharged by #162 from `BalanceBound`, which belongs in
  StateInv (Adam's D2 economic assumption). Core child: please confirm S1–S6 includes `BalanceBound`.
- **Q3.** `hrep` (every available report is `ReportSorted`) needs RhoInv, which the core child holds.
  Please confirm it is exported as a projection lemma.
