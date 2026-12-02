# Announcement (draft for Adam to post)

**Status: draft.** Adam posts it himself. It comes from the pre-announcement audit
(`docs/audits/2026-12-01-pre-announcement.md`, proposed paragraph), updated for the README fixes that
followed it. The commit (`a640338`) and the CI run are filled in; main's CI, including the axiom check, passed on it (2026-12-02).

---

jam-rs-verified (https://github.com/ascrivener/jam-rs-verified, commit `a640338`; the proofs were audited at `a30593b`) is a Rust implementation of
JAM block import with a machine-checked Lean 4 proof that its `import_block` function computes exactly
what jam-lean, a Lean model of Gray Paper v0.8.1 (commit `8a129dc`), computes with `importBlockWith`.
The proof is about the Rust as translated to Lean by Charon and Aeneas. The cryptography is not
assumed: Blake2b, Keccak, SHA-512, Ed25519 (ZIP-215) and the Bandersnatch Thin and ring VRFs are this
repository's own Rust, proved equal to jam-lean's Lean implementations, and the PVM is a proved
interpreter. On a 64-bit target, for protocol parameters meeting nine stated bounds (the full, tiny and
fuzz sets do), for any starting state that satisfies the stated chain invariant, and for any block the
Rust decoder returns, with ancestors meeting the stated conditions, the function returns without panicking, with the same post-state and trace, or
the same error, as jam-lean. This holds under further per-block assumptions: accumulation's gas limit
below 2^63, and each service's accumulation gas statistic below 2^64, the paper's own type for it (a
privileged `bless` can break it: there the Rust wraps the statistic and jam-lean does not, and the
paper's state cannot be serialised), room in the service-id space
and account dictionaries, and sizes that fit a 64-bit word. Every theorem uses only Lean's three
standard axioms. We trust rustc and LLVM, Charon, Aeneas and its models of `Vec` and slices (which do
not model running out of memory or stack), and the Lean kernel; that jam-lean models the paper
faithfully, including its readings of the ring-VRF draft, the ring size and Ed25519; and that the SRS file, which CI checks byte for
byte against the Bandersnatch VRF library ark-vrf's published copy, is the Zcash powers-of-τ ceremony's
output. We have not proved that a real genesis or loaded state satisfies the invariant (each
block jam-lean accepts preserves it, given the per-block assumptions), nor anything about
cryptographic security, and accepted blocks under the real cryptography are tested, not proved: the
compiled Rust reproduces all 1000 blocks of the v0.8.1 trace vectors. A variant runs the PVM through a
proved ARM64 recompiler; it also trusts an ARM64 model (our fork of LNSym), the CPU's conformance to it, and a contract for the small
unverified runtime that maps and calls the generated code and the OS calls it makes (README, "The recompiler adds to the trusted base").
The theorem is `Refines.JamBlock.Wrapper.import_block_spec_interp` (`lean/Refines/JamBlock/Wrapper.lean`); its hypotheses are listed in
the README under "Preconditions to discharge" (jam-block rows); CI, including the axiom check, is green at that commit: https://github.com/ascrivener/jam-rs-verified/actions/runs/46774790388.
To check it yourself (about 15 minutes from a fresh clone): https://github.com/ascrivener/jam-rs-verified/blob/main/VERIFY.md.

---

## Notes for whoever posts it

- **Where each sentence comes from.** The block statement is
  `Refines.JamBlock.Wrapper.import_block_spec_interp`; "any block the Rust decoder returns" is
  `Refines.JamBlock.Decoded.import_block_spec_decoded`; the ARM64 variant is
  `Recomp.Arm64.import_block_wrapper_spec`. README row "block import" lists the 14 hypotheses, each with
  a preconditions row.
- **"The stated chain invariant"** is `StateInv` and `StateInvR` (`hI`, `hs`), stated as assumptions on
  the start state (Adam, 2026-12-01). Do not shorten the next sentence away: the per-block assumptions
  (`BlockAccOK`, `AcctCap`, the size bounds) are hypotheses too, and the gas one depends on the state.
- **Preservation.** `StateInvR` is in the block theorem's postcondition; `StateInv` is kept by
  `stateInv_preserved_of`, given `0 < E` and the block's `BlockAccOK`, and the chain theorems carry both.
- **The paper link.** jam-lean's audit of block import against the paper does not cover the PVM
  instruction semantics or the cryptography; do not cite it as covering the whole model.
- **Parameter sets.** At full parameters the target is jam-lean's closed model with `JAM.crypto srs`
  (`cryptoFor_full`); at tiny and fuzz the ring domain is 512, matching the test vectors. The ring domain
  (`JAM.ringDomainOf`, a reading jam-lean records: the paper does not fix the ring size) and the chain
  fold (`JAM.importChainWith`) are jam-lean's definitions; the statements use no spec-side definition of
  this repository's. The pinned jam-lean's `Params.fuzz` has jam-fuzzing PR 225's gas values.
- **Testing, not proof.** The 1000-block trace run replays the v0.8.1 traces pinned at `af66762`; CI runs it on every
  push and pull request (job "v0.8.1 traces through import_block", since #226).
