# Working on jam-rs-verified

Provably correct Rust components of a JAM node, proved equal to jam-lean's Lean model of the Gray
Paper v0.8.1 via Aeneas. Started 2026-11-28 (Adam). A scoping report and a first codec pilot are on
jam-lean's branch `claude/rust-pilot` (`rust-pilot/REPORT.md`, `rust-pilot/jam-codec`).

## Layout (planned)
- `crates/`: Cargo workspace mirroring jam-lean's modules (`jam-codec`, `jam-trie`, …), plus a
  `jam-vectors` test crate over the davxy test vectors pinned as in jam-lean.
- `lean/`: Lean project on Aeneas's toolchain. It requires jam-lean at a pinned commit and Aeneas
  at a pinned nightly.
  - `Generated/<Crate>/`: Aeneas output. Committed, never hand-edited.
  - `Spec/<Crate>.lean`: characterisation lemmas about jam-lean's functions (e.g. `fixed_succ`).
  - `Bridge/`: lemmas relating Aeneas types to jam-lean's (U8 ↔ UInt8, Vec ↔ List, U64 ↔ Nat).
  - `Refines/<Crate>.lean`: theorems that each Rust function's translation equals jam-lean's
    definition.
- `tools/aeneas-pin`: the Aeneas nightly sha, the Charon sha and the rustc nightly, in one file.
- `scripts/extract.sh`: runs Charon then Aeneas. CI fails if regenerated `lean/Generated` differs
  from what is committed.

## Rules (Adam, 2026-11-28)
- **Source.** The Rust is written from the Gray Paper v0.8.1 and jam-lean's model. Do not copy or
  consult other JAM implementations. Keep this repository completely separate from Adam's Go node
  (jamzilla): no code or design flows between them.
- **Axioms.** Every refinement theorem must pass `#print axioms` with only `propext`,
  `Classical.choice` and `Quot.sound`. The Rust must not use the standard-library items Aeneas
  models by axioms. `partial_fixpoint` in generated code is allowed. It gives partial correctness
  only, so termination or `ok` results are proved where a theorem claims them. No `sorry` on main.
  Aeneas's own library internals (its axioms, `native_decide`, meta code) are trusted as tooling
  and must not appear in our theorems' axiom lists.
- **Spec layer** (Adam, 2026-11-28). Refinement proofs use jam-lean only through characterisation
  lemmas in `lean/Spec/`, stated and proved once; they never unfold jam-lean's definitions. A jam-lean
  refactor then means re-proving only the `Spec` lemmas.
- **Bridges are part of the claim** (Adam, 2026-11-28). A bridge function (in `lean/Bridge/`) maps
  an Aeneas type to a jam-lean type so a theorem can state equality. Every bridge function must be:
  - **logic-free**: a field-by-field or constructor-by-constructor translation, with nothing computed;
  - **lossless**: it never clamps, truncates, sorts, deduplicates or reduces modulo anything. Bounds that
    jam-lean enforces (e.g. register ≤ 12) are proved about the Rust result as part of the theorem, not
    applied inside the bridge;
  - **proved injective**: a lemma `Bridge.<name>_injective` (or a left inverse) for each bridge function,
    checked by AxiomCheck like any theorem.
  One exception: a bridge to a jam-lean set or map may read through `ofList` (which forgets order and
  duplicates) only for Rust values that carry the strictly-ascending invariant, with injectivity proved
  under that invariant and the invariant established by the type's checked constructor (or decoder).
  A bridge that can't meet these is escalated to the parent before use.
- **Hypotheses must be honest** (Adam, 2026-11-28). Every hypothesis of a refinement theorem is:
  - listed in README's preconditions table, with how it is (or will be) discharged;
  - **shown satisfiable**: for a hypothesis about a parameter (a hash, crypto, a trait instance), a
    witness instance plus a corollary applying the theorem to it (e.g. `shuffle_hash_model`), so the
    theorem is visibly non-vacuous;
  - no stronger than needed; a hypothesis added only to get a proof through is flagged to the parent.
- **Audits before claims.** An independent adversarial audit of theorem statements, bridges and
  hypotheses runs before any public claim, and periodically as components land. Audit findings take
  priority over new components.
- **Crypto stays a parameter.** Rust code takes cryptography through a trait. Theorems target
  jam-lean's parametric core `JAM.importBlockWith c`, or the component functions it is built from.
- **Pins.** jam-lean and Aeneas are pinned. Aeneas, Charon and Lean bumps go together in one PR;
  jam-lean pin bumps get their own PRs.
- **Trusted base.** It is stated in README.md and kept accurate: rustc/LLVM, Charon, Aeneas and its
  standard-library models.
- **Git.** Never push to `main`. Use PRs, squash-merged once CI is green. Commit messages end with
  a `Co-Authored-By:` trailer for Claude and a `Claude-Session:` link. PR bodies end with
  "🤖 Generated with [Claude Code](https://claude.com/claude-code)". Don't name the model in commits
  or PRs.
- **Tools.** `.claude/settings.json` allows the Rust/Aeneas toolchain commands. Adam approved
  running Charon and Aeneas, including the prebuilt Aeneas release, on 2026-11-28.

## Decision rules for agents
As in jam-lean: decide implementation details yourself. Escalate to Adam anything that changes what
a theorem claims or assumes, anything outward-facing or irreversible, and any new line of work.
