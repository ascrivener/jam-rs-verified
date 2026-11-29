## What this changes

<!-- Crates, functions, GP equations. -->

## Claims

<!-- For each new or changed theorem, in plain words:
     - what it proves (the Rust function returns ok and equals jam-lean's X)
     - its hypotheses (each one in the README preconditions table? satisfiability witness?)
     - the bridges it uses (each logic-free, lossless, with a `_injective` lemma?)
     - what it does NOT prove -->

## Checks

- [ ] Theorem statements reviewed by the parent before major proof effort
- [ ] `#print axioms` (AxiomCheck): only propext / Classical.choice / Quot.sound
- [ ] Difftest and vectors cover the new functions, including each rejection path on its own
- [ ] README claims name their theorems; preconditions table updated
- [ ] Read notifications / merge queue before merging

## Disclosure

None.
