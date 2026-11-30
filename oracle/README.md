# The crypto oracle

jam-lean's own crypto (`JamCrypto`), natively compiled, checked against the compiled Rust.

`crates/jam-difftest` writes case lines with the Rust's results (with the crates' test SHA-512);
`oracle` recomputes each with jam-lean's reference function (with jam-lean's SHA-512) and reports
any disagreement. Unlike the differential test in `lean/` (the Rust against its Aeneas
translation, run interpreted), this checks the Rust against the model directly and runs in
seconds, so it covers far more cases, and later the ring VRF, whose pairings are too slow for the
interpreted test. It is a test, not a proof: the theorems are in `lean/Refines/`.

Tags checked (`Oracle.lean`): `bs_h2c` (`Thin.hashToCurve … .vectors`), `bs_verify`
(`Thin.verify … .vectors`), `bs_output` (`Thin.vrfOutput`). Other lines are skipped.

```sh
cd oracle && lake build && cd ..
DIFFTEST_SCALE=oracle DIFFTEST_TAGS=bs_h2c,bs_verify,bs_output \
  cargo run --release -p jam-difftest > /tmp/cases.txt
oracle/.lake/build/bin/oracle /tmp/cases.txt
```

`oracle/lakefile.lean` pins jam-lean at the same commit as `lean/lakefile.lean`; CI (job
`oracle` in `.github/workflows/ci.yml`) checks that they agree, then runs the above. jam-lean has
no Mathlib dependency, so the package builds in about a minute.
