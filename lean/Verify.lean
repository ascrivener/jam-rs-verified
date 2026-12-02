import Refines

/-! # Checks for an outside verifier (VERIFY.md)

Run from `lean/` after `lake build`:

    lake env lean Verify.lean

It prints, as Lean elaborated them (not as the source text reads):

1. the headline theorem's full statement;
2. the axioms it depends on (expected: `propext`, `Classical.choice`, `Quot.sound`);
3. the module each right-hand-side definition comes from: `JAM.importBlockWith`, `JAM.cryptoFor`
   and `JAM.ringDomainOf` must come from jam-lean's `JAM.*` modules (the `jam-lean` package that
   `lake-manifest.json` pins), not from this repository;
4. the bridge `Lifts` that relates the Rust result to jam-lean's, and the injectivity theorem that
   shows the bridge does not lose information on the result.

It fails (non-zero exit) if the headline uses any other axiom or if a right-hand-side definition
comes from a module outside jam-lean. CI runs it after the axiom check. -/

open Lean Elab Command

-- 1. The statement.
#check @Refines.JamBlock.Wrapper.import_block_spec_interp

-- 2. The axioms.
#print axioms Refines.JamBlock.Wrapper.import_block_spec_interp

-- 3. Where the right-hand side is defined.
syntax (name := assertFromJamLean) "#assert_from_jam_lean " ident+ : command

@[command_elab assertFromJamLean] def assertFromJamLeanImpl : CommandElab := fun stx => do
  let env ← getEnv
  for id in stx[1].getArgs do
    let n := id.getId
    let some idx := env.getModuleIdxFor? n
      | throwError m!"{n} is not an imported declaration"
    let mod := env.header.moduleNames[idx.toNat]!
    -- jam-lean's model lives under `JAM.` (and its crypto under `JamCrypto.`); this repository's
    -- layers are `Generated`, `Spec`, `Bridge`, `Refines` and `Recomp`.
    unless (`JAM).isPrefixOf mod || (`JamCrypto).isPrefixOf mod do
      throwError m!"{n} is defined in {mod}, which is not a jam-lean module"
    logInfo m!"{n} is defined in jam-lean module {mod}"

#assert_from_jam_lean JAM.importBlockWith JAM.cryptoFor JAM.ringDomainOf

-- The headline's axioms, checked rather than only printed.
#eval show CommandElabM Unit from do
  let axs ← liftCoreM <| collectAxioms ``Refines.JamBlock.Wrapper.import_block_spec_interp
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let extra := axs.toList.filter (· ∉ allowed)
  unless extra.isEmpty do throwError m!"the headline depends on disallowed axioms {extra}"

-- 4. The bridge, and that it determines the Rust result.
#print Bridge.Block.Lifts
#check @Refines.JamBlock.TraceSorted.import_block_lift_injective
