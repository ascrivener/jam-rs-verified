import Refines

/-! The axiom check (CLAUDE.md, "Axioms"): every theorem declared in a `Refines.*` module may depend
only on `propext`, `Classical.choice` and `Quot.sound`. In particular no `sorryAx`, no
`Lean.ofReduceBool` (`native_decide`) and none of Aeneas's library axioms.

Run with `lake env lean AxiomCheck.lean` after `lake build`; it fails (non-zero exit) on a
disallowed axiom, or if it finds no theorems at all. -/

open Lean Elab Command

syntax (name := assertRefinesAxioms) "#assert_refines_axioms" : command

@[command_elab assertRefinesAxioms] def assertRefinesAxiomsImpl : CommandElab := fun _ => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  for entry in env.constants.toList do
    let decl := entry.1
    let info := entry.2
    let some idx := env.getModuleIdxFor? decl | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless (`Refines).isPrefixOf mod do continue
    unless info matches .thmInfo _ do continue
    if decl.isInternal || !(`Refines).isPrefixOf decl then continue
    checked := checked + 1
    let axs ← liftCoreM <| collectAxioms decl
    let extra := axs.toList.filter (· ∉ allowed)
    if extra.isEmpty then
      logInfo m!"ok {decl}: {axs.toList}"
    else
      logError m!"{decl} depends on disallowed axioms {extra}"
  if checked == 0 then logError "no theorems found in Refines.*"
  else logInfo m!"{checked} theorems checked"

#assert_refines_axioms
