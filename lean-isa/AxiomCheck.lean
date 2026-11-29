import RecompArm64
import BinarySpike

/-! The axiom check (CLAUDE.md, "Axioms").

The ISA package's copy of `lean/AxiomCheck.lean`.

1. **Coverage.** Every `.lean` file under `RecompArm64/` must be loaded, i.e. imported (directly or
   not) by `RecompArm64.lean`. A file missing from the import graph would otherwise escape the check.
2. **Axioms.** Every theorem declared in those modules may depend only on `propext`,
   `Classical.choice` and `Quot.sound`. In particular no `sorryAx`, no `Lean.ofReduceBool` (the
   axiom behind kernel-skipping evaluation) and none of Aeneas's library axioms. LNSym's own lemmas that
   use `bv_decide` depend on `Lean.ofReduceBool`, so using one is caught here.

Run with `lake env lean AxiomCheck.lean` from `lean-isa/` after `lake build`; it fails (non-zero exit)
on a missing module, a disallowed axiom, or if it finds no theorems at all. -/

open Lean Elab Command

/-- The module names of the `.lean` files under directory `dir` (e.g. `Refines/A/B.lean` ↦
    `Refines.A.B`). -/
partial def leanModulesUnder (dir : System.FilePath) : IO (Array Name) := do
  let mut out := #[]
  for entry in ← dir.readDir do
    if ← entry.path.isDir then
      out := out ++ (← leanModulesUnder entry.path)
    else if entry.path.extension == some "lean" then
      let comps := (entry.path.withExtension "").components.filter (· ≠ ".")
      out := out.push (comps.foldl Name.str Name.anonymous)
  return out

/-- The layers whose modules are checked. -/
def checkedLayers : List Name := [`RecompArm64, `BinarySpike]

syntax (name := assertRefinesAxioms) "#assert_refines_axioms" : command

@[command_elab assertRefinesAxioms] def assertRefinesAxiomsImpl : CommandElab := fun _ => do
  let env ← getEnv
  -- 1. Coverage.
  let loaded := env.header.moduleNames
  for layer in checkedLayers do
    for m in ← leanModulesUnder (System.FilePath.mk layer.toString) do
      unless loaded.contains m do
        logError m!"module {m} is not imported by {layer}.lean, so the axiom check would miss it"
  -- 2. Axioms.
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  for entry in env.constants.toList do
    let decl := entry.1
    let info := entry.2
    let some idx := env.getModuleIdxFor? decl | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless checkedLayers.any (·.isPrefixOf mod) do continue
    unless info matches .thmInfo _ do continue
    if decl.isInternal then continue
    checked := checked + 1
    let axs ← liftCoreM <| collectAxioms decl
    let extra := axs.toList.filter (· ∉ allowed)
    unless extra.isEmpty do
      logError m!"{decl} depends on disallowed axioms {extra}"
  if checked == 0 then logError "no theorems found"
  else logInfo m!"{checked} theorems checked"

#assert_refines_axioms
