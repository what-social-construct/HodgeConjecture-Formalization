module

import all HodgeConjecture
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

/-! Audit the general criterion in independent environments and check the
geometric specialization in the proof environment. -/

open Lean Elab Command

run_cmd do
  let challenge ← liftIO <| importModules #[{ module := `Challenge }] {}
  let solution ← getEnv
  let criterion := `HodgeConjecture.Specialization.descent
  let bounded := `HodgeConjecture.GeometricHodge.statement_of_bounded_specialization
  let above := `HodgeConjecture.GeometricHodge.at_of_dim_lt
  let vanishing := `HodgeConjecture.GeometricHodge.hodgeClasses_eq_bot_of_dim_lt
  let endpoint := `HodgeConjecture.GeometricHodge.statement_of_specialization
  let some expected := challenge.find? criterion
    | throwError "Missing Challenge theorem"
  let some actual := solution.find? criterion
    | throwError "Missing Solution theorem"
  unless expected.levelParams == actual.levelParams do
    throwError "Universe mismatch"
  unless ← liftTermElabM (Meta.isDefEq expected.type actual.type) do
    throwError "The statement differs from the proof type"
  -- Inspect the proof terms as well as the types. Both branches must
  -- occur in the bounded proof, and the original theorem must use it.
  let checkUses (decl : Name) (required : List Name) : CommandElabM Unit := do
    let some (.thmInfo thm) := solution.checked.get.find? decl
      | throwError "Missing proof of {decl}"
    let used := thm.value.getUsedConstants
    for dep in required do
      unless used.contains dep do
        throwError "Proof of {decl} no longer uses {dep}"
      logInfo m!"PASS dependency {decl} uses {dep}"
  checkUses bounded [criterion, above]
  checkUses endpoint [bounded]
  for decl in [criterion, vanishing, above, bounded, endpoint] do
    unless (solution.find? decl).isSome do throwError "Missing {decl}"
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo m!"PASS {decl} with {axioms.toList}"
