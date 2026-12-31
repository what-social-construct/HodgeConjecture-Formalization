module

import HodgeConjecture
import Lean.Util.CollectAxioms

/-! Audit the general criterion in independent environments and check the
geometric specialization in the proof environment. -/

open Lean Elab Command

run_cmd do
  let challenge ← liftIO <| importModules #[{ module := `Challenge }] {}
  let solution ← getEnv
  let criterion := `HodgeConjecture.Specialization.descent
  let endpoint := `HodgeConjecture.GeometricHodge.statement_of_specialization
  let some expected := challenge.find? criterion
    | throwError "Missing Challenge theorem"
  let some actual := solution.find? criterion
    | throwError "Missing Solution theorem"
  unless expected.levelParams == actual.levelParams do
    throwError "Universe mismatch"
  unless ← liftTermElabM (Meta.isDefEq expected.type actual.type) do
    throwError "The statement differs from the proof type"
  for decl in [criterion, endpoint] do
    unless (solution.find? decl).isSome do throwError "Missing {decl}"
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo m!"PASS {decl} with {axioms.toList}"
