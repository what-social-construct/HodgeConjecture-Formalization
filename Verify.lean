module

import all HodgeConjecture
import all Solution
import all HodgeConjecture.Realization.GeometricCycleZeroLift
import all HodgeConjecture.Realization.GeometricComponentPaths
import all HodgeConjecture.Realization.GeometricFilteredComparison
import all HodgeConjecture.Realization.DeRham.AnalyticCoefficientProjection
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
  let injective := `HodgeConjecture.GeometricHodge.Variety.comparison_injective
  let bijective := `HodgeConjecture.GeometricHodge.Variety.comparison_bijective
  let filtered := `HodgeConjecture.GeometricHodge.Variety.comparison_filtration
  let middle := `HodgeConjecture.GeometricHodge.Variety.mem_piece_iff_of_comparison
  let transfer := `HodgeConjecture.GeometricHodge.Variety.at_iff_of_comparison
  let diagonal := `HodgeConjecture.GeometricHodge.represents_piece_of_bounded_specialization
  let signed := `HodgeConjecture.Specialization.aVanishingCycle_mem_ker
  let localCriterion := `HodgeConjecture.GeometricHodge.SpecializationData.toAt
  let normalized := `HodgeConjecture.GeometricHodge.componentCycleZero_normalized
  let reading := `HodgeConjecture.GeometricHodge.readZero_generator
  let zeroMap := `HodgeConjecture.GeometricHodge.componentCycleZero_eq_zero_iff
  let leftInverse := `HodgeConjecture.GeometricHodge.reconstructZero_leftInverse
  let rightInverse := `HodgeConjecture.GeometricHodge.reconstructZero_rightInverse
  let degreeZero := `HodgeConjecture.GeometricHodge.componentCycleZero_bijective
  let signedZero := `HodgeConjecture.GeometricHodge.aVanishingCycle_eq_zero_iff_joined
  let image := `HodgeConjecture.GeometricHodge.mem_range_componentCycleZero_iff
  let paths := `HodgeConjecture.GeometricHodge.at_zero_iff_componentPaths
  let dimZero := `HodgeConjecture.GeometricHodge.componentPaths_zero
  let compareZero := `HodgeConjecture.GeometricHodge.comparison_zero_of_componentPaths
  let positive := `HodgeConjecture.GeometricHodge.statement_iff_of_positive_specialization
  let positivePiece := `HodgeConjecture.GeometricHodge.represents_piece_of_positive_specialization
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
  checkUses criterion [signed]
  checkUses localCriterion [criterion]
  checkUses bounded [localCriterion, above]
  checkUses endpoint [bounded]
  checkUses `HodgeConjecture.AnalyticBettiComparison.complexComparison_injective
    [`HodgeConjecture.SheafCohomology.ScalarRestriction.derivedProjection_comp]
  checkUses `HodgeConjecture.AnalyticBettiComparison.complexComparison_bijective
    [`HodgeConjecture.AnalyticBettiComparison.complexComparison_injective,
     `HodgeConjecture.AnalyticBettiComparison.cochainHolomorphicComparison_isIso]
  checkUses filtered [bijective]
  checkUses middle [injective, filtered]
  checkUses transfer [middle]
  checkUses diagonal [bounded, transfer]
  checkUses reading [normalized]
  checkUses zeroMap [reading]
  checkUses image [leftInverse, reading, `HodgeConjecture.GeometricHodge.readZero_reconstructZero]
  checkUses paths [image, signedZero]
  checkUses compareZero [bijective, `HodgeConjecture.GeometricHodge.finite_betti_zero]
  checkUses positive [paths, dimZero, localCriterion, above]
  checkUses positivePiece [positive, transfer]
  for decl in [criterion, signed, localCriterion, vanishing, above, bounded, endpoint,
      injective, bijective, filtered, middle, transfer, diagonal, normalized, reading,
      zeroMap, leftInverse, rightInverse, degreeZero, signedZero, image, paths, dimZero,
      compareZero, positive, positivePiece] do
    unless (solution.find? decl).isSome do throwError "Missing {decl}"
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo m!"PASS {decl} with {axioms.toList}"
