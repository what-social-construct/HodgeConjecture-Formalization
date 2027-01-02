module

import all RulingPairing
import all RulingIncidence
import all RulingKernel
import all RulingFamily
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

/-! Check the public results and the dependencies that distinguish the
algebraic construction from the later singular comparison. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let ns := `HodgeConjecture.RulingDegree
  let qualify (name : Name) := ns ++ name
  let checkUses (decl : Name) (required : List Name) : CommandElabM Unit := do
    let full := qualify decl
    let body ← match env.checked.get.find? full with
      | some (.thmInfo thm) => pure thm.value
      | some (.defnInfo defn) => pure defn.value
      | _ => throwError "Missing proof or definition of {full}"
    -- Lean can extract propositions used by a definition into auxiliary theorems.
    let mut used := body.getUsedConstants
    for aux in body.getUsedConstants do
      if full.isPrefixOf aux then
        if let some (.thmInfo thm) := env.checked.get.find? aux then
          used := used ++ thm.value.getUsedConstants
    for dep in required do
      let dep := if dep.isAtomic then qualify dep else dep
      unless used.contains dep do
        throwError "Proof of {full} no longer uses {dep}"
      logInfo m!"PASS dependency {full} uses {dep}"
  checkUses `killsPrincipal_fst [`HodgeConjecture.GenericFiberDegree.killsPrincipal_iff_fiber,
    `HodgeConjecture.GenericFiberDegree.projectiveLine_principal_degree]
  checkUses `killsPrincipal_snd [`killsPrincipal_fst]
  checkUses `d₁ [`killsPrincipal_fst]
  checkUses `d₂ [`killsPrincipal_snd]
  checkUses `reconstruct [`HodgeConjecture.ProjectiveLineProductZeroBoundaryGenerators.rationalChowGroup_span_zero_fibers]
  checkUses `degrees [`reconstruct]
  checkUses `pairing [`d₁, `d₂]
  checkUses `pairing_unique [`reconstruct]
  checkUses `mixedIso [`mixed_square]
  checkUses `pack [`HodgeConjecture.SplitDoubleCoverChow.chowEquiv]
  checkUses `composite [`pairing, `sheet]
  checkUses `unsigned_gram [`entry]
  checkUses `signed_gram [`entry]
  checkUses `contract [`HodgeConjecture.SplitDoubleCoverChow.actualPush]
  checkUses `correction_eq [`trace]
  checkUses `composite_action [`entry, `trace, `coordinates_backward]
  checkUses `retraction_forward [`signed_gram, `composite_action]
  checkUses `forward_retraction [`contract_eq]
  checkUses `pairing_evaluation [`HodgeConjecture.QuadricRulingHomology.evaluation_rulings, `pairing_eq]
  checkUses `graph_pairing [`pairing_evaluation]
  checkUses `correction_remainder [`graph_pairing, `correction_formula, `signed_square]
  checkUses `projector_apply [`forward_retraction]
  checkUses `projector_idempotent [`correction_idem]
  checkUses `commutes [`correction_square]
  checkUses `kernel_eq_projected [`commutes, `realize_signed, `correction_signed,
    `HodgeConjecture.QuadricSpecialization.sp_kernel]
  checkUses `projected_images [`kernel_eq_projected]
  checkUses `unsignedTable [`pairing, `sheet, `unsigned]
  checkUses `signedTable [`pairing, `sheet, `signed]
  checkUses `unsignedGram [`HodgeConjecture.Incidence.RulingCover.descend]
  checkUses `signedGram [`HodgeConjecture.Incidence.RulingCover.descend]
  checkUses `unsignedGram_eq [`unsignedTable_eq, `HodgeConjecture.Incidence.RulingCover.entry_descend,
    `HodgeConjecture.Incidence.RulingCover.entry_exchange]
  checkUses `signedGram_eq [`signedTable_eq, `HodgeConjecture.Incidence.RulingCover.entry_descend,
    `HodgeConjecture.Incidence.RulingCover.entry_diagonal,
    `HodgeConjecture.Incidence.RulingCover.entry_exchange]
  checkUses `represents_unsigned_iff [`unsignedGram_eq]
  checkUses `represents_signed_iff [`signedGram_eq]
  checkUses `normalized [`signedGram_eq, `HodgeConjecture.Incidence.RulingCover.complementary]
  let names : List Name := [
    `unsignedTable, `signedTable, `unsignedTable_eq, `signedTable_eq,
    `unsignedGram, `signedGram, `unsignedGram_eq, `signedGram_eq,
    `represents_unsigned_iff, `represents_signed_iff, `normalized,
    `killsPrincipal_fst, `fst_first, `fst_second, `snd_first,
    `snd_second, `Divisors, `killsPrincipal_snd, `d₁,
    `d₂, `d₁_class, `d₂_class, `d₁_first,
    `d₁_second, `d₂_first, `d₂_second, `reconstruct,
    `degrees, `pairing, `pairing_eq, `symmetry,
    `pairing_first, `pairing_second, `pairing_unique, `pairing_nondegenerate,
    `signed_square, `mixed_square, `mixedIso, `Mixed,
    `sheet, `pack, `pack_eq, `left,
    `right, `trace, `unsigned, `signed,
    `signed_trace, `composite, `entry, `unsigned_gram,
    `signed_gram, `contract, `correction, `correction_eq,
    `correction_signed, `correction_hyperplane, `correction_idem, `Sheets,
    `forward, `backward, `coordinates_backward, `composite_action,
    `unsigned_action, `contract_eq, `forward_smul, `backward_smul,
    `retraction, `minus, `retraction_forward, `forward_retraction,
    `pairing_evaluation, `graph_pairing, `correction_is_sign, `correction_square,
    `correction_formula, `correction_remainder, `projector, `projector_apply,
    `projector_idempotent, `realize, `realize_signed, `commutes,
    `kernel_eq_projected, `projected_images
  ]
  for name in names do
    let decl := qualify name
    unless (env.find? decl).isSome do throwError "Missing {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
  logInfo m!"PASS axiom audit of {names.length} declarations"
