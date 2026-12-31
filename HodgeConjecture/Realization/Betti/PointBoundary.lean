module

public import HodgeConjecture.Realization.Betti.AngularVanishing
public import HodgeConjecture.Realization.Betti.PointExcision
public import HodgeConjecture.Realization.Betti.Residue

/-!
# Point boundaries and centered charts

The residue on the complement of zero is an isomorphism in every
positive source degree in a complex vector space. This identifies
the relative generator at zero with the angular generator. Excision
and translation compare an arbitrary chart to this computation.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.SingularSupports

open CategoryTheory AngularCohomology

/-- The relative boundary of the punctured vector space. -/
def originBoundary (d n : ℕ) (hn : 0 < n) :
    H (Fin d → ℂ) n ≃ₗ[ℚ] Supported (Fin d → ℂ) {0} (n + 1) := by
  let E := Fin d → ℂ
  let B := boundary E {0}
  have : Mono (RelativeCochains.connecting B n) :=
    (RelativeCochains.intersectionSequence_exact B n).mono_g
      ((SingularContractible.isZero_cohomology E n hn.ne').eq_of_src _ _)
  have : Epi (RelativeCochains.connecting B n) :=
    (RelativeCochains.unionSequence_exact B n).epi_f
      ((SingularContractible.isZero_cohomology E (n + 1) (Nat.succ_ne_zero _)).eq_of_tgt _ _)
  have : IsIso (RelativeCochains.connecting B n) := isIso_of_mono_of_epi _
  exact ((SingularMayerVietoris.chartCohomologyIso (space E) {0}ᶜ n).symm ≪≫
    asIso (RelativeCochains.connecting B n)).toLinearEquiv

/-- The forward map is the residue used in Chow descent. -/
theorem originBoundary_apply (d n : ℕ) (hn : 0 < n) (z : H (Fin d → ℂ) n) :
    originBoundary d n hn z = residue (Fin d → ℂ) {0} n z := rfl

/-- Coordinates on point-supported cohomology in positive complex dimension. -/
def positiveOriginTrace (d : ℕ) :
    Supported (Fin (d + 1) → ℂ) {0} (2 * (d + 1)) ≃ₗ[ℚ] ℚ :=
  (originBoundary (d + 1) (2 * d + 1) (by omega)).symm.trans (coordinate d)

theorem positiveOriginTrace_residue (d : ℕ)
    (z : H (Fin (d + 1) → ℂ) (2 * d + 1)) :
    positiveOriginTrace d (residue _ {0} (2 * d + 1) z) = coordinate d z :=
  congrArg (coordinate d) ((originBoundary (d + 1) (2 * d + 1) (by omega)).symm_apply_apply z)

/-- The sign at dimension one is fixed by the actual counterclockwise loop. -/
theorem positiveOriginTrace_circle (z : SingularCochains.Cohomology (TopCat.of Circle) 1) :
    positiveOriginTrace 0 (residue _ {0} 1 (circle z)) = CircleOrientedPairing.loopPairing z :=
  (positiveOriginTrace_residue 0 _).trans (coordinate_circle z)

@[simp] theorem positiveOriginTrace_generator :
    positiveOriginTrace 0 (residue _ {0} 1 (circle CircleCohomology.coverGenerator)) = 1 :=
  (positiveOriginTrace_circle _).trans CircleOrientedPairing.loopPairing_coverGenerator

/-- Translate the value of the chosen chart to zero after excision. -/
def centeredChart {X : Type} [TopologicalSpace X] [T1Space X] {d : ℕ}
    (e : OpenPartialHomeomorph X (Fin d → ℂ)) (x : X) (hx : x ∈ e.source) (m : ℕ) :
    Supported X {x} m ≃ₗ[ℚ] Supported (Fin d → ℂ) {0} m :=
  (chartEquiv e x hx m).trans
    ((homeoPointEquiv (Homeomorph.addRight (-e x)) (e x) m).trans
      (equalityEquiv _ (by simp) m))

end HodgeConjecture.SingularSupports
