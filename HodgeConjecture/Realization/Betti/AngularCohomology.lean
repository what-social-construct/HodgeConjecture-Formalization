module

public import HodgeConjecture.Realization.Betti.ComplexCoordinates
public import HodgeConjecture.Realization.Betti.PuncturedProduct
public import HodgeConjecture.Realization.Betti.Examples.PuncturedComplexCircle
public import HodgeConjecture.Realization.Betti.Examples.CircleOrientedPairing

/-!
# Angular cohomology in complex coordinates

The boundary for two contractible open sets raises positive degrees
by one. Two such boundaries, in the order prescribed by the product
coordinates, handle each additional complex coordinate. The initial
trace evaluates on the counterclockwise cycle of the unit circle.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.AngularCohomology

open CategoryTheory CategoryTheory.Limits SingularMayerVietoris

abbrev Punctured (E : Type) [Zero E] := ↥({(0 : E)}ᶜ : Set E)

abbrev H (E : Type) [Zero E] [TopologicalSpace E] (n : ℕ) :=
  SingularCochains.Cohomology (TopCat.of (Punctured E)) n

section Cover

variable (X : TopCat.{0}) (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
  (h : U ∪ V = Set.univ) [ContractibleSpace U] [ContractibleSpace V]

/-- Exactness at the overlap and the union, with both outer terms zero. -/
theorem connecting_isIso (n : ℕ) (hn : 0 < n) :
    IsIso (connecting X U V hU hV h n) := by
  have hzero (m : ℕ) (hm : m ≠ 0) : IsZero (ModuleCat.of ℚ
      (SingularCochains.Cohomology (TopCat.of U) m ×
        SingularCochains.Cohomology (TopCat.of V) m)) := by
    have := ModuleCat.isZero_iff_subsingleton.mp (SingularContractible.isZero_cohomology U m hm)
    have := ModuleCat.isZero_iff_subsingleton.mp (SingularContractible.isZero_cohomology V m hm)
    exact ModuleCat.isZero_iff_subsingleton.mpr (inferInstanceAs (Subsingleton (_ × _)))
  have : Mono (connecting X U V hU hV h n) :=
    (intersectionSequence_exact X U V hU hV h n).mono_g ((hzero n hn.ne').eq_of_src _ _)
  have : Epi (connecting X U V hU hV h n) :=
    (unionSequence_exact X U V hU hV h n).epi_f ((hzero (n + 1) (Nat.succ_ne_zero n)).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

end Cover

open PuncturedProduct

/-- Add one real coordinate by the overlap retraction and the cover boundary. -/
def suspend (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) (hn : 0 < n) :
    H E n ≃ₗ[ℚ] H (ℝ × E) (n + 1) := by
  have := contractible_U E
  have := contractible_V E
  have := connecting_isIso (TopCat.of (Punctured (ℝ × E))) (U E) (V E) (open_U E) (open_V E) (cover E) n hn
  exact (SingularHomotopy.homotopyEquivIso (overlap E) n ≪≫
    asIso (connecting (TopCat.of (Punctured (ℝ × E))) (U E) (V E) (open_U E) (open_V E) (cover E) n)).toLinearEquiv

/-- Pull back first from the imaginary and then from the real suspension. -/
def complexStep (d n : ℕ) (hn : 0 < n) :
    H (Fin d → ℂ) n ≃ₗ[ℚ] H (Fin (d + 1) → ℂ) (n + 2) :=
  (suspend (Fin d → ℂ) n hn).trans
    ((suspend (ℝ × (Fin d → ℂ)) (n + 1) (Nat.succ_pos _)).trans
      (SingularHomotopy.homeomorphIso (ComplexCoordinates.stepPunctured d) (n + 2)).toLinearEquiv)

/-- The one-coordinate base uses the genuine radial pullback. -/
def circle :
    SingularCochains.Cohomology (TopCat.of Circle) 1 ≃ₗ[ℚ] H (Fin 1 → ℂ) 1 :=
  (SingularHomotopy.homotopyEquivIso PuncturedComplexCircle.homotopyEquiv 1 ≪≫
    SingularHomotopy.homeomorphIso ComplexCoordinates.onePunctured 1).toLinearEquiv

/-- Dimension d + 1 has angular degree 2d + 1. -/
def coordinate : ∀ d : ℕ, H (Fin (d + 1) → ℂ) (2 * d + 1) ≃ₗ[ℚ] ℚ
  | 0 => circle.symm.trans CircleCohomology.h1Equiv
  | d + 1 => (complexStep (d + 1) (2 * d + 1) (by omega)).symm.trans (coordinate d)

theorem coordinate_circle (z : SingularCochains.Cohomology (TopCat.of Circle) 1) :
    coordinate 0 (circle z) = CircleOrientedPairing.loopPairing z := by
  rw [coordinate, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
    CircleOrientedPairing.loopPairing_eq_coordinate]

@[simp] theorem coordinate_generator :
    coordinate 0 (circle CircleCohomology.coverGenerator) = 1 := by
  rw [coordinate_circle, CircleOrientedPairing.loopPairing_coverGenerator]

theorem coordinate_step (d : ℕ) (z : H (Fin (d + 1) → ℂ) (2 * d + 1)) :
    coordinate (d + 1) (complexStep (d + 1) (2 * d + 1) (by omega) z) = coordinate d z := by
  rw [coordinate]
  exact congrArg (coordinate d) ((complexStep (d + 1) (2 * d + 1) (by omega)).symm_apply_apply z)

end HodgeConjecture.AngularCohomology
