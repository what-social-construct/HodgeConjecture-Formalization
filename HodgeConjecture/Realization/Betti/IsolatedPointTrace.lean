module

public import HodgeConjecture.Realization.Betti.SingularSupports
public import HodgeConjecture.Realization.Betti.SingularContractible
public import Mathlib.Analysis.Complex.Basic

/-!
# The point trace in complex dimension zero

The complement of the origin in the zero-dimensional chart is empty.
Every cochain therefore satisfies the support condition. In degree zero
we evaluate the resulting absolute class at the unique point.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.SingularSupports

open CategoryTheory HomologicalComplex

/-- On a one-point space forgetting support at the point is an isomorphism. -/
def forgetEquivOfSubsingleton (X : Type) [TopologicalSpace X] [Subsingleton X]
    (x : X) (n : ℕ) :
    Supported X {x} n ≃ₗ[ℚ] SingularCochains.Cohomology (space X) n := by
  let B := boundary X {x}
  haveI : ∀ i, IsIso ((RelativeCochains.inclusion B).f i) := by
    intro i
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    refine ⟨Subtype.val_injective, ?_⟩
    intro φ
    refine ⟨⟨φ, ?_⟩, rfl⟩
    rw [LinearMap.mem_ker]
    funext σ
    let t := Convexity.StdSimplex.single (R := ℝ) (0 : Fin (i + 1))
    exact (σ.property (ULift.up t) (Subsingleton.elim _ x)).elim
  haveI := HomologicalComplex.Hom.isIso_of_components (RelativeCochains.inclusion B)
  exact (homologyMapIso (asIso (RelativeCochains.inclusion B)) n).toLinearEquiv

/-- The degree-zero trace for the origin of the zero-dimensional complex chart. -/
def isolatedPointTrace : Supported (Fin 0 → ℂ) {0} 0 ≃ₗ[ℚ] ℚ :=
  (forgetEquivOfSubsingleton (Fin 0 → ℂ) 0 0).trans
    (SingularContractible.cohomologyZeroEquiv _ 0)

@[simp] theorem isolatedPointTrace_apply (z : Supported (Fin 0 → ℂ) {0} 0) :
    isolatedPointTrace z = SingularDegreeZero.eval (Fin 0 → ℂ)
      ((SingularCochains.cohomologyZeroIso _).hom (forget _ {0} 0 z)) 0 := rfl

end HodgeConjecture.SingularSupports
