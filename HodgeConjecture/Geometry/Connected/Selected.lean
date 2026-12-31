module

public import HodgeConjecture.Geometry.EtaleAnalyticCoordinates

/-! # The polynomial product over a selection of distinct roots -/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.AnalyticConnected

open AlgebraicGeometry.Scheme.ComplexPoints Filter Topology Polynomial
open scoped ContDiff Classical

variable {ι : Type} [Fintype ι]

/-- Each chosen root contributes one linear factor. -/
def selected (P : Polynomial (MvPolynomial ι ℂ)) (A : Set ((ι → ℂ) × ℂ))
    (z : (ι → ℂ) × ℂ) : ℂ :=
  ∏ t ∈ (P.map (MvPolynomial.eval z.1)).roots.toFinset,
    if (z.1, t) ∈ A then z.2 - t else 1

/-- At the root in question the choice is locally constant on the hypersurface. -/
def StableAt (P : Polynomial (MvPolynomial ι ℂ)) (A : Set ((ι → ℂ) × ℂ))
    (x : ι → ℂ) (t : ℂ) : Prop :=
  ∀ᶠ z in 𝓝 (x,t), polyFun P z = 0 → (z ∈ A ↔ (x,t) ∈ A)

end HodgeConjecture.AnalyticConnected
