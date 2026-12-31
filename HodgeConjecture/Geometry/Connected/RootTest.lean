module

public import HodgeConjecture.Geometry.Connected.Selected

/-! # A test on irreducible polynomial charts -/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.AnalyticConnected

open AlgebraicGeometry.Scheme.ComplexPoints Filter Topology Polynomial
open scoped ContDiff Classical

variable {ι : Type} [Fintype ι]

/-- An analytically locally constant choice on the simple roots of a
prime monic polynomial is constant on any principal open of simple roots. -/
def RootTest (ι : Type) [Fintype ι] : Prop :=
  ∀ (P Q : Polynomial (MvPolynomial ι ℂ)) (A : Set ((ι → ℂ) × ℂ)),
    P.Monic → Prime P →
    (∀ x t, polyFun P (x,t) = 0 → polyFun Q (x,t) ≠ 0 →
      polyFun (Polynomial.derivative P) (x,t) ≠ 0 ∧ StableAt P A x t) →
    ∀ x t y u, polyFun P (x,t) = 0 → polyFun Q (x,t) ≠ 0 →
      polyFun P (y,u) = 0 → polyFun Q (y,u) ≠ 0 →
      ((x,t) ∈ A ↔ (y,u) ∈ A)

end HodgeConjecture.AnalyticConnected
