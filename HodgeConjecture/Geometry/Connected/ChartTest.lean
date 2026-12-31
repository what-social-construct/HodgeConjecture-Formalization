module

public import HodgeConjecture.Geometry.EtaleAnalyticCoordinates

/-! # Clopen tests on the complex points of a polynomial algebra chart -/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.AnalyticConnected

open AlgebraicGeometry.Scheme.ComplexPoints Filter Topology Polynomial
open scoped ContDiff Classical


variable {S : Type} [CommRing S]

/-- The point is over the complex base. -/
def OverBase (ι : Type) [Algebra (MvPolynomial ι ℂ) S] (ρ : S →+* ℂ) : Prop :=
  ∀ c : ℂ, ρ (algebraMap (MvPolynomial ι ℂ) S (MvPolynomial.C c)) = c

/-- A clopen subset of the complex points has clopen inverse image along
each continuously varying family of evaluations over the base. -/
def ChartTest (ι : Type) [Algebra (MvPolynomial ι ℂ) S] (A : Set (S →+* ℂ)) : Prop :=
  ∀ (Z : Set ((ι → ℂ) × ℂ)) (χ : Z → S →+* ℂ), (∀ z, OverBase ι (χ z)) →
    (∀ s : S, Continuous (fun z ↦ χ z s)) → IsClopen {z | χ z ∈ A}

/-- Near each complex point the test is constant on a distinguished open. -/
def ZariskiLocal (ι : Type) (S : Type) [CommRing S] [Algebra (MvPolynomial ι ℂ) S] : Prop :=
  ∀ (A : Set (S →+* ℂ)), ChartTest ι A → ∀ ρ : S →+* ℂ, OverBase ι ρ →
    ∃ b : S, ρ b ≠ 0 ∧ ∀ σ : S →+* ℂ, OverBase ι σ → σ b ≠ 0 → (σ ∈ A ↔ ρ ∈ A)

end HodgeConjecture.AnalyticConnected
