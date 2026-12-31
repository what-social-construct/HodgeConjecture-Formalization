module

public import HodgeConjecture.Geometry.ProjectiveLineProperties
public import HodgeConjecture.Cycles.PrincipalDivisor

/-! # The coefficient sum on the glued projective line -/

@[expose] public section

set_option autoImplicit false

namespace HodgeConjecture.ProjectiveLineCycles

open AlgebraicGeometry CategoryTheory SchemeCycles

noncomputable section

universe u v

variable (k : Type u) [Field k]

/-- The coefficient sum on the original cycle module; no relation quotient is involved. -/
def coefficientSum (R : Type v) [Semiring R] : Cycles (projectiveLine k) R →ₗ[R] R :=
  Finsupp.linearCombination R (fun _ ↦ (1 : R))

@[simp]
theorem coefficientSum_single (R : Type v) [Semiring R]
    (W : IntegralClosedSubscheme (projectiveLine k)) (a : R) :
    coefficientSum k R (Finsupp.single W a) = a := by
  simp [coefficientSum]

/-- The functional retains precisely the actual finite list of coefficients. -/
theorem coefficientSum_apply (R : Type v) [Semiring R] (c : Cycles (projectiveLine k) R) :
    coefficientSum k R c = c.sum (fun _ a ↦ a) := by
  simp [coefficientSum, Finsupp.linearCombination_apply]

/-- The actual principal divisor has exactly the finite sum of its prime local orders. -/
theorem coefficientSum_principalDivisor_prime
    (f : (projectiveLine k).functionFieldˣ) :
    coefficientSum k ℤ (principalDivisor (projectiveLine k) f) =
      ∑ᶠ Z : PrimeDivisor (projectiveLine k), primeDivisorOrder (projectiveLine k) Z f := by
  classical
  let a : PrimeDivisor (projectiveLine k) →₀ ℤ := Finsupp.ofSupportFinite
    (fun Z ↦ primeDivisorOrder (projectiveLine k) Z f)
    (finite_primeDivisorOrder_support (projectiveLine k) f)
  rw [coefficientSum_apply, principalDivisor, Finsupp.sum_embDomain]
  change a.sum (fun _ z ↦ z) = ∑ᶠ Z, primeDivisorOrder (projectiveLine k) Z f
  have hs : Function.support (fun Z ↦ primeDivisorOrder (projectiveLine k) Z f) ⊆
      (a.support : Set (PrimeDivisor (projectiveLine k))) := by
    intro Z hZ
    exact Finsupp.mem_support_iff.mpr hZ
  exact (finsum_eq_finsetSum_of_support_subset
    (fun Z ↦ primeDivisorOrder (projectiveLine k) Z f) hs).symm

/-- The same coefficient sum, indexed by the original actual codimension-one points. -/
theorem coefficientSum_principalDivisor
    (f : (projectiveLine k).functionFieldˣ) :
    coefficientSum k ℤ (principalDivisor (projectiveLine k) f) =
      ∑ᶠ x : DivisorPoint (projectiveLine k), divisorOrder (projectiveLine k) x f := by
  rw [coefficientSum_principalDivisor_prime]
  simpa only [primeDivisorOrder_pointSupport] using
    (finsum_comp_equiv (divisorPointEquivPrimeDivisor (projectiveLine k))
      (f := fun Z ↦ primeDivisorOrder (projectiveLine k) Z f)).symm

end

end HodgeConjecture.ProjectiveLineCycles
