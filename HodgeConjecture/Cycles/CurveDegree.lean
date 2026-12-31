module

public import HodgeConjecture.Cycles.FinitePrincipalDivisor
public import HodgeConjecture.Cycles.ProjectiveLinePrincipalDegreeZero
public import HodgeConjecture.Cycles.ClosedPointDegree
public import HodgeConjecture.Cycles.ProperCurveFinite
public import HodgeConjecture.Geometry.ProjectiveLineProper

/-!
# The degree formula by projection to the line

At closed points over an algebraically closed field, finite pushforward
has weight one. A proper dominant map to the line therefore transfers the
degree formula along the function-field norm, including on singular curves.
-/

@[expose] public section

set_option autoImplicit false

namespace HodgeConjecture.SchemeCycles

open AlgebraicGeometry CategoryTheory ProjectiveLineCycles

universe u

/-- Finite pushforward preserves the sum of coefficients on closed points.
The images of distinct points may coincide. -/
theorem coefficientSum_finitePushforward (k : Type u) [Field k] [IsAlgClosed k]
    {X Y : Scheme.{u}} (p : Y ⟶ Spec (.of k)) [LocallyOfFiniteType p]
    (f : X ⟶ Y) [IsFinite f] (c : Cycles X ℤ)
    (hc : ∀ W ∈ c.support, IsClosed ({ambientGenericPoint W} : Set X)) :
    (finitePushforward ℤ f c).sum (fun _ m ↦ m) = c.sum (fun _ m ↦ m) := by
  rw [finitePushforward, Finsupp.linearCombination_apply,
    Finsupp.sum_sum_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
  apply Finsupp.sum_congr
  intro W hW
  rw [finitePushforwardDegree_eq_residueFieldDegree,
    residueFieldDegree_eq_one_of_isClosed k p f _ (hc W hW), one_smul]
  simp [fundamentalCycle, Finsupp.smul_single]

/-- A proper dominant morphism from an integral curve to the projective
line suffices to prove the degree formula for every principal divisor. -/
theorem principal_degree_of_dominant (k : Type u) [Field k] [IsAlgClosed k]
    {X : Scheme.{u}} [IsNoetherian X] [IsIntegral X]
    (hX : topologicalKrullDim X = 1) (f : X ⟶ projectiveLine k)
    [IsProper f] [IsDominant f] (g : X.functionFieldˣ) :
    let c := principalDivisor X g
    ∑ W ∈ c.support, c W = 0 := by
  let p := (projectiveLine k ↘ Spec (.of k))
  have : IsFinite f := isFinite_of_dominant_proper_curve f hX
    (topologicalKrullDim_projectiveLine k)
  have hc : ∀ W ∈ (principalDivisor X g).support,
      IsClosed ({ambientGenericPoint W} : Set X) := by
    intro W hW
    have hw : supportCodimension W = 1 := by
      by_contra hn
      exact Finsupp.mem_support_iff.mp hW (principalDivisor_apply_of_not_prime X g W hn)
    exact isClosed_singleton_of_curve_ne_genericPoint hX.le
      (primeDivisor_covBy_genericPoint X ⟨W, hw⟩).lt.ne
  change (principalDivisor X g).sum (fun _ m ↦ m) = 0
  rw [← coefficientSum_finitePushforward k p f _ hc, finitePushforward_principalDivisor k p,
    ← coefficientSum_apply, coefficientSum_principalDivisor_eq_zero]

end HodgeConjecture.SchemeCycles
