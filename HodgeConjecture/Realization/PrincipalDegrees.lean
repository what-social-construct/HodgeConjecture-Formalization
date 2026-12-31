module

public import HodgeConjecture.Geometry.CurveProjection
public import HodgeConjecture.Cycles.CurveDegree
public import HodgeConjecture.Realization.DivisorDegree

/-!
# The principal degree formula on the original carriers

The grading puts every relation among zero-cycles on an integral curve.
The ambient projective embedding restricts to a closed embedding of
that curve. Projection and the norm then compute its divisor degree.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.GeometricHodge

open AlgebraicGeometry CategoryTheory SchemeCycles AmbientCycleClass OpenCycleClass

/-- The degree of a principal divisor vanishes on every integral
projective complex curve, including singular curves. -/
theorem projective_curve_degree {C : Scheme.{0}} [IsIntegral C] [IsNoetherian C]
    (p : C ⟶ Spec (.of ℂ)) (hp : Projective p) (hC : topologicalKrullDim C = 1)
    (g : C.functionFieldˣ) :
    let c := principalDivisor C g
    ∑ W ∈ c.support, c W = 0 := by
  obtain ⟨r, hr, hd, _⟩ := projective_curve_projection p hp hC
  exact principal_degree_of_dominant ℂ hC r g

/-- The ordinary integral degree formula on each carrier curve, before
closed pushforward, passage to rational coefficients or realization. -/
def PrincipalDegrees (V : Variety) : Prop :=
  ∀ b : PrincipalRelationData (grading V.map) 0,
    let _ := b.1.val.property
    let q := principalDivisor b.1.val.val.subscheme b.2
    ∑ j ∈ q.support, q j = 0

theorem principalDegrees (V : Variety) : PrincipalDegrees V := by
  intro b
  let W := b.1.val
  let _ := W.property
  have hC : topologicalKrullDim W.val.subscheme = 1 := by
    have hw : supportDegree (grading V.map) W = 0 + 1 := b.1.property
    simpa using (supportDegree_ofLocallyOfFiniteType_eq_iff ℂ V.scheme V.map W 1).mp
      (by simpa using hw)
  have hp : Projective (W.val.subschemeι ≫ V.map) := by
    obtain ⟨N, j, hj, he⟩ := V.projective
    exact ⟨N, W.val.subschemeι ≫ j, inferInstance, by rw [Category.assoc, he]⟩
  exact projective_curve_degree _ hp hC b.2

end HodgeConjecture.GeometricHodge
