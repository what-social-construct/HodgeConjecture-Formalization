module

public import HodgeConjecture.Realization.DivisorComponent
public import HodgeConjecture.Realization.MovingPoint

/-!
# Descent of point classes from the principal degree sum

Each principal zero-cycle lies on one algebraic component. Paths on
that component identify its absolute point classes, so the sum of the
multiplicities controls the residue equation. Different components
need no common choice of class.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.GeometricHodge

open AlgebraicGeometry SchemeCycles AmbientCycleClass OpenCycleClass SingularSupports

variable (V : Variety)

/-- On a zero-dimensional integral support, forgetting the oriented unit
gives the absolute class of its unique complex point. -/
private theorem absolute_from_point (W : IntegralClosedSubscheme V.scheme)
    (hW : supportDegree (grading V.map) W = 0) :
    ∃ x ∈ complexSupport V.map W,
      absolute V.map (grading V.map) 0 _
        (units _ _ _ _ (tracesOfPoints _ _ V.pointTraces)) W hW = V.absolutePoint x := by
  let h := complexSupport_singleton_of_degree_zero V.map W hW
  refine ⟨h.choose, (Set.eq_singleton_iff_unique_mem.mp h.choose_spec).1, ?_⟩
  have transport (x : Scheme.ComplexPoints V.map) (S : Set (Scheme.ComplexPoints V.map))
      (hs : S = {x}) :
      let e : Supported _ S (2 * V.dim) ≃ₗ[ℚ] ℚ := by rw [hs]; exact V.pointTraces x
      forget _ S (2 * V.dim) (e.symm 1) = V.absolutePoint x := by
    subst S
    rfl
  exact transport h.choose _ h.choose_spec

/-- The absolute classes of all terms of one principal divisor agree,
including on a disconnected variety. -/
theorem same_on_divisor (hc : ComponentPaths V.map)
    (b : PrincipalRelationData (grading V.map) 0) :
    ∃ u : Betti V.map V.dim, ∀ i ∈ (coefficients _ _ (divisor _ _ b)).support,
      absolute V.map (grading V.map) 0 _
        (units _ _ _ _ (tracesOfPoints _ _ V.pointTraces)) i.val i.property = u := by
  obtain ⟨a, ha⟩ := divisor_component V b
  obtain ⟨y, hy⟩ := component_nonempty V.map a
  refine ⟨V.absolutePoint y, ?_⟩
  intro i hi
  obtain ⟨x, hx, he⟩ := absolute_from_point V i.val i.property
  exact he.trans (V.absolutePoint_eq_of_joined (hc a x (ha i hi hx) y hy))

/-- At top codimension the principal degree sum and paths in each
algebraic component suffice for descent with the intrinsic point traces. -/
def ChartData.ofDegree (p : ℕ) (hd : p + 1 = V.dim) (hc : ComponentPaths V.map)
    (degree : ∀ b : PrincipalRelationData (grading V.map) 0,
      let c := coefficients _ _ (divisor _ _ b)
      ∑ i ∈ c.support, c i = 0) :
    ChartData V p hd.le := by
  refine ChartData.ofPointDegrees V p hd degree ?_
  have aux (q : ℕ) (hq : q = V.dim) :
      let e : PointTraces V.map (2 * q) := by rw [hq]; exact V.pointTraces
      ∀ b : PrincipalRelationData (grading V.map) 0, ∃ u : Betti V.map q,
        ∀ i ∈ (coefficients _ _ (divisor _ _ b)).support,
          absolute V.map (grading V.map) 0 _
            (units _ _ _ _ (tracesOfPoints _ _ e)) i.val i.property = u := by
    subst q
    exact same_on_divisor V hc
  exact aux (p + 1) hd

end HodgeConjecture.GeometricHodge
