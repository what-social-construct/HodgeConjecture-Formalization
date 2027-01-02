module

public import HodgeConjecture.Cycles.FiniteBoundary

/-!
# Coefficients of top-dimensional rational Chow classes

For a bounded grading on a Noetherian scheme, supports of maximal
degree are finite in number and there are no relation carriers one
degree higher. Thus every system of top coefficients is a unique class.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.SchemeCycles.TopChow

open AlgebraicGeometry TopologicalSpace

universe u

variable {X : Scheme.{u}} [IsNoetherian X] (δ : DimensionFunction X)
  (m : ℤ) (bound : ∀ x, δ x ≤ m)

include bound in
theorem points_finite : {x : X | δ x = m}.Finite := by
  apply (genericPoints.finite NoetherianSpace.finite_irreducibleComponents).subset
  intro x hx
  let Z : irreducibleComponents X :=
    ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents _⟩
  let a := genericPoints.ofComponent Z
  have ha : x ≤ a.val := Scheme.le_iff_specializes.mpr
    ((genericPoints.isGenericPoint_ofComponent Z).specializes mem_irreducibleComponent)
  have hb : a.val ≤ x := by
    by_contra h
    have hlt := δ.strictMono (lt_of_le_not_ge ha h)
    exact hlt.not_ge ((bound _).trans_eq (Eq.symm hx))
  have e : x = a.val := ((Scheme.le_iff_specializes.mp hb).antisymm
    (Scheme.le_iff_specializes.mp ha)).eq
  exact e.symm ▸ a.property

include bound in
theorem supports_finite :
    {Z : IntegralClosedSubscheme X | supportDegree δ Z = m}.Finite := by
  apply ((points_finite δ m bound).image (pointSupport X)).subset
  intro Z h
  exact ⟨ambientGenericPoint Z, h, pointSupport_ambientGenericPoint Z⟩

include bound in
theorem relations_eq_bot : rationalPrincipalRelations δ m = ⊥ := by
  have : IsEmpty (PrincipalRelationData δ m) := by
    refine ⟨fun d ↦ ?_⟩
    have h : supportDegree δ d.1.val ≤ m := bound _
    rw [d.1.property] at h
    exact (lt_add_one m).not_ge h
  simp only [rationalPrincipalRelations, Set.range_eq_empty, Submodule.span_empty]

def classEquiv (bound : ∀ x, δ x ≤ m) :
    cyclesOfDegree ℚ δ m ≃ₗ[ℚ] RationalChowGroup δ m :=
  LinearEquiv.ofBijective (rationalClassMap δ m)
    ⟨(injective_iff_map_eq_zero _).mpr fun c hc ↦ by
      rwa [rationalClassMap_eq_zero_iff, relations_eq_bot δ m bound,
        Submodule.mem_bot] at hc, rationalClassMap_surjective δ m⟩

/-- Coordinates are indexed by the integral supports of degree m. -/
def coordinates (bound : ∀ x, δ x ≤ m) :
    RationalChowGroup δ m ≃ₗ[ℚ]
      ({Z : IntegralClosedSubscheme X // supportDegree δ Z = m} → ℚ) := by
  letI := (supports_finite δ m bound).to_subtype
  exact (classEquiv δ m bound).symm.trans
    ((Finsupp.supportedEquivFinsupp {Z | supportDegree δ Z = m}).trans
      (Finsupp.linearEquivFunOnFinite ℚ ℚ _))

theorem coordinates_class (bound : ∀ x, δ x ≤ m) (c : cyclesOfDegree ℚ δ m)
    (Z : {Z : IntegralClosedSubscheme X // supportDegree δ Z = m}) :
    coordinates δ m bound (rationalClassMap δ m c) Z = c.val Z.val := by
  change ((classEquiv δ m bound).symm (classEquiv δ m bound c)).val Z.val = _
  rw [LinearEquiv.symm_apply_apply]

/-- Read a coefficient at a point by taking its reduced closure. -/
def atPoint (bound : ∀ x, δ x ≤ m) (x : X) (hx : δ x = m) :
    RationalChowGroup δ m →ₗ[ℚ] ℚ :=
  (LinearMap.proj (⟨pointSupport X x, by simpa [supportDegree] using hx⟩ :
    {Z : IntegralClosedSubscheme X // supportDegree δ Z = m})).comp
      (coordinates δ m bound).toLinearMap

theorem atPoint_class (bound : ∀ x, δ x ≤ m) (x : X) (hx : δ x = m)
    (c : cyclesOfDegree ℚ δ m) :
    atPoint δ m bound x hx (rationalClassMap δ m c) = c.val (pointSupport X x) :=
  coordinates_class δ m bound c ⟨pointSupport X x, by simpa [supportDegree] using hx⟩

theorem ext (bound : ∀ x, δ x ≤ m) {c d : RationalChowGroup δ m}
    (h : ∀ x (hx : δ x = m), atPoint δ m bound x hx c = atPoint δ m bound x hx d) :
    c = d := by
  obtain ⟨a, rfl⟩ := rationalClassMap_surjective _ _ c
  obtain ⟨b, rfl⟩ := rationalClassMap_surjective _ _ d
  apply (coordinates δ m bound).injective
  funext Z
  rw [coordinates_class, coordinates_class]
  specialize h (ambientGenericPoint Z.val) Z.property
  rwa [atPoint_class, atPoint_class, pointSupport_ambientGenericPoint] at h

/-- Reduced top cycle supported on a specified set of generic points. -/
def reduced (bound : ∀ x, δ x ≤ m) (A : Set X) : RationalChowGroup δ m := by
  classical
  exact (coordinates δ m bound).symm
    (fun Z ↦ if ambientGenericPoint Z.val ∈ A then 1 else 0)

open scoped Classical in
theorem atPoint_reduced (bound : ∀ x, δ x ≤ m) (A : Set X) (x : X) (hx : δ x = m) :
    atPoint δ m bound x hx (reduced δ m bound A) = if x ∈ A then 1 else 0 := by
  simp only [atPoint, LinearMap.comp_apply, LinearMap.proj_apply, LinearEquiv.coe_coe,
    reduced, LinearEquiv.apply_symm_apply, ambientGenericPoint_pointSupport]

end HodgeConjecture.SchemeCycles.TopChow
