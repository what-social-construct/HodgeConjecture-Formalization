module

public import HodgeConjecture.Realization.GeometricComponentPaths
public import HodgeConjecture.Realization.OrientedCycleClass

/-!
# Orientations of zero-cycles

In the structural grading every degree-zero integral support consists of
one closed point. Its complex support is a singleton, and distinct such
supports have empty intersections. Thus top-codimension descent requires
point traces and the residue equations, with no vanishing hypothesis.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.AmbientCycleClass

open AlgebraicGeometry CategoryTheory SchemeCycles OpenCycleClass SingularSupports

variable {X : Scheme.{0}} (f : X ⟶ Spec (.of ℂ)) [LocallyOfFiniteType f]

/-- A degree-zero generic point has no proper specialization. -/
theorem support_singleton_of_degree_zero (W : IntegralClosedSubscheme X)
    (hW : supportDegree (DimensionFunction.ofLocallyOfFiniteType ℂ X f) W = 0) :
    (W.val.support : Set X) = {ambientGenericPoint W} := by
  refine Set.eq_singleton_iff_unique_mem.mpr ⟨(ambientGenericPoint_isGenericPoint W).mem, ?_⟩
  intro y hy
  have h := (ambientGenericPoint_isGenericPoint W).specializes hy
  by_cases h' : y ⤳ ambientGenericPoint W
  · exact (h'.antisymm h).eq
  have hlt := (DimensionFunction.ofLocallyOfFiniteType ℂ X f).strictMono
    (lt_of_le_not_ge (Scheme.le_iff_specializes.mpr h)
      (fun hle ↦ h' (Scheme.le_iff_specializes.mp hle)))
  rw [← supportDegree, hW] at hlt
  exact ((DimensionFunction.ofLocallyOfFiniteType_nonneg ℂ X f y).not_gt hlt).elim

/-- Over ℂ the closed point determines a unique complex section. -/
theorem complexSupport_singleton_of_degree_zero (W : IntegralClosedSubscheme X)
    (hW : supportDegree (DimensionFunction.ofLocallyOfFiniteType ℂ X f) W = 0) :
    ∃ x : Scheme.ComplexPoints f, complexSupport f W = {x} := by
  have hs := support_singleton_of_degree_zero f W hW
  have hc : IsClosed {ambientGenericPoint W} := hs ▸ W.val.support.isClosed
  let x : Scheme.ComplexPoints f := ⟨pointOfClosedPoint f _ hc, pointOfClosedPoint_comp f _ hc⟩
  let t : Spec (.of ℂ) := IsLocalRing.closedPoint ℂ
  have hx : x.hom t = ambientGenericPoint W := pointOfClosedPoint_apply f _ hc t
  refine ⟨x, Set.eq_singleton_iff_unique_mem.mpr ⟨⟨t, ?_⟩, ?_⟩⟩
  · change x.hom t ∈ (W.val.support : Set X)
    rwa [hs, Set.mem_singleton_iff]
  · rintro y ⟨u, hu⟩
    have : Subsingleton (Spec (.of ℂ)) := inferInstanceAs (Subsingleton (PrimeSpectrum ℂ))
    rw [Subsingleton.elim u t] at hu
    have hy : y.hom t = ambientGenericPoint W := (Set.eq_singleton_iff_unique_mem.mp hs).2 _ hu
    exact Subtype.ext (ext_of_apply_closedPoint_eq f y.2 x.2 (hy.trans hx.symm))

/-- Local cohomological orientations at complex points. -/
abbrev PointTraces (m : ℕ) :=
  ∀ x : Scheme.ComplexPoints f, Supported _ {x} m ≃ₗ[ℚ] ℚ

def tracesOfPoints (m : ℕ) (e : PointTraces f m) :
    Traces f (DimensionFunction.ofLocallyOfFiniteType ℂ X f) 0 m := by
  intro W hW
  let h := complexSupport_singleton_of_degree_zero f W hW
  rw [h.choose_spec]
  exact e h.choose

theorem crossings_zero
    (c : cyclesOfDegree ℚ (DimensionFunction.ofLocallyOfFiniteType ℂ X f) 0) :
    crossings (DimensionFunction.ofLocallyOfFiniteType ℂ X f) 0 c = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦
    (DimensionFunction.ofLocallyOfFiniteType_nonneg ℂ X f y).not_gt (crossings_lt _ _ c y hy)

theorem lowerVanishing_zero (m : ℕ) :
    LowerVanishing f (DimensionFunction.ofLocallyOfFiniteType ℂ X f) 0 m :=
  lowerVanishing_of_bound f _ _ (DimensionFunction.ofLocallyOfFiniteType_nonneg ℂ X f) m

theorem crossingsVanish_zero [IsNoetherian X] (m : ℕ) :
    CrossingsVanish f (DimensionFunction.ofLocallyOfFiniteType ℂ X f) 0 m :=
  crossingsVanish_of_lower f _ _ m (lowerVanishing_zero f m)

end HodgeConjecture.AmbientCycleClass
