module

public import HodgeConjecture.Realization.GeometricChartData

/-!
# A common irreducible component for a principal divisor

Each nonzero term of the ambient divisor comes from the closed immersion
of its integral carrier. Choosing a component through the carrier's
generic point works even when the divisor is zero.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.GeometricHodge

open AlgebraicGeometry SchemeCycles AmbientCycleClass OpenCycleClass TopologicalSpace

/-- Pushing a cycle on a closed subscheme into the ambient scheme keeps
the support of every surviving term inside that closed subscheme. -/
private theorem pushforward_support_subset {X : Scheme.{0}} (I : X.IdealSheafData)
    (c : Cycles I.subscheme ℤ) (W : IntegralClosedSubscheme X)
    (h : closedImmersionPushforward ℤ I.subschemeι c W ≠ 0) :
    (W.val.support : Set X) ⊆ I.support := by
  have he : closedImmersionPushforward ℤ I.subschemeι =
      Finsupp.lmapDomain ℤ ℤ (fun Z ↦ closedImageSubscheme I.subschemeι Z) := by
    apply Finsupp.lhom_ext
    intro Z r
    simp [closedImageCycle, fundamentalCycle, Finsupp.smul_single]
  rw [he, Finsupp.lmapDomain_apply] at h
  obtain ⟨Z, rfl⟩ := Finsupp.mem_range_of_mapDomain_ne_zero h
  rw [closedImageSubscheme_val, Scheme.IdealSheafData.support_map, Closeds.coe_closure]
  apply closure_minimal _ I.support.isClosed
  rw [← I.range_subschemeι]
  exact Set.image_subset_range _ _

/-- Every nonzero rational coefficient of a principal relation has
support inside the integral carrier of the rational function. -/
theorem divisor_support_subset {X : Scheme.{0}} [IsNoetherian X]
    {δ : DimensionFunction X} {n : ℤ} (b : PrincipalRelationData δ n)
    (i : {W : IntegralClosedSubscheme X // supportDegree δ W = n})
    (hi : i ∈ (coefficients _ _ (divisor _ _ b)).support) :
    (i.val.val.support : Set X) ⊆ b.1.val.val.support := by
  let := b.1.val.property
  apply pushforward_support_subset _ (principalDivisor b.1.val.val.subscheme b.2)
  intro h
  apply Finsupp.mem_support_iff.mp hi
  change (closedImmersionPushforward ℤ b.1.val.val.subschemeι
    (principalDivisor b.1.val.val.subscheme b.2) i.val : ℚ) = 0
  rw [h, Int.cast_zero]

/-- All complex points of the nonzero terms of a principal zero-cycle
lie on a single irreducible component of the ambient variety. -/
theorem divisor_component (V : Variety) (b : PrincipalRelationData (grading V.map) 0) :
    ∃ a : genericPoints V.scheme, ∀ i ∈ (coefficients _ _ (divisor _ _ b)).support,
      complexSupport V.map i.val ⊆ componentPoints V.map a := by
  let T : irreducibleComponents V.scheme :=
    ⟨irreducibleComponent (ambientGenericPoint b.1.val),
      irreducibleComponent_mem_irreducibleComponents _⟩
  have ha : (genericPoints.ofComponent T).val ⤳ ambientGenericPoint b.1.val :=
    (genericPoints.isGenericPoint_ofComponent T).specializes mem_irreducibleComponent
  refine ⟨genericPoints.ofComponent T, ?_⟩
  rintro i hi x ⟨t, ht⟩
  refine ⟨t, ?_⟩
  rw [pointSupport_support]
  exact (ha.trans ((ambientGenericPoint_isGenericPoint b.1.val).specializes
    (divisor_support_subset b i hi ht))).mem_closure

end HodgeConjecture.GeometricHodge
