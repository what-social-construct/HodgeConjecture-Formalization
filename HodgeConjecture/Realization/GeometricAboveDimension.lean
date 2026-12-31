module

public import HodgeConjecture.Realization.GeometricHodgeStatement
public import HodgeConjecture.Geometry.Holomorphic.Dimension

/-!
# Codimensions above the dimension of the variety

Above the complex dimension, the filtered holomorphic complex vanishes.
Injectivity on rational classes forces every class passing the filtration
test to be zero. The zero cycle represents it for any linear cycle map.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Manifold ContDiff

namespace HodgeConjecture

attribute [local instance] HasDerivedCategory.standard

namespace HolomorphicAtlas

variable (E M : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- Every coordinate section of a form of degree above the dimension
vanishes. The same holds after descent through the atlas. -/
theorem formsSheaf_isZero_of_finrank_lt (n : ℕ) (hn : Module.finrank ℂ E < n) :
    IsZero (formsSheaf E M n) := by
  apply (IsZero.iff_id_eq_zero _).mpr
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro η
  change (η : Forms E U.unop n) = 0
  apply Subtype.ext
  funext e
  exact HolomorphicForms.section_eq_zero_of_finrank_lt hn (η.val e)

/-- The whole filtered complex is zero, including its terms below the
cutoff. No acyclicity assumption on the individual sheaves is needed. -/
theorem filteredComplex_isZero_of_finrank_lt (p : ℕ) (hp : Module.finrank ℂ E < p) :
    IsZero (DegreeFiltration.complex (complex E M) p) := by
  rw [IsZero.iff_id_eq_zero]
  apply HomologicalComplex.hom_ext
  intro n
  rcases lt_or_ge n p with h | h
  · exact (DegreeFiltration.isZero_X_of_lt _ p n h).eq_of_src _ _
  · have hz : IsZero ((complex E M).X n) :=
      formsSheaf_isZero_of_finrank_lt E M n (hp.trans_le h)
    exact (hz.of_iso (DegreeFiltration.xIso _ p n h)).eq_of_src _ _

/-- The image filtration vanishes above the dimension in every
hypercohomological degree. -/
theorem filtration_eq_bot_of_finrank_lt (n : ℤ) (p : ℕ) (hp : Module.finrank ℂ E < p) :
    HypercohomologyFiltration.filtration
      (SheafHypercohomology.globalSections ℂ (TopCat.of M)) (complex E M) n p = ⊥ :=
  HypercohomologyFiltration.image_eq_bot_of_isZero _
    (DegreeFiltration.inclusion (complex E M) p)
    (filteredComplex_isZero_of_finrank_lt E M p hp) n

end HolomorphicAtlas

namespace GeometricHodge

variable {X : Scheme.{0}} {f : X ⟶ Spec (.of ℂ)} {d p : ℕ}

variable [SmoothOfRelativeDimension d f] [T2Space (Scheme.ComplexPoints f)]
    [SecondCountableTopology (Scheme.ComplexPoints f)]

/-- Only injectivity on rational classes is needed. Local compactness
comes from the constructed finite-dimensional charts. -/
theorem hodgeClasses_eq_bot_of_dim_lt (hp : d < p) : hodgeClasses f d p = ⊥ := by
  have : LocallyCompactSpace (Scheme.ComplexPoints f) :=
    ChartedSpace.locallyCompactSpace (Fin d → ℂ) _
  apply bot_unique
  intro α hα
  rw [mem_hodgeClasses_iff] at hα
  have hf := HolomorphicAtlas.filtration_eq_bot_of_finrank_lt
    (Fin d → ℂ) (Scheme.ComplexPoints f) ((2 * p : ℕ) : ℤ) p (by simpa using hp)
  rw [hf, Submodule.mem_bot] at hα
  exact (Scheme.ComplexPoints.holomorphicBettiComparison_embedding_eq_zero_iff
    (x := f) d (2 * p) α).mp hα

variable [IsNoetherian X] [LocallyOfFiniteType f]

/-- The target is automatic for every proposed cycle map above the
dimension. The representative is the zero rational cycle. -/
theorem at_of_dim_lt (hp : d < p) (cl : Chow f d p →ₗ[ℚ] Betti f p) : At f d p cl := by
  intro α hα
  rw [hodgeClasses_eq_bot_of_dim_lt hp, Submodule.mem_bot] at hα
  exact ⟨0, (map_zero cl).trans hα.symm⟩

end GeometricHodge

end HodgeConjecture
