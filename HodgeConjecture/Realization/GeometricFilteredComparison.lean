module

public import HodgeConjecture.Realization.DeRham.AnalyticCoefficientProjection
public import HodgeConjecture.Realization.ProjectiveTopology

/-!
# The filtered comparison and the rational diagonal

The original comparison is injective on the full tensor product. In a
degree of finite rational Betti dimension it identifies the pulled-back
filtration with holomorphic truncation. For an independently supplied
pure structure, matching the middle step suffices to identify the
rational classes of type (p,p).
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.GeometricHodge.Variety

open AlgebraicGeometry CategoryTheory RationalComplexification
open Scheme.ComplexPoints
open scoped Manifold ContDiff

attribute [local instance] HasDerivedCategory.standard

variable (V : Variety)

/-- Projectivity supplies the topological hypotheses. No Betti number
bound is required for injectivity. -/
theorem comparison_injective (n : ℕ) :
    Function.Injective (holomorphicBettiComparison (x := V.map) V.dim n) :=
  holomorphicBettiComparison_injective V.dim n

/-- Finite rational Betti dimension suffices to invert the original map. -/
theorem comparison_bijective (n : ℕ)
    [FiniteDimensional ℚ (SchemeBetti.Cohomology V.map n)] :
    Function.Bijective (holomorphicBettiComparison (x := V.map) V.dim n) :=
  holomorphicBettiComparison_bijective V.dim n

variable (p : ℕ)

/-- The image of holomorphic truncation in degree 2p. -/
abbrev holomorphicStep (q : ℤ) :=
  HypercohomologyFiltration.filtration
    (SheafHypercohomology.globalSections ℂ (SchemeBetti.space V.map))
    (HolomorphicAtlas.complex (Fin V.dim → ℂ) (Scheme.ComplexPoints V.map))
    ((2 * p : ℕ) : ℤ) q.toNat

/-- The pulled-back filtration maps onto each holomorphic step. -/
theorem comparison_filtration [FiniteDimensional ℚ (Betti V.map p)] (q : ℤ) :
    (filtration V.map V.dim p q).map
        (holomorphicBettiComparison (x := V.map) V.dim (2 * p)) =
      V.holomorphicStep p q := by
  unfold filtration
  exact Submodule.map_comap_eq_of_surjective (V.comparison_bijective (2 * p)).2 _

variable (S : PureRationalHodgeStructure (Betti V.map p) (2 * (p : ℤ)))

/-- An equality of complex subspaces, independent of the cycle map,
identifies the rational diagonal. Finiteness comes from S. -/
theorem mem_piece_iff_of_comparison
    (h : (S.filtration p).map (holomorphicBettiComparison (x := V.map) V.dim (2 * p)) =
      V.holomorphicStep p p) (x : Betti V.map p) :
    embedding _ x ∈ S.piece p p ↔ x ∈ hodgeClasses V.map V.dim p := by
  have := S.finiteDimensional
  have he : S.filtration p = filtration V.map V.dim p p :=
    Submodule.map_injective_of_injective (V.comparison_injective (2 * p))
      (h.trans (V.comparison_filtration p p).symm)
  rw [← PureRationalHodgeStructure.mem_rationalHodgeClasses,
    PureRationalHodgeStructure.rationalHodgeClasses, hodgeClasses,
    HodgeFiltration.mem_rationalHodgeClasses_iff, HodgeFiltration.mem_rationalHodgeClasses_iff, he]

/-- Transfer the fixed-codimension target in either direction, keeping
the cycle map and the Chow witness unchanged. -/
theorem at_iff_of_comparison
    (h : (S.filtration p).map (holomorphicBettiComparison (x := V.map) V.dim (2 * p)) =
      V.holomorphicStep p p)
    (cl : Chow V.map V.dim p →ₗ[ℚ] Betti V.map p) :
    At V.map V.dim p cl ↔
      ∀ x : Betti V.map p, embedding _ x ∈ S.piece p p → ∃ z, cl z = x := by
  simp only [At, V.mem_piece_iff_of_comparison p S h]

end HodgeConjecture.GeometricHodge.Variety
