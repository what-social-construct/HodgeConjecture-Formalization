module

public import HodgeConjecture.Realization.GeometricAboveDimension
public import HodgeConjecture.Realization.GeometricFilteredComparison
public import Solution

/-!
# Specialization and the rational Hodge target

The filtration in `GeometricHodgeStatement` fixes the rational Hodge
subspace independently of the supplied cycle maps. Up to the dimension
of the variety, we assume the specialization data below. In higher
codimensions, the zero cycle represents every class passing the test.

The final theorem applies this result to a pure structure after matching
one filtration step. General constructions of the cycle maps, purity,
the classical comparison and the specialization data remain open here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace HodgeConjecture.GeometricHodge

open LinearMap

/-- The test family can vary with both the variety and the codimension. -/
structure SpecializationData (X : Variety) (p : ℕ)
    (cl : Chow X.map X.dim p →ₗ[ℚ] Betti X.map p) where
  I : Type*
  W : I → Type*
  [groups : ∀ i, AddCommGroup (W i)]
  [modules : ∀ i, Module ℚ (W i)]
  B : Submodule ℚ (Betti X.map p)
  sp : ∀ i, Betti X.map p →ₗ[ℚ] W i
  T : I → Module.End ℚ (Betti X.map p)
  /-- Representatives are known on B. -/
  known : B ≤ range cl
  /-- Each specialization is constant along the corresponding operator. -/
  invariant : ∀ i x, sp i (T i x) = sp i x
  /-- No invariant functional zero on B separates a Hodge class from B. -/
  detect : ∀ φ : Module.Dual ℚ (Betti X.map p), (∀ i, φ.comp (T i) = φ) →
    (∀ x ∈ B, φ x = 0) → ∀ x ∈ hodgeClasses X.map X.dim p, φ x = 0
  /-- Every vanishing class has a rational Chow representative. -/
  lift : ∀ i, ker (sp i) ≤ range cl

/-- Specialization data in codimensions zero through the dimension suffice
for the statement in every codimension. -/
theorem statement_of_bounded_specialization (cl : CycleMaps)
    (data : ∀ (X : Variety) (p : ℕ), p ≤ X.dim → SpecializationData X p (cl X p)) :
    Statement cl := by
  intro X p
  by_cases hp : p ≤ X.dim
  · intro α hα
    obtain ⟨I, W, B, sp, T, known, invariant, detect, lift⟩ := data X p hp
    exact Specialization.descent (cl X p) B (hodgeClasses X.map X.dim p)
      sp T known invariant detect lift hα
  · exact at_of_dim_lt (lt_of_not_ge hp) (cl X p)

/-- The original criterion follows by restricting the supplied data. -/
theorem statement_of_specialization (cl : CycleMaps)
    (data : ∀ X p, SpecializationData X p (cl X p)) : Statement cl :=
  statement_of_bounded_specialization cl (fun X p _ ↦ data X p)

/-- For a pure structure whose middle step maps onto holomorphic
truncation, bounded specialization gives a Chow representative of each
rational class of type (p,p). The structure and the comparison of steps
are independent of the cycle map. -/
theorem represents_piece_of_bounded_specialization (cl : CycleMaps)
    (data : ∀ (X : Variety) (p : ℕ), p ≤ X.dim → SpecializationData X p (cl X p))
    (V : Variety) (p : ℕ) (S : PureRationalHodgeStructure (Betti V.map p) (2 * (p : ℤ)))
    (h : (S.filtration p).map
        (AlgebraicGeometry.Scheme.ComplexPoints.holomorphicBettiComparison
          (x := V.map) V.dim (2 * p)) = V.holomorphicStep p p) :
    ∀ x : Betti V.map p, RationalComplexification.embedding _ x ∈ S.piece p p →
      ∃ z, cl V p z = x :=
  (V.at_iff_of_comparison p S h (cl V p)).mp (statement_of_bounded_specialization cl data V p)

end HodgeConjecture.GeometricHodge
