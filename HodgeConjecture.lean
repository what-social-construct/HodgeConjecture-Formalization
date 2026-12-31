module

public import HodgeConjecture.Realization.GeometricHodgeStatement
public import Solution

/-!
# Specialization and the rational Hodge target

For each smooth projective complex variety and each codimension, the
rational Hodge subspace is specified by the filtration in
`GeometricHodgeStatement`. A supplied cycle map must realize the known
classes and lift every specialization kernel. The remaining detection
condition concerns invariant functionals on the original Betti group.

The theorem is conditional. Constructing the geometric maps and the
data below, and identifying the filtration with its classical counterpart,
remain open in general.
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

/-- For the supplied family of maps, every class passing the Hodge test
has a rational Chow representative whenever the specialization data exist. -/
theorem statement_of_specialization (cl : CycleMaps)
    (data : ∀ X p, SpecializationData X p (cl X p)) : Statement cl := by
  intro X p α hα
  obtain ⟨I, W, B, sp, T, known, invariant, detect, lift⟩ := data X p
  exact Specialization.descent (cl X p) B (hodgeClasses X.map X.dim p)
    sp T known invariant detect lift hα

end HodgeConjecture.GeometricHodge
