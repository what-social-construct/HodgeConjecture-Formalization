module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Algebra.Ring.Idempotent

/-!
# Realization squares and descent over the rationals

The horizontal map is `cl : A →ₗ[ℚ] V`. The vertical maps are `P` on the
source and `Q` on the target. Commutativity identifies the represented
part of a summand. Coverage of a prescribed subspace is a separate test.
The final theorem uses specialization data to obtain coverage.

These are linear statements. The application to Chow groups and Betti
cohomology requires additional geometric and period data.
-/

@[expose] public section

set_option autoImplicit false

namespace HodgeConjecture.RealizationSquare

open LinearMap

variable {A V : Type*} [AddCommGroup A] [Module ℚ A] [AddCommGroup V] [Module ℚ V]

/-- Compatibility is exactly the vanishing of both off-diagonal blocks. -/
theorem commutes_iff_offDiagonal (cl : A →ₗ[ℚ] V) (P : Module.End ℚ A)
    (Q : Module.End ℚ V) (hQ : IsIdempotentElem Q) :
    (∀ a, cl (P a) = Q (cl a)) ↔
      (∀ a, (1 - Q) (cl (P a)) = 0) ∧ (∀ a, Q (cl ((1 - P) a)) = 0) := by
  sorry

/-- The projected image consists exactly of the represented classes in
the target summand. No surjectivity of the horizontal map is assumed. -/
theorem map_range_of_commutes (cl : A →ₗ[ℚ] V) (P : Module.End ℚ A)
    (Q : Module.End ℚ V) (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q)
    (commutes : ∀ a, cl (P a) = Q (cl a)) :
    (range P).map cl = range Q ⊓ range cl := by
  sorry

/-- For each summand, quotient its intersection with `E` by the classes
represented in that intersection. The comap along the inclusion restricts
the denominator to the numerator. Both quotients vanish exactly when
every element of the stable target `E` has a representative. -/
theorem coverage_iff_of_commutes (cl : A →ₗ[ℚ] V) (P : Module.End ℚ A)
    (Q : Module.End ℚ V) (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q)
    (commutes : ∀ a, cl (P a) = Q (cl a))
    (E : Submodule ℚ V) (stable : ∀ v ∈ E, Q v ∈ E) :
    let obstruction := fun (R : Module.End ℚ A) (S : Module.End ℚ V) ↦
      let part := range S ⊓ E
      ↥part ⧸ ((range R).map cl).comap part.subtype
    E ≤ range cl ↔ Subsingleton (obstruction P Q) ∧
      Subsingleton (obstruction (1 - P) (1 - Q)) := by
  sorry

/-- If every class in the image of `Q` has a representative in `L`, one can
lift `Q` to a projector with image in `L` on which the class map is injective. -/
theorem exists_projected_lift
    (cl : A →ₗ[ℚ] V) (Q : Module.End ℚ V) (L : Submodule ℚ A)
    (hQ : IsIdempotentElem Q) (hl : range Q ≤ L.map cl) :
    ∃ P : Module.End ℚ A, IsIdempotentElem P ∧ (∀ a, cl (P a) = Q (cl a)) ∧
      range P ≤ L ∧ Disjoint (range P) (ker cl) := by
  sorry

end HodgeConjecture.RealizationSquare

namespace HodgeConjecture.Specialization

open LinearMap

/-- Each specialization S i is invariant under its own operator T i.
The invariant tests detect E modulo the known classes. -/
theorem descent
    {Z V ι : Type*} {W : ι → Type*}
    [AddCommGroup Z] [Module ℚ Z] [AddCommGroup V] [Module ℚ V]
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℚ (W i)]
    (cl : Z →ₗ[ℚ] V) (B E : Submodule ℚ V)
    (S : ∀ i, V →ₗ[ℚ] W i) (T : ι → Module.End ℚ V)
    (known : B ≤ range cl)
    (invariant : ∀ i x, S i (T i x) = S i x)
    (detect : ∀ φ : Module.Dual ℚ V, (∀ i, φ.comp (T i) = φ) →
      (∀ x ∈ B, φ x = 0) → ∀ x ∈ E, φ x = 0)
    (lift : ∀ i, ker (S i) ≤ range cl) :
    E ≤ range cl := by
  sorry

end HodgeConjecture.Specialization
