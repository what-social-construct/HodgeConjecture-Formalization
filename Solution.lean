module

public import HodgeConjecture.LinearAlgebra.RealizationSquare
public import HodgeConjecture.LinearAlgebra.ProjectedLift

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

/-- The projected image consists exactly of the represented classes in
the target summand. No surjectivity of the horizontal map is assumed. -/
theorem map_range_of_commutes (cl : A →ₗ[ℚ] V) (P : Module.End ℚ A)
    (Q : Module.End ℚ V) (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q)
    (commutes : ∀ a, cl (P a) = Q (cl a)) :
    (range P).map cl = range Q ⊓ range cl := by
  exact (RealizationSquare.mk P Q hP hQ commutes).map_range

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
  exact (RealizationSquare.mk P Q hP hQ commutes).coverage_iff E stable

end HodgeConjecture.RealizationSquare

namespace HodgeConjecture.Specialization

open LinearMap

section SignedDifference

variable {K U V W : Type*} [Field K]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- The signed difference, with the convention second ruling minus first.
The two classes agree after specialization but can differ beforehand. -/
def aVanishingCycle (first second : U →ₗ[K] V) : U →ₗ[K] V :=
  second - first

/-- Equal specializations put the signed difference in the kernel. -/
theorem aVanishingCycle_mem_ker (first second : U →ₗ[K] V) (S : V →ₗ[K] W)
    (h : ∀ x, S (second x) = S (first x)) (x : U) :
    aVanishingCycle first second x ∈ ker S := by
  rw [mem_ker, aVanishingCycle, sub_apply, map_sub, h, sub_self]

end SignedDifference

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
  -- A functional killing algebraic classes cannot see any displacement.
  rw [← Subspace.dualAnnihilator_le_dualAnnihilator_iff]
  intro φ hφ
  have vanishes := (Submodule.mem_dualAnnihilator φ).mp hφ
  apply (Submodule.mem_dualAnnihilator φ).mpr
  apply detect φ _ (fun x hx ↦ vanishes x (known hx))
  intro i
  apply LinearMap.ext
  intro x
  have h : T i x - x ∈ ker (S i) :=
    aVanishingCycle_mem_ker (LinearMap.id : V →ₗ[ℚ] V) (T i) (S i) (invariant i) x
  exact sub_eq_zero.mp ((map_sub φ (T i x) x).symm.trans (vanishes _ (lift i h)))

end HodgeConjecture.Specialization
