module

public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Lifting a target subspace from specialization data

The known subspace B and each vanishing space have algebraic lifts.
Every dual test fixed by all the operators and zero on B must vanish
on the prescribed subspace E. No finite dimension or group action is needed.
-/

@[expose] public section

set_option autoImplicit false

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
