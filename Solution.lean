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
  have h : T i x - x ∈ ker (S i) := by
    rw [mem_ker, map_sub, invariant, sub_self]
  exact sub_eq_zero.mp ((map_sub φ (T i x) x).symm.trans (vanishes _ (lift i h)))

end HodgeConjecture.Specialization
