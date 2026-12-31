module

public import Solution

/-!
# Reflection along a cyclic specialization kernel

A dual coordinate equal to one on the generator gives a linear reflection.
No geometric monodromy action is assumed or constructed here.
-/

@[expose] public section

set_option autoImplicit false

namespace HodgeConjecture.Specialization

open LinearMap

/-- A reflection reversing a kernel generator has the full kernel as its
space of signed differences. The ambient space may be infinite dimensional. -/
theorem exists_vanishingReflection {V W : Type*}
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (S : V →ₗ[ℚ] W) (u : V)
    (hk : ker S = Submodule.span ℚ {u}) :
    ∃ T : Module.End ℚ V, T u = -u ∧ Function.Involutive T ∧
      (∀ x, S (T x) = S x) ∧ range (aVanishingCycle LinearMap.id T) = ker S := by
  by_cases hu : u = 0
  · subst u
    refine ⟨LinearMap.id, by simp, fun _ ↦ rfl, fun _ ↦ rfl, ?_⟩
    simp [aVanishingCycle, hk]
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one ℚ hu
  let T : Module.End ℚ V := LinearMap.id - l.smulRight (u + u)
  have ht (x : V) : T x = x - l x • (u + u) := rfl
  have hneg : T u = -u := by
    rw [ht, hl, one_smul, sub_add_eq_sub_sub, sub_self, zero_sub]
  have hS : S u = 0 := by
    rw [← mem_ker, hk]
    exact Submodule.subset_span (Set.mem_singleton _)
  have hfix (x : V) : S (T x) = S x := by
    rw [ht, map_sub, map_smul, map_add, hS, add_zero, smul_zero, sub_zero]
  refine ⟨T, hneg, ?_, hfix, le_antisymm ?_ ?_⟩
  · intro x
    rw [ht, ht, map_sub, map_smul, map_add, hl, smul_eq_mul, mul_add, mul_one,
      sub_add_eq_sub_sub, sub_self, zero_sub, neg_smul, sub_neg_eq_add, sub_add_cancel]
  · rintro _ ⟨x, rfl⟩
    exact aVanishingCycle_mem_ker LinearMap.id T S hfix x
  · rw [hk]
    apply (Submodule.span_singleton_le_iff_mem _ _).mpr
    apply (Submodule.smul_mem_iff _ (by decide : (-2 : ℚ) ≠ 0)).mp
    exact ⟨u, by rw [aVanishingCycle, sub_apply, id_apply, hneg, neg_smul, two_smul,
      neg_add_rev, sub_eq_add_neg]⟩

end HodgeConjecture.Specialization
