module

public import Solution

/-!
# Reflection normalized by a separating functional

A detected cycle supplies the direction of reflection. Normalizing by
its reading fixes the known classes and gives an explicit lift of the
signed difference at the target class itself.
-/

public section

set_option autoImplicit false

namespace HodgeConjecture.Specialization

theorem exists_separatorReflection {V A U : Type*}
    [AddCommGroup V] [Module ℚ V] [AddCommGroup A] [Module ℚ A]
    [AddCommGroup U] [Module ℚ U]
    (cl : A →ₗ[ℚ] V) (S : V →ₗ[ℚ] U) (E B : Submodule ℚ V)
    (φ : Module.Dual ℚ V) (α : V) (z : A)
    (hφB : ∀ b ∈ B, φ b = 0) (hα : φ α ≠ 0)
    (hz : cl z ∈ E) (hφz : φ (cl z) ≠ 0) (hs : S (cl z) = 0) :
    ∃ T : Module.End ℚ V, Function.Involutive T ∧ T (cl z) = -cl z ∧
      (∀ b ∈ B, T b = b) ∧ (∀ x ∈ E, T x ∈ E) ∧ (∀ x, S (T x) = S x) ∧
      aVanishingCycle LinearMap.id T α = cl ((-2 * (φ α / φ (cl z))) • z) ∧
      φ (aVanishingCycle LinearMap.id T α) = -2 * φ α ∧
      φ (aVanishingCycle LinearMap.id T α) ≠ 0 := by
  let l : Module.Dual ℚ V := (-2 : ℚ) • ((φ (cl z))⁻¹ • φ)
  let T : Module.End ℚ V := LinearMap.id + l.smulRight (cl z)
  have ht (x : V) : T x = x + (-2 * (φ x / φ (cl z))) • cl z := by
    simp only [T, l, LinearMap.add_apply, LinearMap.id_apply, LinearMap.smulRight_apply,
      LinearMap.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm (φ x)]
  have hneg : T (cl z) = -cl z := by
    rw [ht, div_self hφz, mul_one, neg_smul, two_smul, ← sub_eq_add_neg,
      sub_add_eq_sub_sub, sub_self, zero_sub]
  have hd : aVanishingCycle LinearMap.id T α = cl ((-2 * (φ α / φ (cl z))) • z) := by
    rw [aVanishingCycle, LinearMap.sub_apply, LinearMap.id_apply, ht, add_sub_cancel_left,
      map_smul]
  have he : φ (aVanishingCycle LinearMap.id T α) = -2 * φ α := by
    rw [hd, map_smul, map_smul, smul_eq_mul, mul_assoc, div_mul_cancel₀ _ hφz]
  refine ⟨T, ?_, hneg, ?_, ?_, ?_, hd, he, he ▸ ?_⟩
  · intro x
    rw [ht x, map_add, map_smul, hneg, ht, smul_neg, add_neg_cancel_right]
  · intro b hb
    rw [ht, hφB b hb, zero_div, mul_zero, zero_smul, add_zero]
  · intro x hx
    rw [ht]
    exact E.add_mem hx (E.smul_mem _ hz)
  · intro x
    rw [ht, map_add, map_smul, hs, smul_zero, add_zero]
  · exact mul_ne_zero (neg_ne_zero.mpr two_ne_zero) hα

end HodgeConjecture.Specialization
