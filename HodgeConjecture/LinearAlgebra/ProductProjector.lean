module

public import Mathlib.Algebra.Ring.Idempotent
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# A projector from a self-product

The composition rule and the realization rule for products are separate
hypotheses. The calculation works in a noncommutative algebra.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace HodgeConjecture.ProductProjector

variable {A R : Type*} [AddCommGroup A] [Module ℚ A] [Ring R] [Algebra ℚ R]
  (p : A →ₗ[ℚ] A →ₗ[ℚ] R) (deg : A →ₗ[ℚ] Module.Dual ℚ A)

def projector (z : A) : R := (deg z z)⁻¹ • p z z

theorem projector_smul (z : A) (t : ℚ) (ht : t ≠ 0) :
    projector p deg (t • z) = projector p deg z := by
  simp only [projector, map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [mul_inv_rev, mul_smul, inv_smul_smul₀ ht, mul_inv_rev, mul_smul, inv_smul_smul₀ ht]

@[simp] theorem projector_neg (z : A) : projector p deg (-z) = projector p deg z := by
  simp [projector]

section Composition

variable (comp : ∀ a b c d, p a b * p c d = (deg b c) • p a d)
  (z : A) (hz : deg z z ≠ 0)

include comp hz

theorem projector_idempotent : IsIdempotentElem (projector p deg z) := by
  rw [IsIdempotentElem, projector, smul_mul_assoc, mul_smul_comm, comp, inv_smul_smul₀ hz]

theorem reflection_sq : (1 - 2 * projector p deg z) ^ 2 = 1 := by
  let e := projector p deg z
  have he : e * e = e := projector_idempotent p deg comp z hz
  have hn : (1 - (e + e)) * e = -e := by
    rw [sub_mul, one_mul, add_mul, he, ← sub_sub, sub_self, zero_sub]
  change (1 - 2 * e) ^ 2 = 1
  rw [two_mul, pow_two, mul_sub, mul_one, mul_add, hn, ← neg_add, sub_neg_eq_add, sub_add_cancel]

end Composition

theorem projector_action {V : Type*} [AddCommGroup V] [Module ℚ V]
    (act : R →ₗ[ℚ] Module.End ℚ V) (cl : A →ₗ[ℚ] V) (read : A →ₗ[ℚ] Module.Dual ℚ V)
    (action : ∀ a b x, act (p a b) x = (read b x) • cl a) (z : A) (x : V) :
    act (projector p deg z) x = (read z x / deg z z) • cl z := by
  rw [projector, map_smul, LinearMap.smul_apply, action, smul_smul, div_eq_mul_inv, mul_comm]

end HodgeConjecture.ProductProjector
