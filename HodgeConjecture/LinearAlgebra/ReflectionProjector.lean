module

public import HodgeConjecture.LinearAlgebra.VanishingReflection

/-!
# The sign projector of a linear involution

The signed difference uses the second map minus the first. Multiplying
by negative one half gives the projection onto the negative eigenspace.
-/

@[expose] public section

set_option autoImplicit false

namespace HodgeConjecture.Specialization

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- The normalized signed difference of the identity and `T`. -/
def signProjector (T : Module.End ℚ V) : Module.End ℚ V :=
  (-(1 / 2) : ℚ) • aVanishingCycle LinearMap.id T

theorem signProjector_idempotent (T : Module.End ℚ V) (hT : Function.Involutive T) :
    IsIdempotentElem (signProjector T) := by
  apply LinearMap.ext
  intro x
  have hneg : T (signProjector T x) = -signProjector T x := by
    rw [signProjector, LinearMap.smul_apply, aVanishingCycle, LinearMap.sub_apply,
      LinearMap.id_apply, map_smul, map_sub, hT, ← neg_sub (T x) x, smul_neg]
  change (-(1 / 2) : ℚ) • (T (signProjector T x) - signProjector T x) = signProjector T x
  rw [hneg, sub_eq_add_neg, ← two_smul ℚ, smul_smul,
    neg_mul, div_mul_cancel₀ _ (two_ne_zero : (2 : ℚ) ≠ 0), neg_one_smul, neg_neg]

theorem range_signProjector (T : Module.End ℚ V) :
    LinearMap.range (signProjector T) = LinearMap.range (aVanishingCycle LinearMap.id T) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    exact Submodule.smul_mem _ (-(1 / 2) : ℚ) ⟨x, rfl⟩
  · rintro _ ⟨x, rfl⟩
    have h : (-(1 / 2) : ℚ) ≠ 0 := neg_ne_zero.mpr (div_ne_zero one_ne_zero two_ne_zero)
    apply (Submodule.smul_mem_iff _ h).mp
    exact ⟨x, rfl⟩

end HodgeConjecture.Specialization
