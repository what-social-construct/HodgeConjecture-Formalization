module

public import HodgeConjecture.LinearAlgebra.ReflectionProjector
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Transfer of the negative eigenspace through a common resolution

The two splittings model the maps `(b*, b_*)` and `(j_* p*, -p_* j*)`.
Equivariance and the fixed action on each complementary summand are inputs.
The identities hold for endomorphisms in general. For involutions the
normalized differences are idempotents.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace HodgeConjecture.BlowupTransfer

open Specialization Module.End

variable {U V W : Type*} [AddCommGroup U] [Module ℚ U]
  [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

/-- An equivariant retract whose complementary summand is fixed pointwise. -/
structure Splitting (s : Module.End ℚ U) (u : Module.End ℚ W) where
  incl : U →ₗ[ℚ] W
  proj : W →ₗ[ℚ] U
  left_inv : Function.LeftInverse proj incl
  incl_commutes : ∀ x, u (incl x) = incl (s x)
  proj_commutes : ∀ w, s (proj w) = proj (u w)
  fixed : ∀ w, u (w - incl (proj w)) = w - incl (proj w)

variable {s : Module.End ℚ U} {t : Module.End ℚ V} {u : Module.End ℚ W}
  (X : Splitting s u) (Y : Splitting t u)

/-- The fixed part contributes zero to the normalized difference. -/
theorem incl_sign_proj (w : W) :
    X.incl (signProjector s (X.proj w)) = signProjector u w := by
  have h := X.fixed w
  rw [map_sub, X.incl_commutes, sub_eq_sub_iff_sub_eq_sub] at h
  simp only [signProjector, aVanishingCycle, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.id_apply, map_smul, map_sub, h]

/-- Transporting the sign projector through the other retract recovers
the original one. Exchanging the two splittings gives the reverse formula. -/
theorem transfer_sign (x : U) :
    X.proj (Y.incl (signProjector t (Y.proj (X.incl x)))) = signProjector s x := by
  rw [incl_sign_proj, ← incl_sign_proj X, X.left_inv, X.left_inv]

theorem transfer_neg (x : U) (hx : s x = -x) :
    t (Y.proj (X.incl x)) = -Y.proj (X.incl x) := by
  rw [Y.proj_commutes, X.incl_commutes, hx, map_neg, map_neg]

private theorem sign_of_neg (x : U) (hx : s x = -x) : signProjector s x = x := by
  change (-(1 / 2) : ℚ) • (s x - x) = x
  rw [hx, sub_eq_add_neg, ← two_smul ℚ, smul_smul, neg_mul,
    div_mul_cancel₀ _ (two_ne_zero : (2 : ℚ) ≠ 0), neg_one_smul, neg_neg]

/-- The two transfers are inverse on anti-invariant vectors. -/
theorem transfer_inverse (x : U) (hx : s x = -x) :
    X.proj (Y.incl (Y.proj (X.incl x))) = x := by
  have h := transfer_sign X Y x
  rwa [sign_of_neg _ (transfer_neg X Y x hx), sign_of_neg x hx] at h

theorem neg_of_mem (x : s.eigenspace (-1)) : s x = -x.val := by
  simpa only [mem_eigenspace_iff, neg_one_smul] using x.property

/-- The negative eigenspaces are identified by inclusion into the common
space followed by projection to the other summand. -/
def minusEquiv : s.eigenspace (-1) ≃ₗ[ℚ] t.eigenspace (-1) where
  toFun x := ⟨Y.proj (X.incl x), by
    rw [mem_eigenspace_iff, neg_one_smul]
    exact transfer_neg X Y x (neg_of_mem x)⟩
  invFun y := ⟨X.proj (Y.incl y), by
    rw [mem_eigenspace_iff, neg_one_smul]
    exact transfer_neg Y X y (neg_of_mem y)⟩
  left_inv x := Subtype.ext (transfer_inverse X Y x (neg_of_mem x))
  right_inv y := Subtype.ext (transfer_inverse Y X y (neg_of_mem y))
  map_add' x y := Subtype.ext (map_add (Y.proj.comp X.incl) x.val y.val)
  map_smul' r x := Subtype.ext (map_smul (Y.proj.comp X.incl) r x.val)

@[simp] theorem minusEquiv_apply (x : s.eigenspace (-1)) :
    (minusEquiv X Y x).val = Y.proj (X.incl x) := rfl

@[simp] theorem minusEquiv_symm_apply (y : t.eigenspace (-1)) :
    ((minusEquiv X Y).symm y).val = X.proj (Y.incl y) := rfl

end HodgeConjecture.BlowupTransfer
