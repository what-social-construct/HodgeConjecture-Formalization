module

public import HodgeConjecture.Correspondence.RulingNormalization

/-!
# Relative equality by the action on the boundary

In the quadric bundle of §9, exchange on the target acts trivially on
classes supported over the discriminant. This makes restriction faithful
on the negative part, even when restriction has a kernel.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace HodgeConjecture.Incidence

open CategoryTheory CategoryTheory.Preadditive

variable {C : Type*} [Category* C] [Preadditive C] [Linear ℚ C] {T X : C}
  {M : Type*} [AddCommGroup M] [Module ℚ M]

/-- Restriction detects the summand on which the sign projector acts as
the identity, provided target exchange fixes every class in the kernel. -/
theorem sign_ext (σ : X ⟶ X) (r : (X ⟶ X) →ₗ[ℚ] M)
    (fixed : ∀ b, r b = 0 → b ≫ σ = b)
    (e f : X ⟶ X) (he : e ≫ sign σ = e) (hf : f ≫ sign σ = f)
    (agree : r e = r f) : e = f := by
  have h := fixed (e - f) (by rw [map_sub, agree, sub_self])
  have hz : (e - f) ≫ sign σ = 0 := by
    rw [sign, Linear.comp_smul, comp_sub, Category.comp_id, h, sub_self, smul_zero]
  rwa [sub_comp, he, hf, sub_eq_zero] at hz

/-- Compare the surface incidence formula with the graph sign projector.
Equivariance of the forward incidence alone puts it in the negative part. -/
theorem surface_eq_sign (τ : T ⟶ T) (σ : X ⟶ X)
    (ht : τ ≫ τ = 𝟙 T) (hs : σ ≫ σ = 𝟙 X)
    (I : T ⟶ X) (J : X ⟶ T) (equiv : I ≫ σ = τ ≫ I)
    (r : (X ⟶ X) →ₗ[ℚ] M) (fixed : ∀ b, r b = 0 → b ≫ σ = b)
    (agree : r (-(J ≫ sign τ ≫ I)) = r (sign σ)) :
    -(J ≫ sign τ ≫ I) = sign σ := by
  apply sign_ext σ r fixed _ _ _ (sign_idem σ hs) agree
  have h : I ≫ sign σ = sign τ ≫ I := by
    rw [sign, sign, Linear.comp_smul, Linear.smul_comp, comp_sub, sub_comp,
      Category.comp_id, Category.id_comp, equiv]
  rw [neg_comp, Category.assoc, Category.assoc, h, ← Category.assoc (sign τ),
    sign_idem τ ht]

end HodgeConjecture.Incidence
