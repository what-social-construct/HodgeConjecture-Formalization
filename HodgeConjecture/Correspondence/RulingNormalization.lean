module

public import HodgeConjecture.Correspondence.IncidenceExtension
public import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.Tactic.Module
public import Mathlib.Algebra.Module.Rat
public import Mathlib.Algebra.Field.Rat

/-!
# Normalization on the ruling cover

The incidence of a single ruling on each sheet and the signed difference
have different Gram factors. We derive the latter from the two intersection
numbers. All identities take place before realization.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace HodgeConjecture.Incidence

open CategoryTheory CategoryTheory.Preadditive

variable {C : Type*} [Category* C] [Preadditive C] [Linear ℚ C] {T X : C}

def sign (σ : T ⟶ T) : T ⟶ T := (1 / 2 : ℚ) • (𝟙 T - σ)

variable (σ : T ⟶ T) (hσ : σ ≫ σ = 𝟙 T)

include hσ in
theorem sign_idem : sign σ ≫ sign σ = sign σ := by
  simp only [sign, Linear.smul_comp, Linear.comp_smul, sub_comp, comp_sub,
    Category.id_comp, Category.comp_id, hσ]
  module

/-- For a single middle cycle, factoring through an unprojected
parameter gives the usual normalization by its degree. -/
def single (A : T ⟶ X) (B : X ⟶ T) (s : ℚ) (hs : s ≠ 0)
    (h : A ≫ B = s • 𝟙 T) : Factor T X where
  p := 𝟙 T
  A := A
  B := s⁻¹ • B
  idem := Category.id_comp _
  norm := by rw [Category.id_comp, Category.comp_id, Linear.comp_smul, h, inv_smul_smul₀ hs]

/-- For the two opposite columns the Gram matrix is twice the
self-intersection times the sign projector. -/
def signed (σ : T ⟶ T) (hσ : σ ≫ σ = 𝟙 T)
    (A : T ⟶ X) (B : X ⟶ T) (s : ℚ) (hs : s ≠ 0)
    (h : A ≫ B = (2 * s) • sign σ) : Factor T X where
  p := sign σ
  A := A
  B := (2 * s)⁻¹ • B
  idem := sign_idem σ hσ
  norm := by
    rw [← Category.assoc A, Linear.comp_smul, h,
      inv_smul_smul₀ (mul_ne_zero (by decide : (2 : ℚ) ≠ 0) hs), sign_idem σ hσ, sign_idem σ hσ]

variable (I : T ⟶ X) (J : X ⟶ T) (a b : ℚ)
  (pairing : I ≫ J = a • 𝟙 T + b • σ)

include hσ pairing in
/-- The sheet intersections are a on the diagonal and b off it.
The difference has square s = 2(a-b). -/
theorem signed_pairing :
    (I - σ ≫ I) ≫ (J - J ≫ σ) = (2 * (2 * (a - b))) • sign σ := by
  have h : I ≫ J ≫ σ = a • σ + b • 𝟙 T := by
    rw [← Category.assoc, pairing, add_comp, Linear.smul_comp, Linear.smul_comp,
      Category.id_comp, hσ]
  rw [sub_comp, Category.assoc, comp_sub, h, pairing]
  simp only [comp_sub, comp_add, Linear.comp_smul, Category.comp_id, hσ, sign]
  module

/-- Start with the two incidence arrows and their ordinary sheet pairing. -/
def ofRulings (σ : T ⟶ T) (hσ : σ ≫ σ = 𝟙 T)
    (I : T ⟶ X) (J : X ⟶ T) (a b : ℚ)
    (pairing : I ≫ J = a • 𝟙 T + b • σ) (hne : a ≠ b) : Factor T X :=
  signed σ hσ (I - σ ≫ I) (J - J ≫ σ) (2 * (a - b))
    (mul_ne_zero (by decide : (2 : ℚ) ≠ 0) (sub_ne_zero.mpr hne))
    (signed_pairing σ hσ I J a b pairing)

/-- For lines on a quadric surface the self-intersection is zero and
the opposite intersection is one. Thus the reverse arrow is the
negative transpose on the sign summand of the cover. -/
def surface (σ : T ⟶ T) (hσ : σ ≫ σ = 𝟙 T)
    (I : T ⟶ X) (J : X ⟶ T) (h : I ≫ J = σ) : Factor T X :=
  ofRulings σ hσ I J 0 1 (by simp [h]) zero_ne_one

include hσ in
theorem surface_projector (h : I ≫ J = σ) :
    (surface σ hσ I J h).projector = -(J ≫ sign σ ≫ I) := by
  have hI : I - σ ≫ I = (2 : ℚ) • (sign σ ≫ I) := by
    rw [sign, Linear.smul_comp, sub_comp, Category.id_comp]
    module
  have hJ : J - J ≫ σ = (2 : ℚ) • (J ≫ sign σ) := by
    rw [sign, Linear.comp_smul, comp_sub, Category.comp_id]
    module
  change ((2 * (2 * (0 - 1)) : ℚ)⁻¹ • (J - J ≫ σ)) ≫ sign σ ≫ (I - σ ≫ I) = _
  have he : sign σ ≫ sign σ ≫ I = sign σ ≫ I := by
    rw [← Category.assoc, sign_idem σ hσ]
  rw [hI, hJ]
  simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc, he]
  module

end HodgeConjecture.Incidence
