module

public import HodgeConjecture.Realization.Betti.SingularSupports

@[expose] public section

/-!
# Pullback and extension in cohomology with supports
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace HodgeConjecture.SingularSupportsPullback

open CategoryTheory HomologicalComplex Opposite Simplicial
open scoped BigOperators

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem complementCondition (f : SingularSupports.space X ⟶ SingularSupports.space Y)
    {F : Set X} {G : Set Y} (h : f ⁻¹' G ⊆ F) : Set.MapsTo f Fᶜ Gᶜ := by
  intro x hx hfx
  exact hx (h hfx)

/-- The support preimage condition induces the original actual simplicial pair condition. -/
theorem pairCondition (f : SingularSupports.space X ⟶ SingularSupports.space Y)
    {F : Set X} {G : Set Y} (h : f ⁻¹' G ⊆ F) :
    SingularSupports.boundary X F ≤
      (SingularSupports.boundary Y G).preimage (TopCat.toSSet.map f) := by
  intro n σ hσ t
  exact complementCondition f h (hσ t)

/-- Original relative cochain pullback along the supplied continuous map. -/
def pullbackComplex (f : SingularSupports.space X ⟶ SingularSupports.space Y)
    {F : Set X} {G : Set Y} (h : f ⁻¹' G ⊆ F) :
    RelativeCochains.complex (SingularSupports.boundary Y G) ⟶
      RelativeCochains.complex (SingularSupports.boundary X F) :=
  RelativeCochains.pullback (TopCat.toSSet.map f) (pairCondition f h)

/-- Native supported cohomology map induced by that same relative cochain pullback. -/
def pullback (f : SingularSupports.space X ⟶ SingularSupports.space Y)
    {F : Set X} {G : Set Y} (h : f ⁻¹' G ⊆ F) (n : ℕ) :
    SingularSupports.Supported Y G n →ₗ[ℚ] SingularSupports.Supported X F n :=
  (homologyMap (pullbackComplex f h) n).hom

/-- Support extension and actual pullback commute on the original relative functions. -/
theorem extensionComplex_naturality
    (f : SingularSupports.space X ⟶ SingularSupports.space Y)
    {F₁ F₂ : Set X} {G₁ G₂ : Set Y}
    (hF : F₁ ⊆ F₂) (hG : G₁ ⊆ G₂)
    (h₁ : f ⁻¹' G₁ ⊆ F₁) (h₂ : f ⁻¹' G₂ ⊆ F₂) :
    SingularSupports.extensionComplex Y hG ≫ pullbackComplex f h₂ =
      pullbackComplex f h₁ ≫ SingularSupports.extensionComplex X hF := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro φ
  apply Subtype.ext
  rfl

theorem extension_naturality
    (f : SingularSupports.space X ⟶ SingularSupports.space Y)
    {F₁ F₂ : Set X} {G₁ G₂ : Set Y}
    (hF : F₁ ⊆ F₂) (hG : G₁ ⊆ G₂)
    (h₁ : f ⁻¹' G₁ ⊆ F₁) (h₂ : f ⁻¹' G₂ ⊆ F₂) (n : ℕ) :
    (pullback f h₂ n).comp (SingularSupports.extension Y hG n) =
      (SingularSupports.extension X hF n).comp (pullback f h₁ n) := by
  change (homologyMap (SingularSupports.extensionComplex Y hG) n ≫
    homologyMap (pullbackComplex f h₂) n).hom =
      (homologyMap (pullbackComplex f h₁) n ≫
        homologyMap (SingularSupports.extensionComplex X hF) n).hom
  rw [← homologyMap_comp, ← homologyMap_comp,
    extensionComplex_naturality f hF hG h₁ h₂]

end HodgeConjecture.SingularSupportsPullback

end
