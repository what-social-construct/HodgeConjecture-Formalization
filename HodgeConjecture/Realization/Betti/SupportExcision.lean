module

public import HodgeConjecture.Realization.Betti.PointPullback
public import HodgeConjecture.Realization.Betti.RelativeCochainsNaturality

/-!
# Excision for closed supports

Restriction to any open neighborhood of a closed support is bijective
on relative cohomology. This applies in particular to a closed graph
inside a chart. Pullback commutes with forgetting the support.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.SingularSupports

open CategoryTheory HomologicalComplex SingularSubcomplexes SingularSupportsPullback

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Pullback by a continuous map of complement pairs. -/
def supportPull (F : Set X) (G : Set Y) (g : C(X, Y))
    (h : ∀ z, g z ∈ G → z ∈ F) (m : ℕ) :
    Supported Y G m →ₗ[ℚ] Supported X F m :=
  pullback (TopCat.ofHom g) (F := F) (G := G) (fun z hz ↦ h z hz) m

theorem supportPull_comp (F : Set X) (G : Set Y) (H : Set Z) (g : C(X, Y)) (f : C(Y, Z))
    (hg : ∀ w, g w ∈ G → w ∈ F) (hf : ∀ w, f w ∈ H → w ∈ G) (m : ℕ) :
    (supportPull F G g hg m).comp (supportPull G H f hf m) =
      supportPull F H (f.comp g) (fun w h ↦ hg w (hf _ h)) m := by
  unfold supportPull pullback
  rw [← ModuleCat.hom_comp, ← homologyMap_comp]
  congr 2

/-- The excision isomorphism acts by the actual open inclusion. -/
theorem supportPull_open_bijective (F U : Set X) (hF : IsClosed F) (hU : IsOpen U)
    (h : F ⊆ U) (m : ℕ) :
    Function.Bijective (supportPull ((Subtype.val : U → X) ⁻¹' F) F
      (ContinuousMap.subtypeVal U) (fun _ hw ↦ hw) m) := by
  have cover : U ∪ Fᶜ = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ (Classical.em (x ∈ F)).imp_left (fun hx ↦ h hx)
  let e := RelativeExcision.excisionIso (space X) U Fᶜ hU hF.isOpen_compl cover m
  let i : RelativeCochains.complex
        (RelativeUnion.localBoundary (subsetSingular (space X) U) (boundary X F)) ≅
      RelativeCochains.complex (boundary U (Subtype.val ⁻¹' F)) :=
    RelativeCochains.pullbackIso (subsetSingularIso (space X) U).symm rfl
  have he : supportPull ((Subtype.val : U → X) ⁻¹' F) F (ContinuousMap.subtypeVal U)
      (fun _ hw ↦ hw) m = (e ≪≫ homologyMapIso i m).toLinearEquiv.toLinearMap := by
    unfold supportPull pullback e
    rw [Iso.toLinearMap_toLinearEquiv, Iso.trans_hom, RelativeExcision.excisionIso_hom,
      homologyMapIso_hom, ← homologyMap_comp]
    congr 2
  rw [he]
  exact (e ≪≫ homologyMapIso i m).toLinearEquiv.bijective

theorem supportPull_open_surjective (F U : Set X) (hF : IsClosed F) (hU : IsOpen U)
    (h : F ⊆ U) (m : ℕ) :
    Function.Surjective (supportPull ((Subtype.val : U → X) ⁻¹' F) F
      (ContinuousMap.subtypeVal U) (fun _ hw ↦ hw) m) :=
  (supportPull_open_bijective F U hF hU h m).surjective

/-- Forgetting the support commutes with the pullback of singular pairs. -/
theorem supportPull_forget (F : Set X) (G : Set Y) (g : C(X, Y))
    (h : ∀ z, g z ∈ G → z ∈ F) (m : ℕ) (u : Supported Y G m) :
    forget X F m (supportPull F G g h m u) =
      SingularCochains.cohomologyPullback (TopCat.ofHom g) m (forget Y G m u) :=
  congrArg (fun f ↦ f.hom u)
    (RelativeCochains.cohomologyPullback_forget (TopCat.toSSet.map (TopCat.ofHom g))
      (pairCondition (TopCat.ofHom g) (F := F) (G := G) (fun z hz ↦ h z hz)) m)

end HodgeConjecture.SingularSupports
