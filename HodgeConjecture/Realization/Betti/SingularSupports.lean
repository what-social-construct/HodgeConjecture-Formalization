module

public import HodgeConjecture.Realization.Betti.RelativeAdditivity
public import Mathlib.Data.Finset.Pi
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-!
# Original relative cohomology with specified supports

A support inclusion induces a map of relative pairs. The induced
cohomology maps give the sum for a disjoint closed decomposition.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace HodgeConjecture.SingularSupports

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite Simplicial

variable (X : Type) [TopologicalSpace X]

abbrev space : TopCat := TopCat.of X
abbrev singular : SSet := TopCat.toSSet.obj (space X)

/-- Original singular simplices contained in the actual support complement. -/
abbrev boundary (F : Set X) := SingularSubcomplexes.subsetSingular (space X) Fᶜ

/-- The original relative group of the actual complement pair. -/
abbrev Supported (F : Set X) (n : ℕ) := RelativeCochains.Cohomology (boundary X F) n

variable {F G H : Set X}

theorem extensionCondition (h : F ⊆ G) :
    boundary X G ≤ (boundary X F).preimage (𝟙 (singular X)) := by
  intro n σ hσ t hf
  exact hσ t (h hf)

/-- The original identity pullback of actual relative kernel complexes. -/
def extensionComplex (h : F ⊆ G) :
    RelativeCochains.complex (boundary X F) ⟶ RelativeCochains.complex (boundary X G) :=
  RelativeCochains.pullback (𝟙 (singular X)) (extensionCondition X h)

/-- Extend support along an actual set inclusion, using the original pair map. -/
def extension (h : F ⊆ G) (n : ℕ) : Supported X F n →ₗ[ℚ] Supported X G n :=
  (homologyMap (extensionComplex X h) n).hom

/-- Forget actual relative support by the original inclusion of cochains. -/
def forget (F : Set X) (n : ℕ) :
    Supported X F n →ₗ[ℚ] SingularCochains.Cohomology (space X) n :=
  (RelativeCochains.forget (boundary X F) n).hom

theorem extensionComplex_self (F : Set X) :
    extensionComplex X (Set.Subset.rfl : F ⊆ F) = 𝟙 _ := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro φ
  apply Subtype.ext
  rfl

theorem extension_self (F : Set X) (n : ℕ) :
    extension X (Set.Subset.rfl : F ⊆ F) n = LinearMap.id := by
  unfold extension
  rw [extensionComplex_self, homologyMap_id]
  rfl

theorem extensionComplex_trans (hFG : F ⊆ G) (hGH : G ⊆ H) :
    extensionComplex X hFG ≫ extensionComplex X hGH = extensionComplex X (hFG.trans hGH) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro φ
  apply Subtype.ext
  rfl

theorem extension_trans (hFG : F ⊆ G) (hGH : G ⊆ H) (n : ℕ) :
    (extension X hGH n).comp (extension X hFG n) =
      extension X (hFG.trans hGH) n := by
  change (homologyMap (extensionComplex X hFG) n ≫
    homologyMap (extensionComplex X hGH) n).hom = _
  rw [← homologyMap_comp, extensionComplex_trans]
  rfl

theorem extensionComplex_forget (h : F ⊆ G) :
    extensionComplex X h ≫ RelativeCochains.inclusion (boundary X G) =
      RelativeCochains.inclusion (boundary X F) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro φ
  rfl

theorem extension_forget (h : F ⊆ G) (n : ℕ) :
    (forget X G n).comp (extension X h n) = forget X F n := by
  change (homologyMap (extensionComplex X h) n ≫
    homologyMap (RelativeCochains.inclusion (boundary X G)) n).hom = _
  rw [← homologyMap_comp, extensionComplex_forget]
  rfl

/-- Equal actual supports give the original identity pair equivalence. -/
def equalityEquiv (h : F = G) (n : ℕ) : Supported X F n ≃ₗ[ℚ] Supported X G n := by
  subst G
  exact LinearEquiv.refl ℚ _

theorem equalityEquiv_toLinearMap (h : F = G) (n : ℕ) :
    (equalityEquiv X h n).toLinearMap = extension X h.le n := by
  subst G
  exact (extension_self X F n).symm

theorem empty_cochain_subsingleton (n : ℕ) :
    Subsingleton (RelativeCochains.Cochain (boundary X ∅) n) := by
  constructor
  intro φ ψ
  apply Subtype.ext
  funext σ
  have hσ : σ ∈ (boundary X (∅ : Set X)).obj (op ⦋n⦌) := by
    intro t
    simp
  exact (RelativeCochains.cochain_vanish (boundary X ∅) n φ ⟨σ, hσ⟩).trans
    (RelativeCochains.cochain_vanish (boundary X ∅) n ψ ⟨σ, hσ⟩).symm

theorem empty_isZero (n : ℕ) : IsZero (Supported X ∅ n) := by
  apply ShortComplex.isZero_homology_of_isZero_X₂
  change IsZero (ModuleCat.of ℚ (RelativeCochains.Cochain (boundary X ∅) n))
  exact ModuleCat.isZero_iff_subsingleton.mpr (empty_cochain_subsingleton X n)

theorem empty_eq_zero (n : ℕ) (z : Supported X ∅ n) : z = 0 :=
  (ModuleCat.isZero_iff_subsingleton.mp (empty_isZero X n)).elim z 0

/-- Literal equality of boundary subcomplexes retains the original extension sum. -/
theorem relativeBinary_bijective_of_eq (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hcover : U ∪ V = Set.univ) (C : (singular X).Subcomplex)
    (hC : C = SingularSubcomplexes.subsetSingular (space X) (U ∩ V))
    (hCU : C ≤ SingularSubcomplexes.subsetSingular (space X) U)
    (hCV : C ≤ SingularSubcomplexes.subsetSingular (space X) V) (n : ℕ) :
    Function.Bijective
      (((homologyMap (RelativeAdditivity.extension C
          (SingularSubcomplexes.subsetSingular (space X) U) hCU) n).hom).coprod
        ((homologyMap (RelativeAdditivity.extension C
          (SingularSubcomplexes.subsetSingular (space X) V) hCV) n).hom)) := by
  subst C
  exact RelativeAdditivity.sumMap_bijective (space X) U V hU hV hcover n

end HodgeConjecture.SingularSupports

end
