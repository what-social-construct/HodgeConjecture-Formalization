module

public import HodgeConjecture.Realization.Betti.SingularSupports
public import HodgeConjecture.Realization.Betti.SingularMayerVietorisMaps
public import HodgeConjecture.Realization.Betti.SingularDegreeZeroNaturality
public import HodgeConjecture.Realization.Betti.SingularContractible
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Point support in degrees zero and one

The punctured complex coordinate space is path connected in every
positive complex dimension. Restriction preserves the constant H⁰
coordinate, so the first two relative groups vanish by the pair sequence.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.SingularSupports

open CategoryTheory CategoryTheory.Limits HomologicalComplex SingularMayerVietoris SingularSubcomplexes

/-- Evaluation at a common point identifies restriction with the identity on ℚ. -/
theorem restrict_zero_isIso (X : Type) [TopologicalSpace X] (F : Set X)
    [PathConnectedSpace X] [PathConnectedSpace ↥(Fᶜ)] :
    IsIso (RelativeCochains.restrictCohomology (boundary X F) 0) := by
  obtain ⟨x⟩ : Nonempty ↥(Fᶜ) := inferInstance
  let e := (SingularCochains.cohomologyZeroIso X).toLinearEquiv.trans
    (SingularDegreeZero.equivConstants X x.val).toLinearEquiv
  let e' := (chartCohomologyIso (space X) Fᶜ 0).toLinearEquiv.trans
    ((SingularCochains.cohomologyZeroIso ↥(Fᶜ)).toLinearEquiv.trans
      (SingularDegreeZero.equivConstants ↥(Fᶜ) x).toLinearEquiv)
  let r := RelativeCochains.restrictCohomology (boundary X F) 0
  have hr : r ≫ (chartCohomologyIso (space X) Fᶜ 0).hom =
      SingularCochains.cohomologyPullback (subsetInclusion (space X) Fᶜ) 0 := by
    unfold r
    rw [RelativeCochains.restrictCohomology, chartCohomologyIso_hom,
      ← homologyMap_comp, RelativeCochains.restriction, ← SubcomplexCochains.pullback_comp]
    rfl
  have he : e' ∘ r = e := by
    funext z
    change SingularDegreeZero.eval _ ((SingularCochains.cohomologyZeroIso ↥(Fᶜ)).hom
      ((r ≫ (chartCohomologyIso (space X) Fᶜ 0).hom) z)) x = _
    rw [hr]
    exact congrArg (fun a ↦ SingularDegreeZero.eval _ a x)
      (SingularDegreeZeroNaturality.cohomologyZeroIso_pullback
        (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(Fᶜ), X)) z)
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  apply (e'.bijective.of_comp_iff' r).mp
  rw [he]
  exact e.bijective

/-- A path-connected complement in a contractible ambient space has
vanishing relative cohomology through degree one. -/
theorem supported_low (X : Type) [TopologicalSpace X] (F : Set X)
    [ContractibleSpace X] [PathConnectedSpace ↥(Fᶜ)] (m : ℕ) (hm : m ≤ 1) :
    Subsingleton (Supported X F m) := by
  let B := boundary X F
  have : IsIso (RelativeCochains.restrictCohomology B 0) := restrict_zero_isIso X F
  match m with
  | 0 =>
    have : Mono ((RelativeCochains.inclusion B).f 0) :=
      (RelativeCochains.shortComplex_degreewise_shortExact B 0).mono_f
    have hi : Mono (RelativeCochains.forget B 0) :=
      mono_homologyMap_of_mono_of_not_rel _ 0 (by intro i; simp)
    have hz : RelativeCochains.forget B 0 = 0 := by
      rw [← cancel_mono (RelativeCochains.restrictCohomology B 0), zero_comp]
      exact (RelativeCochains.pairSequence B 0).zero
    refine ⟨fun a b ↦ (ModuleCat.mono_iff_injective _).mp hi ?_⟩
    rw [hz]
    rfl
  | 1 =>
    have hz : RelativeCochains.connecting B 0 = 0 := by
      rw [← cancel_epi (RelativeCochains.restrictCohomology B 0), comp_zero]
      exact (RelativeCochains.intersectionSequence B 0).zero
    have hi : Mono (RelativeCochains.forget B 1) :=
      (RelativeCochains.unionSequence_exact B 0).mono_g hz
    exact ⟨fun a b ↦ (ModuleCat.mono_iff_injective _).mp hi
      ((ModuleCat.isZero_iff_subsingleton.mp
        (SingularContractible.isZero_cohomology X 1 (by decide))).elim _ _)⟩
  | _ + 2 => omega

theorem point_low (d m : ℕ) (hm : m ≤ 1) :
    Subsingleton (Supported (Fin (d + 1) → ℂ) {0} m) := by
  have hd : 1 < Module.finrank ℝ (Fin (d + 1) → ℂ) := by
    rw [Module.finrank_pi_fintype]
    simp only [Complex.finrank_real_complex, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    omega
  have : PathConnectedSpace ↥({(0 : Fin (d + 1) → ℂ)}ᶜ : Set (Fin (d + 1) → ℂ)) :=
    isPathConnected_iff_pathConnectedSpace.mp
      (isPathConnected_compl_singleton_of_one_lt_rank (Module.one_lt_rank_of_one_lt_finrank hd) 0)
  exact supported_low _ _ m hm

end HodgeConjecture.SingularSupports
