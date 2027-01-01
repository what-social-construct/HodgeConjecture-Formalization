module

public import HodgeConjecture.Realization.Betti.SingularHomologyEvaluation
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Detecting a cohomology class on the cycles killed by a collapse

The map q goes from the reference fiber to the special fiber. It acts
covariantly on homology and contravariantly on cohomology. Both operations
come from the same continuous map. No identification of homology with
cohomology in the same degree is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.Collapse

open CategoryTheory SingularCochains SingularHomologyEvaluation LinearMap

variable {X Y : TopCat.{0}} {n : ℕ} (q : X ⟶ Y)

/-- The classes from the target annihilate exactly the cycles killed by q. -/
theorem push_zero_iff (γ : Homology X n) :
    push q n γ = 0 ↔ ∀ w : Cohomology Y n, evaluation X n (cohomologyPullback q n w) γ = 0 := by
  simp only [natural]
  constructor
  · intro h w
    rw [h, map_zero]
  · intro h
    exact SingularHomologyEvaluation.ext (fun w ↦ (h w).trans (map_zero _).symm)

/-- Descent across the collapse is tested on its entire homology kernel.
Rational singular evaluation is a duality even in infinite dimension. -/
theorem descends_iff (α : Cohomology X n) :
    (∃ w, cohomologyPullback q n w = α) ↔
      ∀ γ ∈ ker (push q n), evaluation X n α γ = 0 := by
  constructor
  · rintro ⟨w, rfl⟩ γ hγ
    exact (push_zero_iff q γ).mp hγ w
  · intro h
    have hmem : evaluation X n α ∈ range (push q n).dualMap := by
      rw [range_dualMap_eq_dualAnnihilator_ker]
      exact (Submodule.mem_dualAnnihilator _).mpr h
    obtain ⟨ψ, hψ⟩ := hmem
    obtain ⟨w, rfl⟩ := (evaluation Y n).surjective ψ
    refine ⟨w, (evaluation X n).injective (LinearMap.ext fun γ ↦ ?_)⟩
    exact (natural q n w γ).trans (LinearMap.congr_fun hψ γ)

/-- All separators of a chosen coset are represented by vanishing homology
classes when the source has finite Betti number in this degree. -/
theorem separator_iff [FiniteDimensional ℚ (Cohomology X n)]
    (α : Cohomology X n) (P : Module.Dual ℚ (Cohomology X n) → Prop) :
    (∀ φ : Module.Dual ℚ (Cohomology X n),
        (∀ b ∈ range (cohomologyPullback q n).hom, φ b = 0) → φ α ≠ 0 → P φ) ↔
      ∀ γ ∈ ker (push q n), evaluation X n α γ ≠ 0 →
        P ((evaluation X n).toLinearMap.flip γ) := by
  constructor
  · intro h γ hγ hα
    refine h _ ?_ hα
    rintro _ ⟨w, rfl⟩
    exact (push_zero_iff q γ).mp hγ w
  · intro h φ hφ hα
    let γ := represent X n φ
    have he : (evaluation X n).toLinearMap.flip γ = φ :=
      LinearMap.ext (evaluation_represent X n φ)
    have hv : γ ∈ ker (push q n) := by
      apply (push_zero_iff q γ).mpr
      intro w
      rw [show γ = represent X n φ from rfl, evaluation_represent]
      exact hφ _ ⟨w, rfl⟩
    have ha : evaluation X n α γ ≠ 0 := by
      rwa [show γ = represent X n φ from rfl, evaluation_represent]
    exact he ▸ h γ hv ha

/-- A class pairing nontrivially with a generator of the vanishing line
determines the unique coefficient to subtract for descent. The preimage
on the special fiber need not be unique. No Betti bound is required. -/
theorem correction_iff (γ : Homology X n)
    (hk : ker (push q n) = Submodule.span ℚ {γ})
    (δ : Cohomology X n) (hd : evaluation X n δ γ ≠ 0)
    (α : Cohomology X n) (c : ℚ) :
    (∃ w, cohomologyPullback q n w = α - c • δ) ↔
      c = evaluation X n α γ / evaluation X n δ γ := by
  rw [descends_iff, hk, eq_div_iff hd]
  have h : evaluation X n (α - c • δ) γ = 0 ↔
      c * evaluation X n δ γ = evaluation X n α γ := by
    rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, sub_eq_zero, eq_comm]
  constructor
  · exact fun hv ↦ h.mp (hv _ (Submodule.subset_span (Set.mem_singleton _)))
  · intro hc v hv
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [map_smul, h.mpr hc, smul_zero]

end HodgeConjecture.Collapse
