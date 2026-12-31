module

public import HodgeConjecture.Realization.Betti.DerivativeHomotopy
public import HodgeConjecture.Realization.Betti.ComplexLinearHomotopy

/-!
# Comparing two coordinates off the marked point

The straight-line homotopy joins the first map to the linear change of
the second. A homotopy through complex linear automorphisms then removes
the linear change on the punctured target.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace HodgeConjecture.DerivativeHomotopy

variable {d : ℕ} {Z : Type} [TopologicalSpace Z]

/-- Restrict a coordinate map to the complement of its only possible zero. -/
def punctured (z : Z) (g : C(Z, Fin d → ℂ)) (h : ∀ w, g w = 0 → w = z) :
    C(↥({z}ᶜ : Set Z), ↥({0}ᶜ : Set (Fin d → ℂ))) where
  toFun w := ⟨g w.val, fun hw ↦ w.property (h w.val hw)⟩
  continuous_toFun := by fun_prop

@[simp] theorem punctured_val (z : Z) (g : C(Z, Fin d → ℂ)) (h : ∀ w, g w = 0 → w = z)
    (w : ↥({z}ᶜ : Set Z)) : (punctured z g h w).val = g w.val := rfl

/-- It suffices that the interpolation with the derivative avoid zero.
The radius lemma supplies this condition in a small coordinate ball. -/
theorem homotopic (z : Z) (k i : C(Z, Fin d → ℂ))
    (hk : ∀ w, k w = 0 → w = z) (hi : ∀ w, i w = 0 → w = z)
    (A : (Fin d → ℂ) ≃L[ℂ] (Fin d → ℂ))
    (h : ∀ t : unitInterval, ∀ w : Z, w ≠ z →
      (1 - (t : ℝ)) • k w + (t : ℝ) • A (i w) ≠ 0) :
    ContinuousMap.Homotopic (punctured z k hk) (punctured z i hi) := by
  have hA := (ComplexLinearHomotopy.homotopic_id A).comp
    (ContinuousMap.Homotopic.refl (punctured z i hi))
  refine ContinuousMap.Homotopic.trans ?_ hA
  refine ⟨{
    toFun := fun p ↦ ⟨(1 - (p.1 : ℝ)) • k p.2.val + (p.1 : ℝ) • A (i p.2.val),
      h p.1 p.2.val p.2.property⟩
    continuous_toFun := by fun_prop
    map_zero_left := ?_
    map_one_left := ?_ }⟩
  · intro w
    apply Subtype.ext
    simp
  · intro w
    apply Subtype.ext
    simp

end HodgeConjecture.DerivativeHomotopy
