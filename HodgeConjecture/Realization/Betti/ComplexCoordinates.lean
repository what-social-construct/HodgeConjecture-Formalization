module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Module.Equiv.Pi

/-!
# Complex coordinates at the origin

Split the first complex coordinate in the order real, imaginary.
The same maps identify the complements of the origins.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace HodgeConjecture.ComplexCoordinates

/-- Evaluation at the unique coordinate. -/
def one : (Fin 1 → ℂ) ≃ₜ ℂ := Homeomorph.funUnique (Fin 1) ℂ

@[simp] theorem one_apply (z : Fin 1 → ℂ) : one z = z 0 := rfl

@[simp] theorem one_zero : one 0 = 0 := rfl

/-- Separate the real and imaginary parts of the first coordinate, in that order. -/
def step (d : ℕ) : (Fin (d + 1) → ℂ) ≃ₜ ℝ × (ℝ × (Fin d → ℂ)) :=
  (Fin.consEquivL ℝ (fun _ : Fin (d + 1) ↦ ℂ)).symm.toHomeomorph.trans
    ((Complex.equivRealProdCLM.toHomeomorph.prodCongr (Homeomorph.refl (Fin d → ℂ))).trans
      (Homeomorph.prodAssoc _ _ _))

@[simp] theorem step_apply (d : ℕ) (z : Fin (d + 1) → ℂ) :
    step d z = ((z 0).re, (z 0).im, fun i ↦ z i.succ) := rfl

@[simp] theorem step_zero (d : ℕ) : step d 0 = 0 := rfl

/-- Restrict a homeomorphism fixing zero to the two punctured spaces. -/
def punctured {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Zero X] [Zero Y]
    (e : X ≃ₜ Y) (h : e 0 = 0) :
    ↥({0}ᶜ : Set X) ≃ₜ ↥({0}ᶜ : Set Y) :=
  e.sets (by
    ext x
    change x ≠ 0 ↔ e x ≠ 0
    rw [← h]
    exact not_congr e.injective.eq_iff.symm)

/-- The punctured complex line in one coordinate. -/
def onePunctured :
    ↥({0}ᶜ : Set (Fin 1 → ℂ)) ≃ₜ ↥({0}ᶜ : Set ℂ) :=
  punctured one one_zero

/-- The real coordinate splitting with the origin removed on both sides. -/
def stepPunctured (d : ℕ) :
    ↥({0}ᶜ : Set (Fin (d + 1) → ℂ)) ≃ₜ ↥({0}ᶜ : Set (ℝ × (ℝ × (Fin d → ℂ)))) :=
  punctured (step d) (step_zero d)

@[simp] theorem onePunctured_val (z : ↥({0}ᶜ : Set (Fin 1 → ℂ))) :
    (onePunctured z).val = one z.val := rfl

@[simp] theorem stepPunctured_val (d : ℕ) (z : ↥({0}ᶜ : Set (Fin (d + 1) → ℂ))) :
    (stepPunctured d z).val = step d z.val := rfl

end HodgeConjecture.ComplexCoordinates
