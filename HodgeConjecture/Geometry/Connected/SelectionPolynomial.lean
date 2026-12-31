module

public import HodgeConjecture.Geometry.Connected.PolynomialGrowth
public import HodgeConjecture.Geometry.Connected.SelectedGrowth
public import HodgeConjecture.Geometry.Connected.Branches

/-! # A polynomial detecting the selected roots away from exceptional parameters -/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.AnalyticConnected

open AlgebraicGeometry.Scheme.ComplexPoints Filter Topology Polynomial
open scoped ContDiff Classical

variable {ι : Type} [Fintype ι]

/-- Multiplication by the square of a polynomial cutting out the bad
parameters makes the product on the selected sheets polynomial. -/
theorem selected_polynomial {P : Polynomial (MvPolynomial ι ℂ)} (hm : P.Monic)
    (A : Set ((ι → ℂ) × ℂ)) (D : MvPolynomial ι ℂ)
    (hs : ∀ x, MvPolynomial.eval x D ≠ 0 → ∀ u, polyFun P (x,u) = 0 →
      polyFun (Polynomial.derivative P) (x,u) ≠ 0 ∧ StableAt P A x u) :
    ∃ B : Polynomial (MvPolynomial ι ℂ), ∀ x t, polyFun B (x,t) =
      MvPolynomial.eval x D ^ 2 * selected P A (x,t) := by
  let E := MvPolynomial.rename some D
  let j : (Option ι → ℂ) → (ι → ℂ) × ℂ := fun z ↦ (z ∘ some, z none)
  have he (z : Option ι → ℂ) : MvPolynomial.eval z E = MvPolynomial.eval (j z).1 D :=
    MvPolynomial.eval_rename _ _ _
  have hd : ∀ z, MvPolynomial.eval z E ≠ 0 → DifferentiableAt ℂ (selected P A ∘ j) z := by
    intro z hz
    rw [he] at hz
    have hj : DifferentiableAt ℂ j z := by unfold j; fun_prop
    exact (selected_differentiable hm _ _ (hs _ hz)).comp z hj
  obtain ⟨n,C,hC,hg⟩ := selected_growth hm A
  have hn (z : Option ι → ℂ) : ‖j z‖ ≤ ‖z‖ := by
    rw [Prod.norm_def]
    exact max_le ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      (fun i ↦ norm_le_pi_norm z (some i))) (norm_le_pi_norm z none)
  obtain ⟨b, hb⟩ := polynomial_of_controlled E _ hd ⟨n,C,hC,fun z ↦
    (hg (j z)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (add_le_add_right (hn z) 1) n) (zero_le_one.trans hC))⟩
  refine ⟨MvPolynomial.optionEquivLeft ℂ ι b, fun x t ↦ ?_⟩
  rw [polyFun, ← MvPolynomial.optionEquivLeft_elim_eval, hb, he]
  rfl

end HodgeConjecture.AnalyticConnected
