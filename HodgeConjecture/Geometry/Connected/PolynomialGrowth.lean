module

public import HodgeConjecture.Geometry.Connected.Grid
public import HodgeConjecture.Geometry.Connected.LineGrowth
public import HodgeConjecture.Geometry.Connected.RootBound
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Polynomial growth away from a hypersurface

Multiplication by the square of the defining equation gives derivative zero
on the exceptional locus. Restriction to coordinate lines then yields a
polynomial of uniformly bounded degree in each coordinate.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace HodgeConjecture.AnalyticConnected

open Asymptotics Filter MvPolynomial
open scoped Topology

variable {ι : Type} [Fintype ι]

private theorem differentiable_sq_mul (G F : (ι → ℂ) → ℂ) (hG : Differentiable ℂ G)
    (hd : ∀ x, G x ≠ 0 → DifferentiableAt ℂ F x) (n : ℕ) (C : ℝ)
    (h : ∀ x, ‖F x‖ ≤ C * (1 + ‖x‖) ^ n) :
    Differentiable ℂ (fun x ↦ G x ^ 2 * F x) := by
  intro x
  by_cases hx : G x = 0
  · have hGbig : G =O[𝓝 x] (fun y ↦ y - x) := by
      simpa only [hx, sub_zero] using (hG x).isBigO_sub
    have hl : G =o[𝓝 x] (fun _ ↦ (1 : ℂ)) := by
      apply (isLittleO_one_iff _).mpr
      simpa only [hx] using (hG x).continuousAt.tendsto
    have hb : F =O[𝓝 x] (fun _ ↦ (1 : ℂ)) := by
      have hc : ContinuousAt (fun y : ι → ℂ ↦ C * (1 + ‖y‖) ^ n) x := by fun_prop
      refine IsBigO.trans ?_ (isBigO_const_of_tendsto hc.tendsto one_ne_zero)
      exact isBigO_of_le _ (fun y ↦ (h y).trans (le_abs_self _))
    refine (show HasFDerivAt (fun y ↦ G y ^ 2 * F y) (0 : (ι → ℂ) →L[ℂ] ℂ) x
      from ?_).differentiableAt
    rw [hasFDerivAt_iff_isLittleO]
    simpa [hx, pow_two, smul_eq_mul, mul_assoc, mul_comm, mul_left_comm] using
      (hl.smul_isBigO hb).smul_isBigO hGbig
  · exact ((hG x).pow 2).mul (hd x hx)

private theorem polynomial_of_entire_growth (F : (ι → ℂ) → ℂ) (hf : Differentiable ℂ F)
    (n : ℕ) (C : ℝ) (hc : 0 ≤ C) (h : ∀ x, ‖F x‖ ≤ C * (1 + ‖x‖) ^ n) :
    ∃ P : MvPolynomial ι ℂ, ∀ x, eval x P = F x := by
  classical
  suffices ∀ (x : ι → ℂ) (i : ι), ∃ p : Polynomial ℂ, p.natDegree ≤ n ∧
      ∀ z : ℂ, F (Function.update x i z) = p.eval z by
    obtain ⟨P, hP⟩ := polynomial_of_lines F n this
    exact ⟨P, fun x ↦ (hP x).symm⟩
  intro x i
  refine polynomial_of_growth (fun z ↦ F (Function.update x i z)) n
    (hf.comp (f := Function.update x i) (fun z ↦ (hasDerivAt_update x i z).differentiableAt))
    (C * (1 + ‖x‖) ^ n) ?_
  intro z
  have hu : ‖Function.update x i z‖ ≤ ‖x‖ + ‖z‖ := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro j
    by_cases e : j = i
    · subst j
      rw [Function.update_self]
      exact le_add_of_nonneg_left (norm_nonneg _)
    · rw [Function.update_of_ne e]
      exact (norm_le_pi_norm x j).trans (le_add_of_nonneg_right (norm_nonneg _))
  refine (h _).trans ?_
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (by nlinarith [mul_nonneg (norm_nonneg x) (norm_nonneg z)]) n) hc

/-- A polynomial growth bound on the whole space and holomorphy off the zero set
of `D` suffice for `D² F` to be a polynomial everywhere. -/
theorem polynomial_of_controlled (D : MvPolynomial ι ℂ) (F : (ι → ℂ) → ℂ)
    (hd : ∀ x, eval x D ≠ 0 → DifferentiableAt ℂ F x)
    (hg : ∃ (n : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ x, ‖F x‖ ≤ C * (1 + ‖x‖) ^ n) :
    ∃ P : MvPolynomial ι ℂ, ∀ x, eval x P = eval x D ^ 2 * F x := by
  obtain ⟨n, C, hC, hF⟩ := hg
  obtain ⟨m, B, hB, hD⟩ := eval_growth D
  have hde : Differentiable ℂ (fun x ↦ eval x D) :=
    fun x ↦ (AnalyticOnNhd.eval_mvPolynomial D x (Set.mem_univ _)).differentiableAt
  refine polynomial_of_entire_growth (fun x ↦ eval x D ^ 2 * F x)
    (differentiable_sq_mul _ _ hde hd n C hF) (m * 2 + n) (B ^ 2 * C) (by positivity) ?_
  intro x
  rw [norm_mul, norm_pow]
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hD x) 2) (hF x)
    (norm_nonneg _) (sq_nonneg _)).trans_eq ?_
  rw [pow_add, pow_mul, mul_pow]
  ring

end HodgeConjecture.AnalyticConnected
