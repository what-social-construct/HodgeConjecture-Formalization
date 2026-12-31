module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Polynomial.CauchyBound

/-!
# Polynomial growth of roots in a monic family

A common exponent bounds all the coefficients. Monicity allows the use
of Cauchy's root bound over every parameter, including the branch locus.
-/

public section

set_option autoImplicit false

namespace HodgeConjecture.AnalyticConnected

open NNReal

variable {ι : Type} [Fintype ι]

private theorem grow_mono (x : ι → ℂ) {c d : ℝ} {n m : ℕ}
    (hc : 1 ≤ c) (hcd : c ≤ d) (hn : n ≤ m) :
    c * (1 + ‖x‖) ^ n ≤ d * (1 + ‖x‖) ^ m :=
  mul_le_mul hcd (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg x)) hn)
    (by positivity) (zero_le_one.trans (hc.trans hcd))

/-- A regular function on affine space has polynomial growth. -/
theorem eval_growth (D : MvPolynomial ι ℂ) :
    ∃ (n : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ x : ι → ℂ, ‖MvPolynomial.eval x D‖ ≤ C * (1 + ‖x‖) ^ n := by
  induction D using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, max 1 ‖a‖, le_max_left _ _, fun x ↦ ?_⟩
    simpa only [MvPolynomial.eval_C, pow_zero, mul_one] using le_max_right (1 : ℝ) ‖a‖
  | add p q hp hq =>
    obtain ⟨n, c, hc, hp⟩ := hp
    obtain ⟨m, d, hd, hq⟩ := hq
    refine ⟨max n m, c + d, hc.trans (le_add_of_nonneg_right (zero_le_one.trans hd)), fun x ↦ ?_⟩
    rw [map_add, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (hp x).trans (grow_mono x hc le_rfl (le_max_left _ _))
    · exact (hq x).trans (grow_mono x hd le_rfl (le_max_right _ _))
  | mul_X p i hp =>
    obtain ⟨n, c, hc, hp⟩ := hp
    refine ⟨n + 1, c, hc, fun x ↦ ?_⟩
    rw [map_mul, MvPolynomial.eval_X, norm_mul, pow_succ, ← mul_assoc]
    exact mul_le_mul (hp x) ((norm_le_pi_norm x i).trans (le_add_of_nonneg_left zero_le_one))
      (norm_nonneg _) ((norm_nonneg _).trans (hp x))

private theorem coeff_growth (P : Polynomial (MvPolynomial ι ℂ)) (N : ℕ) :
    ∃ (n : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ (x : ι → ℂ) (i : ℕ), i < N →
      ‖MvPolynomial.eval x (P.coeff i)‖ ≤ C * (1 + ‖x‖) ^ n := by
  induction N with
  | zero => exact ⟨0, 1, le_rfl, fun _ i h ↦ (Nat.not_lt_zero i h).elim⟩
  | succ N ih =>
    obtain ⟨n, c, hc, h⟩ := ih
    obtain ⟨m, d, hd, h'⟩ := eval_growth (P.coeff N)
    refine ⟨max n m, max c d, hc.trans (le_max_left _ _), fun x i hi ↦ ?_⟩
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl | hi
    · exact (h' x).trans (grow_mono x hd (le_max_right _ _) (le_max_right _ _))
    · exact (h x i hi).trans (grow_mono x hc (le_max_left _ _) (le_max_left _ _))

/-- All roots in a monic polynomial family obey a single polynomial bound. -/
theorem root_growth (P : Polynomial (MvPolynomial ι ℂ)) (hm : P.Monic) :
    ∃ (n : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ (x : ι → ℂ) (t : ℂ),
      (P.map (MvPolynomial.eval x)).IsRoot t → ‖t‖ ≤ C * (1 + ‖x‖) ^ n := by
  obtain ⟨n, c, hc, h⟩ := coeff_growth P P.natDegree
  refine ⟨n, c + 1, hc.trans (le_add_of_nonneg_right zero_le_one), fun x t ht ↦ ?_⟩
  have hp := hm.map (MvPolynomial.eval x)
  let b : ℝ≥0 := ⟨c * (1 + ‖x‖) ^ n, by positivity⟩
  have hb : ‖t‖₊ ≤ b + 1 := by
    refine (ht.norm_lt_cauchyBound hp.ne_zero).le.trans ?_
    rw [Polynomial.cauchyBound, hp.leadingCoeff, nnnorm_one, div_one, hm.natDegree_map]
    refine add_le_add_left (Finset.sup_le fun i hi ↦ ?_) _
    rw [Polynomial.coeff_map]
    exact h x i (Finset.mem_range.mp hi)
  have hb' : ‖t‖ ≤ c * (1 + ‖x‖) ^ n + 1 := hb
  rw [add_mul, one_mul]
  exact hb'.trans (add_le_add_right (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg x))) _)

end HodgeConjecture.AnalyticConnected
