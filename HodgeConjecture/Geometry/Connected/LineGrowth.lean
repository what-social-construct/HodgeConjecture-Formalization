module

public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Polynomial growth on a complex line

Removing the constant term and dividing by the coordinate lowers the
growth exponent by one. Liouville's theorem settles the constant case.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace HodgeConjecture.AnalyticConnected

open Metric Polynomial

private theorem dslope_growth (f : ℂ → ℂ) (n : ℕ)
    (hd : Differentiable ℂ (dslope f 0)) (C : ℝ)
    (h : ∀ z, ‖f z‖ ≤ C * (1 + ‖z‖) ^ (n + 1)) :
    ∃ B : ℝ, ∀ z, ‖dslope f 0 z‖ ≤ B * (1 + ‖z‖) ^ n := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    hd.continuous.continuousOn
  have h₀ : ‖f 0‖ ≤ C := by simpa using h 0
  have hC : 0 ≤ C := (norm_nonneg _).trans h₀
  refine ⟨max M (3 * C), fun z ↦ ?_⟩
  have h1 : 1 ≤ (1 + ‖z‖) ^ n := one_le_pow₀ (by simp)
  rcases le_total ‖z‖ 1 with hz | hz
  · have hm := hM z (by simpa using hz)
    exact hm.trans ((le_max_left _ _).trans
      (le_mul_of_one_le_right (le_max_of_le_right (by positivity)) h1))
  have hp : 0 < ‖z‖ := zero_lt_one.trans_le hz
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right M (3 * C)) (by positivity))
  apply le_of_mul_le_mul_left _ hp
  have he : z * dslope f 0 z = f z - f 0 := by simpa using sub_smul_dslope f 0 z
  rw [← norm_mul, he]
  calc
    ‖f z - f 0‖ ≤ ‖f z‖ + ‖f 0‖ := norm_sub_le _ _
    _ ≤ C * (1 + ‖z‖) ^ (n + 1) + C := add_le_add (h z) h₀
    _ ≤ C * (1 + ‖z‖) ^ n * (2 * ‖z‖) + C * ((1 + ‖z‖) ^ n * ‖z‖) := by
      rw [pow_succ, ← mul_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
        (le_mul_of_one_le_right hC (one_le_mul_of_one_le_of_one_le h1 hz))
    _ = ‖z‖ * (3 * C * (1 + ‖z‖) ^ n) := by ring

/-- An entire function on a complex line of growth at most n is a
polynomial of degree at most n. -/
theorem polynomial_of_growth (f : ℂ → ℂ) (n : ℕ) (hf : Differentiable ℂ f)
    (C : ℝ) (h : ∀ z, ‖f z‖ ≤ C * (1 + ‖z‖) ^ n) :
    ∃ p : Polynomial ℂ, p.natDegree ≤ n ∧ ∀ z, f z = p.eval z := by
  induction n generalizing f C with
  | zero =>
    have hb : Bornology.IsBounded (Set.range f) := by
      refine isBounded_iff_forall_norm_le.mpr ⟨C, ?_⟩
      rintro _ ⟨z, rfl⟩
      simpa using h z
    refine ⟨Polynomial.C (f 0), by simp, fun z ↦ ?_⟩
    rw [eval_C]
    exact hf.apply_eq_apply_of_bounded hb z 0
  | succ n ih =>
    have hd : Differentiable ℂ (dslope f 0) :=
      differentiableOn_univ.mp ((Complex.differentiableOn_dslope Filter.univ_mem).mpr
        hf.differentiableOn)
    obtain ⟨B, hB⟩ := dslope_growth f n hd C h
    obtain ⟨p, hp, he⟩ := ih _ hd B hB
    refine ⟨X * p + Polynomial.C (f 0), ?_, fun z ↦ ?_⟩
    · apply natDegree_add_le_of_degree_le
      · exact natDegree_mul_le.trans (by rw [natDegree_X, add_comm]; exact Nat.succ_le_succ hp)
      · simp
    · rw [eval_add, eval_mul, eval_X, eval_C, ← he, ← sub_eq_iff_eq_add]
      simpa using (sub_smul_dslope f 0 z).symm

end HodgeConjecture.AnalyticConnected
