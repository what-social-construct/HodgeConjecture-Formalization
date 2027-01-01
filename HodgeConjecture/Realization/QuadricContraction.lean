module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring

/-!
# Homogeneous coordinates for a quadric contraction

The coordinate formula multiplies the quadratic form by the path
parameter. It also fixes the null cone and commutes with complex scaling.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace HodgeConjecture.QuadricContraction

open scoped ComplexConjugate

variable (w : Fin 3 → ℂ)

def q : ℂ := ∑ i, w i ^ 2

def A : ℝ := ∑ i, ‖w i‖ ^ 2

def c (t : ℝ) : ℝ :=
  (1 - t) / (A w + Real.sqrt (A w ^ 2 - (1 - t) * ‖q w‖ ^ 2))

def path (t : ℝ) (i : Fin 3) : ℂ := w i - c w t * q w * conj (w i)

@[simp] theorem path_one : path w 1 = w := by
  funext i
  simp [path, c]

theorem path_fixed (h : q w = 0) (t : ℝ) : path w t = w := by
  funext i
  simp [path, h]

theorem norm_q_le : ‖q w‖ ≤ A w := by
  apply (norm_sum_le Finset.univ (fun i ↦ w i ^ 2)).trans
  exact le_of_eq (Finset.sum_congr rfl fun i _ ↦ Complex.norm_pow (w i) 2)

/-- The scalar identity is needed only away from the null cone. -/
theorem scalar_identity (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) (h : q w ≠ 0) :
    1 - 2 * c w t * A w + c w t ^ 2 * ‖q w‖ ^ 2 = t := by
  let s := Real.sqrt (A w ^ 2 - (1 - t) * ‖q w‖ ^ 2)
  have hs : s ^ 2 = A w ^ 2 - (1 - t) * ‖q w‖ ^ 2 := by
    apply Real.sq_sqrt
    apply sub_nonneg.mpr
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_q_le w) 2)
      (sub_nonneg.mpr ht')).trans (mul_le_of_le_one_left (sq_nonneg _) (sub_le_self _ ht))
  have hd : A w + s ≠ 0 :=
    (add_pos_of_pos_of_nonneg ((norm_pos_iff.mpr h).trans_le (norm_q_le w))
      (Real.sqrt_nonneg _)).ne'
  have hc : c w t * (A w + s) = 1 - t := div_mul_cancel₀ _ hd
  have he : c w t * ‖q w‖ ^ 2 = A w - s := by
    apply mul_right_cancel₀ hd
    rw [mul_right_comm, hc, mul_comm (A w - s), ← sq_sub_sq, hs]
    ring
  calc
    _ = 1 - c w t * (A w + s) + c w t * (c w t * ‖q w‖ ^ 2 - (A w - s)) := by ring
    _ = t := by rw [hc, he, sub_self, mul_zero, add_zero, sub_sub_cancel]

private theorem q_sub (a : ℂ) :
    q (fun i ↦ w i - a * conj (w i)) = q w - 2 * a * A w + a ^ 2 * conj (q w) := by
  simp only [q, A, Complex.ofReal_sum, map_sum, map_pow, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  ring

theorem q_path (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    q (path w t) = (t : ℂ) * q w := by
  by_cases h : q w = 0
  · rw [path_fixed w h, h, mul_zero]
  change q (fun i ↦ w i - (c w t : ℂ) * q w * conj (w i)) = _
  rw [q_sub]
  conv_rhs => rw [← scalar_identity w t ht ht' h]
  push_cast
  rw [← Complex.mul_conj']
  ring

theorem q_smul (a : ℂ) : q (a • w) = a ^ 2 * q w := by
  simp only [q, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

theorem A_smul (a : ℂ) : A (a • w) = ‖a‖ ^ 2 * A w := by
  simp only [A, Pi.smul_apply, smul_eq_mul, Complex.norm_mul, mul_pow, Finset.mul_sum]

private theorem c_smul (a : ℂ) (ha : a ≠ 0) (t : ℝ) :
    c (a • w) t * ‖a‖ ^ 2 = c w t := by
  have hs : (‖a‖ ^ 2 * A w) ^ 2 - (1 - t) * (‖a‖ ^ 2 * ‖q w‖) ^ 2 =
      (‖a‖ ^ 2) ^ 2 * (A w ^ 2 - (1 - t) * ‖q w‖ ^ 2) := by ring
  rw [c, c, A_smul, q_smul, Complex.norm_mul, Complex.norm_pow, hs,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg _), ← mul_add, div_mul_eq_mul_div₀,
    mul_comm (1 - t), mul_div_mul_left _ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr ha))]

theorem path_smul (a : ℂ) (t : ℝ) : path (a • w) t = a • path w t := by
  by_cases ha : a = 0
  · subst a
    funext i
    simp [path]
  funext i
  have hc := congrArg Complex.ofReal (c_smul w a ha t)
  rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj'] at hc
  simp only [path, Pi.smul_apply, smul_eq_mul, q_smul, map_mul, ← hc]
  ring

end HodgeConjecture.QuadricContraction
