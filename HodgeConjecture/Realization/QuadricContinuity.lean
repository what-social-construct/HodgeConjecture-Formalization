module

public import HodgeConjecture.Realization.QuadricContraction
import Mathlib.Tactic.FunProp

/-!
# Joint continuity of the quadric contraction

Away from the origin the denominator is strictly positive. At the
origin a coordinate estimate uniform over the whole interval controls
the product in the path formula.
-/

public section

set_option autoImplicit false

namespace HodgeConjecture.QuadricContraction

open scoped ComplexConjugate Topology

private theorem denom_pos {w : Fin 3 → ℂ} (hw : w ≠ 0) (t : ℝ) :
    0 < A w + Real.sqrt (A w ^ 2 - (1 - t) * ‖q w‖ ^ 2) := by
  obtain ⟨i, hi⟩ := not_forall.mp (mt funext hw)
  apply add_pos_of_pos_of_nonneg _ (Real.sqrt_nonneg _)
  exact (sq_pos_of_pos (norm_pos_iff.mpr hi)).trans_le
    (Finset.single_le_sum (f := fun j ↦ ‖w j‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))

theorem norm_path_le (w : Fin 3 → ℂ) (t : Set.Icc (0 : ℝ) 1) (i : Fin 3) :
    ‖path w t i‖ ≤ 2 * ‖w i‖ := by
  by_cases hw : w = 0
  · subst w
    simp [path]
  have hd := denom_pos hw t
  have hc : 0 ≤ c w t := div_nonneg (sub_nonneg.mpr t.property.2) hd.le
  have hb : c w t * ‖q w‖ ≤ 1 := by
    apply (mul_le_mul_of_nonneg_left
      ((norm_q_le w).trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))) hc).trans
    rw [c, div_mul_cancel₀ _ hd.ne']
    exact sub_le_self _ t.property.1
  unfold path
  apply (norm_sub_le _ _).trans
  rw [Complex.norm_mul, Complex.norm_mul, Complex.norm_conj, Complex.norm_of_nonneg hc, two_mul]
  exact add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg _) hb)

/-- Joint continuity in the vector and the real interval parameter. -/
theorem continuous_path :
    Continuous (fun p : (Fin 3 → ℂ) × Set.Icc (0 : ℝ) 1 ↦ path p.1 p.2) := by
  apply continuous_pi
  intro i
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases hp : p.1 = 0
  · have hb : Continuous (fun x : (Fin 3 → ℂ) × Set.Icc (0 : ℝ) 1 ↦ 2 * ‖x.1 i‖) := by
      fun_prop
    have hzero : path p.1 p.2 i = 0 := by simp [hp, path]
    unfold ContinuousAt
    simp only [hzero]
    exact squeeze_zero_norm (fun x ↦ norm_path_le x.1 x.2 i)
      (by simpa [hp] using hb.tendsto p)
  · have hc : ContinuousAt (fun x : (Fin 3 → ℂ) × Set.Icc (0 : ℝ) 1 ↦ c x.1 x.2) p := by
      unfold c
      apply ContinuousAt.div
      · fun_prop
      · unfold A q
        fun_prop
      · exact (denom_pos hp p.2).ne'
    have hq : Continuous q := by unfold q; fun_prop
    have hi : Continuous (fun x : (Fin 3 → ℂ) × Set.Icc (0 : ℝ) 1 ↦ x.1 i) := by fun_prop
    exact hi.continuousAt.sub (((Complex.continuous_ofReal.continuousAt.comp hc).mul
      (hq.comp continuous_fst).continuousAt).mul (Complex.continuous_conj.comp hi).continuousAt)

end HodgeConjecture.QuadricContraction
