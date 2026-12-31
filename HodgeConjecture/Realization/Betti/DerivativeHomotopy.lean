module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.UnitInterval

/-!
# Comparing a map with its derivative on a punctured ball

The inverse derivative bounds the first-order remainder relative to
the linear term. One radius therefore works throughout the straight-line
homotopy, including both endpoints.
-/

@[expose] public section

set_option autoImplicit false

namespace HodgeConjecture.DerivativeHomotopy

open Asymptotics Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]

/-- An invertible complex derivative at a fixed origin keeps the entire
straight-line interpolation away from zero on a small punctured ball. -/
theorem exists_radius (f : E → E) (A : E ≃L[ℂ] E) (h0 : f 0 = 0)
    (hf : HasFDerivAt f A.toContinuousLinearMap 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ t : unitInterval, ∀ x ∈ Metric.ball (0 : E) r, x ≠ 0 →
      (1 - (t : ℝ)) • f x + (t : ℝ) • A x ≠ 0 := by
  have hrem : (fun x ↦ f x - A x) =o[𝓝 (0 : E)] (fun x ↦ A x) := by
    simpa [h0] using hf.isLittleO.trans_isBigO (A.isBigO_sub_rev _ _)
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp
    (hrem.def (show (0 : ℝ) < 1 / 2 by norm_num))
  refine ⟨r, hr, ?_⟩
  intro t x hx hx0 hz
  have hneg : (1 - (t : ℝ)) • (f x - A x) = -(A x) := by
    rw [smul_sub, sub_smul (1 : ℝ) (t : ℝ) (A x), one_smul, sub_sub_eq_add_sub, hz, zero_sub]
  have hpos : 0 < ‖A x‖ := norm_pos_iff.mpr (fun he ↦ hx0 (A.injective (he.trans A.map_zero.symm)))
  apply lt_irrefl ‖A x‖
  calc
    ‖A x‖ = ‖(1 - (t : ℝ)) • (f x - A x)‖ := by rw [hneg, norm_neg]
    _ ≤ ‖f x - A x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr t.property.2)]
      exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ t.property.1)
    _ ≤ 1 / 2 * ‖A x‖ := h (Metric.mem_ball.mp hx)
    _ < ‖A x‖ := mul_lt_of_lt_one_left hpos (by norm_num)

end HodgeConjecture.DerivativeHomotopy
