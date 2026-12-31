module

public import HodgeConjecture.Realization.Betti.AngularCohomology
public import HodgeConjecture.Realization.Betti.ConnectedOverlap
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Vanishing below the angular degree

The first positive degree is handled by the connected overlap of the
two cuts. Higher positive degrees reduce to this case by suspension.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.AngularCohomology

open PuncturedProduct

private theorem h1_product (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : 1 < Module.finrank ℝ E) : Subsingleton (H (ℝ × E) 1) := by
  have : PathConnectedSpace (Punctured E) := isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_compl_singleton_of_one_lt_rank (Module.one_lt_rank_of_one_lt_finrank h) 0)
  have := (overlapHomeomorph E).symm.pathConnectedSpace
  have := contractible_U E
  have := contractible_V E
  exact SingularMayerVietoris.h1_of_connected_overlap (TopCat.of (Punctured (ℝ × E)))
    (U E) (V E) (open_U E) (open_V E) (cover E)

/-- No positive angular cohomology occurs below 2d + 1 on the punctured
complex space of dimension d + 1. -/
theorem below (d n : ℕ) (hn : 0 < n) (hlt : n < 2 * d + 1) :
    Subsingleton (H (Fin (d + 1) → ℂ) n) := by
  induction d generalizing n with
  | zero => omega
  | succ d ih =>
    have hd : 1 < Module.finrank ℝ (Fin (d + 1) → ℂ) := by
      rw [Module.finrank_pi_fintype]
      simp only [Complex.finrank_real_complex, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
      omega
    match n with
    | 0 => omega
    | 1 =>
      have hr : 1 < Module.finrank ℝ (ℝ × (Fin (d + 1) → ℂ)) := by
        rw [Module.finrank_prod]
        omega
      have h := h1_product _ hr
      let e := (SingularHomotopy.homeomorphIso
        (ComplexCoordinates.stepPunctured (d + 1)) 1).toLinearEquiv
      exact ⟨fun a b ↦ e.symm.injective (h.elim _ _)⟩
    | 2 =>
      have h := h1_product _ hd
      let e := (suspend (ℝ × (Fin (d + 1) → ℂ)) 1 (by decide)).trans
        (SingularHomotopy.homeomorphIso (ComplexCoordinates.stepPunctured (d + 1)) 2).toLinearEquiv
      exact ⟨fun a b ↦ e.symm.injective (h.elim _ _)⟩
    | k + 3 =>
      have h := ih (k + 1) (Nat.succ_pos _) (by omega)
      let e := complexStep (d + 1) (k + 1) (Nat.succ_pos _)
      exact ⟨fun a b ↦ e.symm.injective (h.elim _ _)⟩

end HodgeConjecture.AngularCohomology
