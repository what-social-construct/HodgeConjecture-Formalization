module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.Topology.Homotopy.Basic

/-!
# Complex linear changes of coordinates on the punctured chart

For a complex linear automorphism A the maps x ↦ x + z • (A x - x)
can kill a nonzero vector at only finitely many parameters z. A path
from 1 to 0 avoiding these parameters gives a homotopy on the complement
of the origin.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace HodgeConjecture.ComplexLinearHomotopy

variable {d : ℕ}

/-- The restriction of a complex linear coordinate change to the punctured chart. -/
def puncturedMap (A : (Fin d → ℂ) ≃L[ℂ] (Fin d → ℂ)) :
    C(↥({0}ᶜ : Set (Fin d → ℂ)), ↥({0}ᶜ : Set (Fin d → ℂ))) where
  toFun x := ⟨A x.val, fun h ↦ x.property (A.injective (h.trans (map_zero A).symm))⟩
  continuous_toFun := by fun_prop

@[simp] theorem puncturedMap_val (A : (Fin d → ℂ) ≃L[ℂ] (Fin d → ℂ))
    (x : ↥({0}ᶜ : Set (Fin d → ℂ))) : (puncturedMap A x).val = A x.val := rfl

/-- Every singular parameter is the negative reciprocal of an eigenvalue of F. -/
private theorem finite_singular (F : Module.End ℂ (Fin d → ℂ)) :
    {z : ℂ | ∃ x, x ≠ 0 ∧ x + z • F x = 0}.Finite := by
  apply (F.finite_hasEigenvalue.image (fun μ ↦ -μ⁻¹)).subset
  rintro z ⟨x, hx, h⟩
  have hz : z ≠ 0 := by
    rintro rfl
    exact hx (by simpa using h)
  refine ⟨-z⁻¹, ?_, by simp⟩
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := x)
    ⟨Module.End.mem_eigenspace_iff.mpr ?_, hx⟩
  rw [← inv_smul_smul₀ hz (F x), eq_neg_of_add_eq_zero_right h, smul_neg, neg_smul]

/-- A complex linear automorphism acts by a map homotopic to the identity
on the complement of the origin, including in dimension zero. -/
theorem homotopic_id (A : (Fin d → ℂ) ≃L[ℂ] (Fin d → ℂ)) :
    ContinuousMap.Homotopic (puncturedMap A) (ContinuousMap.id _) := by
  let F : Module.End ℂ (Fin d → ℂ) := A.toLinearEquiv.toLinearMap - LinearMap.id
  let S := {z : ℂ | ∃ x, x ≠ 0 ∧ x + z • F x = 0}
  have hc : IsPathConnected Sᶜ :=
    (finite_singular F).countable.isPathConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two)
  have h₁ : (1 : ℂ) ∈ Sᶜ := by
    rintro ⟨x, hx, h⟩
    apply hx
    apply A.injective
    change x + (1 : ℂ) • (A x - x) = 0 at h
    simpa [add_sub_cancel] using h
  have h₀ : (0 : ℂ) ∈ Sᶜ := by
    rintro ⟨x, hx, h⟩
    exact hx (by simpa using h)
  obtain ⟨γ, hγ⟩ := hc.joinedIn 1 h₁ 0 h₀
  refine ⟨{
    toFun := fun p ↦ ⟨p.2.val + γ p.1 • (A p.2.val - p.2.val),
      fun h ↦ hγ p.1 ⟨p.2.val, p.2.property, h⟩⟩
    continuous_toFun := by fun_prop
    map_zero_left := ?_
    map_one_left := ?_ }⟩
  · intro x
    apply Subtype.ext
    simp [add_sub_cancel]
  · intro x
    apply Subtype.ext
    simp

end HodgeConjecture.ComplexLinearHomotopy
