module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Algebra.Field.Rat

/-!
# Simultaneous correction by a rational pairing matrix

The rows test a spanning family in the vanishing space. The columns
record evaluations of chosen algebraic classes. Only the column family
needs to be finite, and neither family needs to be independent.
-/

@[expose] public section

set_option autoImplicit false

namespace HodgeConjecture.PairingCorrection

variable {A E K I J : Type*} [AddCommGroup A] [Module ℚ A]
  [AddCommGroup E] [Module ℚ E] [AddCommGroup K] [Module ℚ K] [Fintype J]
  (e : E →ₗ[ℚ] Module.Dual ℚ K) (cl : A →ₗ[ℚ] E)
  (Z : J → A) (γ : I → K) (hγ : Submodule.span ℚ (Set.range γ) = ⊤) (α : E)

include hγ in
/-- Solving the pairing equations puts the explicit remainder in the kernel. -/
theorem mulVec_iff (c : J → ℚ) :
    (Matrix.of fun i j ↦ e (cl (Z j)) (γ i)).mulVec c = (fun i ↦ e α (γ i)) ↔
      α - cl (∑ j, c j • Z j) ∈ LinearMap.ker e := by
  have row (i : I) :
      (Matrix.of fun i j ↦ e (cl (Z j)) (γ i)).mulVec c i =
        e (cl (∑ j, c j • Z j)) (γ i) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, map_sum, map_smul,
      LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, mul_comm]
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
  constructor
  · intro h
    exact LinearMap.ext_on_range hγ fun i ↦ (congrFun h i).symm.trans (row i)
  · intro h
    funext i
    rw [row, ← h]

include hγ in
/-- The columns need only span the evaluation of the chosen class. -/
theorem exists_mulVec_iff :
    (∃ c : J → ℚ, (Matrix.of fun i j ↦ e (cl (Z j)) (γ i)).mulVec c =
      (fun i ↦ e α (γ i))) ↔
      e α ∈ Submodule.span ℚ (Set.range fun j ↦ e (cl (Z j))) := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  refine exists_congr fun c ↦ ?_
  rw [mulVec_iff e cl Z γ hγ α c, LinearMap.mem_ker, map_sub, sub_eq_zero]
  simp only [map_sum, map_smul]
  exact eq_comm

/-- Both diagonal pairings can be nonzero even though the readings
`(1, 0)` cannot be matched simultaneously. -/
theorem all_ones_counterexample :
    let M := Matrix.of fun (_ _ : Fin 2) ↦ (1 : ℚ)
    (∀ i, M i i ≠ 0) ∧ ¬ ∃ c : Fin 2 → ℚ,
      M.mulVec c = fun i ↦ if i = 0 then 1 else 0 := by
  intro M
  refine ⟨fun _ ↦ one_ne_zero, ?_⟩
  rintro ⟨c, hc⟩
  have h : M.mulVec c 0 = M.mulVec c 1 := rfl
  simp [hc] at h

end HodgeConjecture.PairingCorrection
