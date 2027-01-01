module

public import HodgeConjecture.LinearAlgebra.PairingCorrection
public import HodgeConjecture.Realization.CollapseEvaluation
public import HodgeConjecture.Realization.FourfoldDetection

/-!
# Correct the evaluations and recover the descended class

A topological preimage on the special fiber is a consequence of the
matrix equations. The independent algebraic input expresses the remainder
using adjoints on smooth projective threefolds. The output gives the Chow
witness with the same coefficients and the same sources.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.GeometricHodge.Fourfold

open CategoryTheory LinearMap SingularCochains SingularHomologyEvaluation

variable {X : Variety} (A : Ambient X) {Y : TopCat.{0}} (q : SchemeBetti.space X.map ⟶ Y)
  {I J L : Type*} [Fintype J] [Fintype L] (γ : I → ker (push q 4))
  (hγ : Submodule.span ℚ (Set.range γ) = ⊤) (Z : J → Chow X.map X.dim 2)
  (S : L → Section X) (C : ∀ l, Comparison A (S l))

/-- A chosen corrected class only needs lifts for the sources actually used.
The input is a cohomological decomposition on smaller varieties. -/
theorem transport (α : E X) (z : Chow X.map X.dim 2) (η : ∀ l, (S l).H)
    (decomp : α - A.clH z = ∑ l, (C l).adjoint (η l)) :
    ∃ w : ∀ l, Chow (S l).Y.map (S l).Y.dim 1,
      (∀ l, (C l).clH (w l) = η l) ∧
      A.clH (z + ∑ l, (C l).push (w l)) = α := by
  have hl (l : L) : ∃ b, (C l).clH b = η l := by
    obtain ⟨b, hb⟩ := (C l).lefschetz _ (η l).property
    exact ⟨b, Subtype.ext hb⟩
  choose w hw using hl
  refine ⟨w, hw, ?_⟩
  have h (l : L) : A.clH ((C l).push (w l)) = (C l).adjoint (η l) :=
    (LinearMap.congr_fun (C l).square (w l)).trans (congrArg (C l).adjoint (hw l))
  rw [map_add, map_sum]
  simp only [h, ← decomp, add_sub_cancel]

include hγ in
/-- A single successful solution of the equations suffices if its own
remainder can be recovered. No condition on other solutions is needed. -/
theorem chosen (α : E X) (c : J → ℚ)
    (hc : (Matrix.of fun i j ↦ Collapse.evaluate q (E X) (A.clH (Z j)) (γ i)).mulVec c =
      fun i ↦ Collapse.evaluate q (E X) α (γ i))
    (recover : let β := α - A.clH (∑ j, c j • Z j)
      (∃ u, cohomologyPullback q 4 u = β.val) →
        ∃ η : ∀ l, (S l).H, β = ∑ l, (C l).adjoint (η l)) :
    (∃ u, cohomologyPullback q 4 u = (α - A.clH (∑ j, c j • Z j)).val) ∧
    ∃ w : ∀ l, Chow (S l).Y.map (S l).Y.dim 1,
      A.clH ((∑ j, c j • Z j) + ∑ l, (C l).push (w l)) = α := by
  have hd := (PairingCorrection.mulVec_iff (Collapse.evaluate q (E X)) A.clH Z γ hγ α c).mp hc
  rw [Collapse.ker_evaluate] at hd
  obtain ⟨η, he⟩ := recover hd
  obtain ⟨w, _, hw⟩ := transport A S C α _ η he
  exact ⟨hd, w, hw⟩

include hγ in
/-- Only the evaluation of the chosen class must lie in the column span.
The transport hypothesis is tested only on remainders that descend. -/
theorem reconstruct (α : E X)
    (correction : Collapse.evaluate q (E X) α ∈ Submodule.span ℚ
      (Set.range fun j ↦ Collapse.evaluate q (E X) (A.clH (Z j))))
    (recover : ∀ c : J → ℚ,
      let β := α - A.clH (∑ j, c j • Z j)
      (∃ u, cohomologyPullback q 4 u = β.val) →
        ∃ η : ∀ l, (S l).H, β = ∑ l, (C l).adjoint (η l)) :
    ∃ (c : J → ℚ) (w : ∀ l, Chow (S l).Y.map (S l).Y.dim 1),
      (∃ u, cohomologyPullback q 4 u = (α - A.clH (∑ j, c j • Z j)).val) ∧
      A.clH ((∑ j, c j • Z j) + ∑ l, (C l).push (w l)) = α := by
  let e := Collapse.evaluate q (E X)
  obtain ⟨c, hc⟩ := (PairingCorrection.exists_mulVec_iff e A.clH Z γ hγ α).mpr correction
  obtain ⟨hd, w, hw⟩ := chosen A q γ hγ Z S C α c hc (recover c)
  exact ⟨c, w, hd, hw⟩

end HodgeConjecture.GeometricHodge.Fourfold
