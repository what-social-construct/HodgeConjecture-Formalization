module

public import HodgeConjecture.LinearAlgebra.SeparatorDetection

/-!
# Relations among local vanishing cycles

For finitely many local spaces the dual of their product is the direct
sum of the duals. The kernel below records relations on the nearby space.
The spaces used for detection are separate inputs, allowing a geometric
comparison to use only an eligible subquotient of the raw relations.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace HodgeConjecture.Separator

section Relations

variable {Hnear κ : Type*} {V : κ → Type*}
  [AddCommGroup Hnear] [Module ℚ Hnear] [∀ p, AddCommGroup (V p)] [∀ p, Module ℚ (V p)]

/-- Relations annihilate every simultaneous local reading of a nearby class. -/
def rawRelations (s : Hnear →ₗ[ℚ] (∀ p, V p)) :
    Submodule ℚ (Module.Dual ℚ (∀ p, V p)) :=
  LinearMap.ker s.dualMap

theorem mem_rawRelations_iff (s : Hnear →ₗ[ℚ] (∀ p, V p)) (u : Module.Dual ℚ (∀ p, V p)) :
    u ∈ rawRelations s ↔ ∀ x, u (s x) = 0 := by
  rw [rawRelations, LinearMap.mem_ker, LinearMap.ext_iff]
  rfl

end Relations

/-- Both tests together detect a nonzero reading. The equality
`P + (1 - P) = 1` suffices even without idempotence. -/
private theorem nonzero_iff_split {W : Type*} [AddCommGroup W] [Module ℚ W]
    (l : Module.Dual ℚ W) (P : Module.End ℚ W) :
    l ≠ 0 ↔ ∃ u, l (P u) ≠ 0 ∨ l ((1 - P) u) ≠ 0 := by
  constructor
  · intro h
    obtain ⟨u, hu⟩ := not_forall.mp (mt LinearMap.ext h)
    refine ⟨u, or_iff_not_imp_left.mpr fun hp ↦ ?_⟩
    rw [LinearMap.sub_apply, Module.End.one_apply, map_sub, not_ne_iff.mp hp, sub_zero]
    exact hu
  · rintro ⟨u, hu⟩ rfl
    simp at hu

/-- Comparing vanishing only on separators suffices. The chosen relation
and the summand on which it is seen may depend on the separator. -/
theorem detects_iff_split_relations {E D ι : Type*} {F R : ι → Type*}
    [AddCommGroup E] [Module ℚ E] [AddCommGroup D] [Module ℚ D]
    [∀ i, AddCommGroup (F i)] [∀ i, Module ℚ (F i)]
    [∀ i, AddCommGroup (R i)] [∀ i, Module ℚ (R i)]
    (pair : D ≃ₗ[ℚ] Module.Dual ℚ E) (B : Submodule ℚ E)
    (r : ∀ i, D →ₗ[ℚ] F i) (ρ : ∀ i, D →ₗ[ℚ] Module.Dual ℚ (R i))
    (α : E) (P : ∀ i, Module.End ℚ (R i))
    (compare : ∀ i β, (∀ b ∈ B, pair β b = 0) → pair β α ≠ 0 →
      (r i β = 0 ↔ ρ i β = 0)) :
    Detects pair B r α ↔ ∀ β, (∀ b ∈ B, pair β b = 0) → pair β α ≠ 0 →
      ∃ i u, ρ i β (P i u) ≠ 0 ∨ ρ i β ((1 - P i) u) ≠ 0 := by
  unfold Detects
  refine forall_congr' fun β ↦ forall_congr' fun hB ↦ forall_congr' fun hα ↦ ?_
  exact exists_congr fun i ↦ (compare i β hB hα).not.trans (nonzero_iff_split _ _)

end HodgeConjecture.Separator
