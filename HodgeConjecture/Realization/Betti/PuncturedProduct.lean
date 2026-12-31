module

public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Normed.Module.Basic

/-!
# An open cover of a punctured product

Deleting either closed half-axis leaves a set star-convex at the opposite
pole. The two sets cover the punctured product, and their intersection
has a free real coordinate. This also works when E is the zero space.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace HodgeConjecture.PuncturedProduct

open ContinuousMap

variable (E : Type) [NormedAddCommGroup E]

/-- For a nonzero pole, discard the opposite closed half-axis. -/
def cut (s : ℝ) : Set (ℝ × E) :=
  {y | 0 < s * y.1 ∨ y.2 ≠ 0}

/-- Remove the nonpositive half-axis. -/
def U : Set ↥({(0 : ℝ × E)}ᶜ : Set (ℝ × E)) := Subtype.val ⁻¹' cut E 1

/-- Remove the nonnegative half-axis. -/
def V : Set ↥({(0 : ℝ × E)}ᶜ : Set (ℝ × E)) := Subtype.val ⁻¹' cut E (-1)

private theorem open_cut (s : ℝ) : IsOpen (cut E s) :=
  (isOpen_lt continuous_const (continuous_const.mul continuous_fst)).union
    (isOpen_ne_fun continuous_snd continuous_const)

theorem open_U : IsOpen (U E) := (open_cut E 1).preimage continuous_subtype_val

theorem open_V : IsOpen (V E) := (open_cut E (-1)).preimage continuous_subtype_val

theorem cover : U E ∪ V E = Set.univ := by
  refine Set.eq_univ_of_forall fun y ↦ ?_
  by_cases h : y.val.2 = 0
  · have ht : y.val.1 ≠ 0 := fun ht ↦ y.property (Prod.ext ht h)
    simpa [U, V, cut, h] using ht.lt_or_gt.symm
  · exact Or.inl (Or.inr h)

variable [NormedSpace ℝ E]

private theorem contractible_cut (s : ℝ) (hs : s ≠ 0) :
    ContractibleSpace ↥((Subtype.val ⁻¹' cut E s) :
      Set ↥({(0 : ℝ × E)}ᶜ : Set (ℝ × E))) := by
  have hp : (s, (0 : E)) ∈ cut E s := Or.inl (mul_self_pos.mpr hs)
  have hstar : StarConvex ℝ (s, (0 : E)) (cut E s) := by
    intro y hy a b ha hb hab
    rcases hb.eq_or_lt with hb | hb
    · subst b
      rw [add_zero] at hab
      simpa [hab] using hp
    rcases hy with h | h
    · left
      change 0 < s * (a * s + b * y.1)
      rw [mul_add, mul_left_comm s a, mul_left_comm s b]
      exact add_pos_of_nonneg_of_pos (mul_nonneg ha (mul_self_nonneg _)) (mul_pos hb h)
    · right
      change a • (0 : E) + b • y.2 ≠ 0
      rw [smul_zero, zero_add]
      exact smul_ne_zero hb.ne' h
  have hn : (0 : ℝ × E) ∉ cut E s := by simp [cut]
  let e : ↥((Subtype.val ⁻¹' cut E s) : Set ↥({(0 : ℝ × E)}ᶜ : Set (ℝ × E))) ≃ₜ
      ↥(cut E s) :=
    { toFun := fun y ↦ ⟨y.val.val, y.property⟩
      invFun := fun y ↦ ⟨⟨y.val, fun h ↦ hn (h ▸ y.property)⟩, y.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact e.contractibleSpace_iff.mpr (hstar.contractibleSpace ⟨_, hp⟩)

theorem contractible_U : ContractibleSpace (U E) :=
  contractible_cut E 1 one_ne_zero

theorem contractible_V : ContractibleSpace (V E) :=
  contractible_cut E (-1) (neg_ne_zero.mpr one_ne_zero)

/-- The intersection is the complement of the entire real axis. -/
def overlapHomeomorph :
    ↥(U E ∩ V E) ≃ₜ ℝ × ↥({(0 : E)}ᶜ : Set E) where
  toFun y := (y.val.val.1, ⟨y.val.val.2, by
    intro h
    have h₁ := y.property.1.resolve_right (not_not.mpr h)
    have h₂ := y.property.2.resolve_right (not_not.mpr h)
    rw [one_mul] at h₁
    rw [neg_one_mul, neg_pos] at h₂
    exact h₁.not_gt h₂⟩)
  invFun z := ⟨⟨(z.1, z.2.val), fun h ↦ z.2.property (congrArg Prod.snd h)⟩,
    Or.inr z.2.property, Or.inr z.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Forgetting the real coordinate is a homotopy equivalence. -/
def overlap : ↥(U E ∩ V E) ≃ₕ ↥({(0 : E)}ᶜ : Set E) :=
  (overlapHomeomorph E).toHomotopyEquiv.trans
    (((ContractibleSpace.hequiv_unit ℝ).some.prodCongr (HomotopyEquiv.refl _)).trans
      (Homeomorph.uniqueProd Unit _).toHomotopyEquiv)

end HodgeConjecture.PuncturedProduct
