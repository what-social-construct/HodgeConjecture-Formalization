module

public import Mathlib.Algebra.Module.Rat
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The two obstructions attached to evaluation

The evaluation quotient uses only the image of the given space. Matching
an evaluation modulo the witnessed subspace leaves a canonical class in
the kernel modulo its witnessed classes.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace HodgeConjecture.CollapseObstruction

open LinearMap

variable {E F : Type*} [AddCommGroup E] [Module ℚ E] [AddCommGroup F] [Module ℚ F]
  (e : E →ₗ[ℚ] F) (C : Submodule ℚ E)

/-- Inclusion of the kernel induces the first arrow of the sequence. -/
def includeKernel : ((ker e) ⧸ C.comap (ker e).subtype) →ₗ[ℚ] E ⧸ C :=
  (C.comap (ker e).subtype).mapQ C (ker e).subtype le_rfl

/-- Evaluation modulo the evaluations already witnessed by C. -/
def evalQuot : (E ⧸ C) →ₗ[ℚ] (range e) ⧸ C.map e.rangeRestrict :=
  C.mapQ _ e.rangeRestrict (Submodule.le_comap_map _ _)

theorem includeKernel_injective : Function.Injective (includeKernel e C) := by
  rw [← ker_eq_bot, includeKernel, Submodule.ker_mapQ, Submodule.mkQ_map_self]

theorem range_includeKernel : range (includeKernel e C) = ker (evalQuot e C) := by
  rw [includeKernel, Submodule.range_mapQ, Submodule.range_subtype, evalQuot,
    Submodule.ker_mapQ, Submodule.comap_map_eq, ker_rangeRestrict, Submodule.map_sup,
    Submodule.mkQ_map_self, bot_sup_eq]

theorem evalQuot_surjective : Function.Surjective (evalQuot e C) := by
  rw [← range_eq_top, evalQuot, Submodule.range_mapQ, range_rangeRestrict,
    Submodule.map_top, Submodule.range_mkQ]

theorem shortExact :
    Function.Injective (includeKernel e C) ∧
    range (includeKernel e C) = ker (evalQuot e C) ∧
    Function.Surjective (evalQuot e C) :=
  ⟨includeKernel_injective e C, range_includeKernel e C, evalQuot_surjective e C⟩

/-- The first obstruction vanishes precisely when a matching correction exists. -/
theorem evalQuot_eq_zero_iff (α : E) :
    evalQuot e C (C.mkQ α) = 0 ↔ ∃ c ∈ C, e c = e α := by
  rw [evalQuot, Submodule.mkQ_apply, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero,
    Submodule.mem_map]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ Subtype.ext_iff

/-- The class left after subtracting a matching correction. -/
def remainder (α c : E) (h : e c = e α) : (ker e) ⧸ C.comap (ker e).subtype :=
  Submodule.Quotient.mk (⟨α - c, mem_ker.mpr (by rw [map_sub, h, sub_self])⟩ : ker e)

theorem includeKernel_remainder (α c : E) (hc : c ∈ C) (h : e c = e α) :
    includeKernel e C (remainder e C α c h) = C.mkQ α := by
  change C.mkQ (α - c) = _
  have hzero : C.mkQ c = 0 := (Submodule.Quotient.mk_eq_zero C).mpr hc
  rw [map_sub, hzero, sub_zero]

theorem remainder_eq (α c c' : E) (hc : c ∈ C) (hc' : c' ∈ C)
    (h : e c = e α) (h' : e c' = e α) :
    remainder e C α c h = remainder e C α c' h' := by
  apply includeKernel_injective e C
  rw [includeKernel_remainder e C α c hc, includeKernel_remainder e C α c' hc']

theorem remainder_eq_zero_iff (α c : E) (hc : c ∈ C) (h : e c = e α) :
    remainder e C α c h = 0 ↔ α ∈ C := by
  rw [← (includeKernel_injective e C).eq_iff, map_zero, includeKernel_remainder e C α c hc]
  exact Submodule.Quotient.mk_eq_zero C

/-- Coverage requires both recovery of the kernel and matching the image of E. -/
theorem coverage_iff : C = ⊤ ↔ ker e ≤ C ∧ C.map e = range e := by
  rw [Submodule.map_eq_range_iff, codisjoint_iff]
  exact ⟨fun h ↦ by simp [h],
    fun ⟨hk, he⟩ ↦ (sup_of_le_left hk).symm.trans he⟩

end HodgeConjecture.CollapseObstruction
