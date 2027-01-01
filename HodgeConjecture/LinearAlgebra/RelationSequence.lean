module

public import HodgeConjecture.LinearAlgebra.RelationDetection

/-!
# What exactness gives for rational vanishing-cycle relations

Write s, δ, sp for three consecutive arrows from nearby cohomology
to local data, special cohomology and nearby cohomology one degree up.
Only their exactness is used. This does not construct a degeneration or
select the weight-zero Hodge part of its relations.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace HodgeConjecture.Separator

open LinearMap

variable {H κ S N : Type*} {V : κ → Type*}
  [AddCommGroup H] [Module ℚ H] [AddCommGroup S] [Module ℚ S]
  [AddCommGroup N] [Module ℚ N] [∀ p, AddCommGroup (V p)] [∀ p, Module ℚ (V p)]
  (s : H →ₗ[ℚ] (∀ p, V p)) (δ : (∀ p, V p) →ₗ[ℚ] S) (sp : S →ₗ[ℚ] N)

/-- Every raw relation gives a reading independent of the local lift.
The arrows are exact at the two middle terms. -/
theorem exists_reading (left : ker δ = range s) (right : ker sp = range δ) :
    ∃ ρ : S →ₗ[ℚ] Module.Dual ℚ (rawRelations s),
      (∀ v (u : rawRelations s), ρ (δ v) u = u.val v) ∧
      ∀ x, sp x = 0 → (ρ x = 0 ↔ x = 0) := by
  let a := (rawRelations s).subtype.flip
  have hk : ker δ ≤ ker a := by
    rw [left]
    rintro _ ⟨x, rfl⟩
    apply mem_ker.mpr
    apply LinearMap.ext
    intro u
    exact (mem_rawRelations_iff s _).mp u.property x
  let f := ((ker δ).liftQ a hk).comp δ.quotKerEquivRange.symm.toLinearMap
  obtain ⟨ρ, hρ⟩ := f.exists_extend
  have he (v : ∀ p, V p) : ρ (δ v) = a v := by
    change (ρ.comp (range δ).subtype) (δ.rangeRestrict v) = _
    rw [hρ]
    change (ker δ).liftQ a hk
      (δ.quotKerEquivRange.symm (δ.quotKerEquivRange (Submodule.Quotient.mk v))) = _
    rw [LinearEquiv.symm_apply_apply]
    rfl
  refine ⟨ρ, fun v u ↦ LinearMap.congr_fun (he v) u, ?_⟩
  intro x hx
  obtain ⟨v, rfl⟩ := right.le (mem_ker.mpr hx)
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, map_zero]⟩
  rw [he] at h
  apply mem_ker.mp
  rw [left]
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
  intro u hu
  have hr : u ∈ rawRelations s :=
    (mem_rawRelations_iff s u).mpr fun y ↦
      (Submodule.mem_dualAnnihilator u).mp hu _ ⟨y, rfl⟩
  exact LinearMap.congr_fun h ⟨u, hr⟩

/-- On a prescribed class of tests (for instance primitive separators),
vanishing after specialization and comparison with resolution give the
zero test used by `detects_iff_split_relations` on the raw relation space. -/
theorem exists_restriction_reading (left : ker δ = range s) (right : ker sp = range δ)
    {D F : Type*} [AddCommGroup D] [Module ℚ D] [AddCommGroup F] [Module ℚ F]
    (res : D →ₗ[ℚ] S) (pull : D →ₗ[ℚ] F) (test : D → Prop)
    (primitive : ∀ β, test β → sp (res β) = 0)
    (resolved : ∀ β, test β → (pull β = 0 ↔ res β = 0)) :
    ∃ ρ : D →ₗ[ℚ] Module.Dual ℚ (rawRelations s),
      (∀ β v, δ v = res β → ∀ u : rawRelations s, ρ β u = u.val v) ∧
      ∀ β, test β → (pull β = 0 ↔ ρ β = 0) := by
  obtain ⟨l, he, hf⟩ := exists_reading s δ sp left right
  refine ⟨l.comp res, ?_, fun β h ↦ (resolved β h).trans (hf _ (primitive β h)).symm⟩
  intro β v hv u
  rw [comp_apply, ← hv, he]

end HodgeConjecture.Separator
