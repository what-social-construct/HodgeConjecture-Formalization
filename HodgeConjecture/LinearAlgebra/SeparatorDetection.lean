module

public import HodgeConjecture.LinearAlgebra.ResidualDetection

/-!
# Detecting the dual of a separator by restriction

The pairing only represents functionals on E. The targets of restriction
may be full cohomology groups. Only the zero tests enter the criterion.
-/

@[expose] public section

set_option autoImplicit false

namespace HodgeConjecture.Separator

variable {E D ι : Type*} {F : ι → Type*}
  [AddCommGroup E] [Module ℚ E] [AddCommGroup D] [Module ℚ D]
  [∀ i, AddCommGroup (F i)] [∀ i, Module ℚ (F i)]
  (pair : D ≃ₗ[ℚ] Module.Dual ℚ E) (B : Submodule ℚ E) (r : ∀ i, D →ₗ[ℚ] F i)

/-- The common invisible part of the annihilator of the witnessed span. -/
def undetected : Submodule ℚ D :=
  B.dualAnnihilator.comap pair.toLinearMap ⊓ ⨅ i, LinearMap.ker (r i)

theorem mem_undetected (β : D) : β ∈ undetected pair B r ↔
    (∀ b ∈ B, pair β b = 0) ∧ ∀ i, r i β = 0 := by
  simp only [undetected, Submodule.mem_inf, Submodule.mem_comap,
    LinearEquiv.coe_coe, Submodule.mem_dualAnnihilator, Submodule.mem_iInf, LinearMap.mem_ker]

/-- The section may depend on the separator of the prescribed class. -/
def Detects (α : E) : Prop :=
  ∀ β : D, (∀ b ∈ B, pair β b = 0) → pair β α ≠ 0 → ∃ i, r i β ≠ 0

theorem detects_iff (α : E) :
    Detects pair B r α ↔ ∀ β ∈ undetected pair B r, pair β α = 0 := by
  constructor
  · intro hd β hβ
    obtain ⟨hB, hr⟩ := (mem_undetected pair B r β).mp hβ
    by_contra h
    obtain ⟨i, hi⟩ := hd β hB h
    exact hi (hr i)
  · intro hk β hB ha
    by_contra h
    exact ha (hk β ((mem_undetected pair B r β).mpr
      ⟨hB, fun i ↦ by by_contra hi; exact h ⟨i, hi⟩⟩))

theorem all_iff : (∀ α, Detects pair B r α) ↔ undetected pair B r = ⊥ := by
  constructor
  · intro h
    apply eq_bot_iff.mpr
    intro β hβ
    rw [Submodule.mem_bot]
    apply pair.injective
    rw [map_zero]
    exact LinearMap.ext (fun α ↦ (detects_iff pair B r α).mp (h α) β hβ)
  · intro h α
    apply (detects_iff pair B r α).mpr
    intro β hβ
    rw [h, Submodule.mem_bot] at hβ
    rw [hβ, map_zero, LinearMap.zero_apply]

/-- Adjointness in the form needed for recovery. No bound on the number
of sections and no choice of a single detecting section for all β. -/
theorem recovery_iff (M : ι → Submodule ℚ E)
    (adj : ∀ i β, r i β = 0 ↔ ∀ v ∈ M i, pair β v = 0) (α : E) :
    α ∈ B ⊔ ⨆ i, M i ↔ Detects pair B r α := by
  rw [Residual.mem_iff_detected]
  constructor
  · intro h β hB ha
    obtain ⟨i, v, hv, hn⟩ := h (pair β) hB ha
    exact ⟨i, fun he ↦ hn ((adj i β).mp he v hv)⟩
  · intro h φ hB ha
    obtain ⟨β, rfl⟩ := pair.surjective φ
    obtain ⟨i, hi⟩ := h β hB ha
    by_contra hn
    apply hi
    exact (adj i β).mpr (fun v hv ↦ by by_contra h'; exact hn ⟨i, v, hv, h'⟩)

end HodgeConjecture.Separator
