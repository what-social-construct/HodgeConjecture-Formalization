module

public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Detection of a prescribed class modulo a known subspace

Fix the family of available directions before testing the class. Each
separating functional may see a different member of the family. Their
span recovers the chosen coset. A single successful test does not suffice.
-/

@[expose] public section

set_option autoImplicit false

namespace HodgeConjecture.Residual

open LinearMap

variable {V ι : Type*} [AddCommGroup V] [Module ℚ V]
  (B : Submodule ℚ V) (D : ι → Submodule ℚ V) (α : V)

/-- Recovery modulo B is equivalent to detection by every functional
that vanishes on B and sees the chosen class. -/
theorem mem_iff_detected :
    α ∈ B ⊔ ⨆ i, D i ↔
      ∀ φ : Module.Dual ℚ V, (∀ b ∈ B, φ b = 0) → φ α ≠ 0 →
        ∃ i, ∃ v ∈ D i, φ v ≠ 0 := by
  constructor
  · intro h φ hB hα
    by_contra hn
    apply hα
    have hle : B ⊔ ⨆ i, D i ≤ ker φ := by
      refine sup_le (fun b hb ↦ mem_ker.mpr (hB b hb)) (iSup_le ?_)
      intro i v hv
      exact mem_ker.mpr (by by_contra h'; exact hn ⟨i, v, hv, h'⟩)
    exact mem_ker.mp (hle h)
  · intro detect
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
    intro φ hφ
    have vanishes := (Submodule.mem_dualAnnihilator φ).mp hφ
    by_contra hα
    obtain ⟨i, v, hv, hne⟩ := detect φ
      (fun b hb ↦ vanishes b (Submodule.mem_sup_left hb)) hα
    exact hne (vanishes v (Submodule.mem_sup_right (le_iSup D i hv)))

/-- The equivalent growth test quantifies over every intermediate
witnessed span still missing α. No dimension bound is required. -/
theorem mem_iff_enlarge :
    α ∈ B ⊔ ⨆ i, D i ↔
      ∀ C : Submodule ℚ V, B ≤ C → C ≤ B ⊔ ⨆ i, D i → α ∉ C →
        ∃ i, ∃ v ∈ D i, v ∉ C := by
  constructor
  · intro h C hBC _ hα
    by_contra hn
    have hle : B ⊔ ⨆ i, D i ≤ C := by
      refine sup_le hBC (iSup_le ?_)
      intro i v hv
      by_contra h'
      exact hn ⟨i, v, hv, h'⟩
    exact hα (hle h)
  · intro grow
    by_contra hα
    obtain ⟨i, v, hv, hout⟩ := grow _ le_sup_left le_rfl hα
    exact hout (Submodule.mem_sup_right (le_iSup D i hv))

/-- Compatibility is required on each available direction separately.
The representative may be a finite sum from several source subspaces. -/
theorem mem_iff_lift_mod {A : Type*} [AddCommGroup A] [Module ℚ A]
    (cl : A →ₗ[ℚ] V) (L : ι → Submodule ℚ A)
    (compatible : ∀ i, (L i).map cl = D i) :
    α ∈ B ⊔ ⨆ i, D i ↔ ∃ z ∈ ⨆ i, L i, cl z - α ∈ B := by
  have h : (⨆ i, L i).map cl = ⨆ i, D i := by
    rw [Submodule.map_iSup]
    exact iSup_congr compatible
  rw [← h, Submodule.mem_sup]
  constructor
  · rintro ⟨b, hb, _, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨z, hz, by simpa using B.neg_mem hb⟩
  · rintro ⟨z, hz, hb⟩
    exact ⟨_, B.neg_mem hb, _, ⟨z, hz, rfl⟩, by rw [neg_sub, sub_add_cancel]⟩

end HodgeConjecture.Residual
