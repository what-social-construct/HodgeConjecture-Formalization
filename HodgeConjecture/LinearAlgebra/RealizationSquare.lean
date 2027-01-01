module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Algebra.Ring.Idempotent

/-!
# The realization square

The comparison runs horizontally and the idempotents act vertically.
Commutativity identifies the represented part of a summand. Coverage
of its intersection with an independent target is measured by a quotient.
The convention follows Galois Obstruction Theory, section 4.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace HodgeConjecture

open LinearMap

variable {A V : Type*} [AddCommGroup A] [Module ℚ A] [AddCommGroup V] [Module ℚ V]

/-- A pair of compatible linear projectors. A correspondence inducing
the source operator is additional data. -/
structure RealizationSquare (cl : A →ₗ[ℚ] V) where
  alg : Module.End ℚ A
  coh : Module.End ℚ V
  alg_idem : IsIdempotentElem alg
  coh_idem : IsIdempotentElem coh
  commutes : ∀ a, cl (alg a) = coh (cl a)

namespace RealizationSquare

/-- Compatibility is exactly the vanishing of both off-diagonal blocks. -/
theorem commutes_iff_offDiagonal (cl : A →ₗ[ℚ] V) (P : Module.End ℚ A)
    (Q : Module.End ℚ V) (hQ : IsIdempotentElem Q) :
    (∀ a, cl (P a) = Q (cl a)) ↔
      (∀ a, (1 - Q) (cl (P a)) = 0) ∧ (∀ a, Q (cl ((1 - P) a)) = 0) := by
  have h (v) : Q (Q v) = Q v := LinearMap.congr_fun hQ v
  simp only [sub_apply, Module.End.one_apply, map_sub, sub_eq_zero]
  constructor
  · intro e
    exact ⟨fun a ↦ by rw [e, h], fun a ↦ by rw [e, h]⟩
  · rintro ⟨l, r⟩ a
    exact (l a).trans (r a).symm

variable {cl : A →ₗ[ℚ] V} (s : RealizationSquare cl)

/-- Simultaneous passage to the two complementary summands. -/
def compl : RealizationSquare cl where
  alg := 1 - s.alg
  coh := 1 - s.coh
  alg_idem := s.alg_idem.one_sub
  coh_idem := s.coh_idem.one_sub
  commutes a := by simp only [sub_apply, Module.End.one_apply, map_sub, s.commutes]

/-- Projecting any lift gives a lift in the correct source summand. -/
theorem map_range :
    (range s.alg).map cl = range s.coh ⊓ range cl := by
  apply le_antisymm
  · rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨⟨cl a, (s.commutes a).symm⟩, ⟨s.alg a, rfl⟩⟩
  · rintro _ ⟨⟨v, hv⟩, ⟨a, rfl⟩⟩
    refine ⟨s.alg a, ⟨a, rfl⟩, ?_⟩
    rw [s.commutes, ← hv]
    exact LinearMap.congr_fun s.coh_idem v

/-- The extra hypothesis needed for coverage of a whole summand. -/
theorem range_eq_map_iff :
    range s.coh = (range s.alg).map cl ↔ range s.coh ≤ range cl := by
  rw [s.map_range, eq_comm, inf_eq_left]

/-- The projected target, before any restriction to represented classes. -/
def part (E : Submodule ℚ V) : Submodule ℚ V := range s.coh ⊓ E

/-- The comap along inclusion intersects the denominator with E.
Classes of the proposed map need not all lie in E. -/
abbrev Obstruction (E : Submodule ℚ V) :=
  ↥(s.part E) ⧸ ((range s.alg).map cl).comap (s.part E).subtype

theorem obstruction_iff_lift (E : Submodule ℚ V) :
    Subsingleton (s.Obstruction E) ↔ s.part E ≤ (range s.alg).map cl := by
  rw [Submodule.Quotient.subsingleton_iff, eq_top_iff]
  constructor
  · intro h v hv
    exact h (show (⟨v,hv⟩ : s.part E) ∈ ⊤ from trivial)
  · intro h v _
    exact h v.property

/-- Vanishing asks only for coverage of the projected target. -/
theorem obstruction_iff (E : Submodule ℚ V) :
    Subsingleton (s.Obstruction E) ↔ s.part E ≤ range cl := by
  rw [s.obstruction_iff_lift, s.map_range]
  exact ⟨fun h ↦ h.trans inf_le_right, fun h ↦ le_inf inf_le_left h⟩

/-- Stability lets us split a class within E. Vanishing on both
summands is then equivalent to coverage of the entire target. -/
theorem coverage_iff (E : Submodule ℚ V) (stable : ∀ v ∈ E, s.coh v ∈ E) :
    E ≤ range cl ↔ Subsingleton (s.Obstruction E) ∧ Subsingleton (s.compl.Obstruction E) := by
  rw [s.obstruction_iff, s.compl.obstruction_iff]
  constructor
  · intro h
    exact ⟨le_trans inf_le_right h, le_trans inf_le_right h⟩
  · rintro ⟨h,k⟩ v hv
    have hp := stable v hv
    have h₁ : s.coh v ∈ range cl := h ⟨⟨v,rfl⟩, hp⟩
    have h₂ : v - s.coh v ∈ range cl := k ⟨⟨v,rfl⟩, E.sub_mem hv hp⟩
    simpa only [sub_add_cancel] using (range cl).add_mem h₂ h₁

end RealizationSquare
end HodgeConjecture
