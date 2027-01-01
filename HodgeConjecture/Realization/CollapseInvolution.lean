module

public import HodgeConjecture.Realization.Betti.Collapse

/-!
# The fixed classes and the vanishing space of an involution

A collapse has precisely the invariant classes as pullbacks if and only
if it kills precisely the anti-invariant homology. The comparison uses
rational singular evaluation without any finite-dimensional hypothesis.
-/

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.Collapse

open CategoryTheory SingularCochains SingularHomologyEvaluation LinearMap

variable {X Y : TopCat.{0}}

/-- Invariance is equivalent to annihilating anti-invariant cycles. -/
private theorem annihilates_iff_fixed (s : X ⟶ X) (n : ℕ) (hs : s ≫ s = 𝟙 X)
    (x : Cohomology X n) :
    evaluation X n x ∈ (ker (push s n + LinearMap.id)).dualAnnihilator ↔
      x ∈ ker ((cohomologyPullback s n).hom - LinearMap.id) := by
  rw [Submodule.mem_dualAnnihilator, mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
  change _ ↔ cohomologyPullback s n x = x
  constructor
  · intro h
    apply (evaluation X n).injective
    apply LinearMap.ext
    intro γ
    have hsq : push s n (push s n γ) = γ := by
      apply SingularHomologyEvaluation.ext
      intro z
      rw [← natural, ← natural]
      change evaluation X n ((cohomologyPullback s n ≫ cohomologyPullback s n) z) γ = _
      rw [← cohomologyPullback_comp, hs, cohomologyPullback_id]
      rfl
    have hγ : push s n γ - γ ∈ ker (push s n + LinearMap.id) := by
      rw [mem_ker, LinearMap.add_apply, LinearMap.id_apply, map_sub, hsq, sub_add_sub_cancel, sub_self]
    rw [natural, ← sub_eq_zero, ← map_sub]
    exact h _ hγ
  · intro hx γ hγ
    rw [mem_ker, LinearMap.add_apply, LinearMap.id_apply] at hγ
    have h := congrArg (evaluation X n x) hγ
    rwa [map_add, ← natural, hx, map_zero, add_self_eq_zero] at h

/-- Pullback identifies the fixed space exactly when pushforward has
the anti-invariant space as its kernel. -/
theorem fixed_iff_anti (q : X ⟶ Y) (s : X ⟶ X) (n : ℕ) (hs : s ≫ s = 𝟙 X) :
    range (cohomologyPullback q n).hom = ker ((cohomologyPullback s n).hom - LinearMap.id) ↔
      ker (push q n) = ker (push s n + LinearMap.id) := by
  conv_rhs => rw [← Subspace.dualAnnihilator_inj]
  have h (x : Cohomology X n) :
      evaluation X n x ∈ (ker (push q n)).dualAnnihilator ↔
        x ∈ range (cohomologyPullback q n).hom :=
    (Submodule.mem_dualAnnihilator _).trans (descends_iff q x).symm
  constructor
  · intro he
    ext φ
    obtain ⟨x, rfl⟩ := (evaluation X n).surjective φ
    rw [h, he, annihilates_iff_fixed s n hs]
  · intro he
    ext x
    rw [← h, he, annihilates_iff_fixed s n hs]

end HodgeConjecture.Collapse
