module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.PullbackCarrier

/-!
# Testing graph membership on field-valued pairs

A point of a relative square carries residue-field data. Membership in
the graph is equivalent to equality of the two corresponding morphisms
after applying the endomorphism to the first leg.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace HodgeConjecture.SchemeCycles.GraphPoint

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

variable {S T : Scheme.{u}} (π : T ⟶ S) (g : T ⟶ T) (hg : g ≫ π = π)

def embedding : T ⟶ pullback π π :=
  pullback.lift (𝟙 T) g (by rw [Category.id_comp, hg])

@[reassoc (attr := simp)]
theorem fst : embedding π g hg ≫ pullback.fst π π = 𝟙 T :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem snd : embedding π g hg ≫ pullback.snd π π = g :=
  pullback.lift_snd _ _ _

variable [IsFinite π]

instance closed : IsClosedImmersion (embedding π g hg) := by
  let : IsClosedImmersion (embedding π g hg ≫ pullback.fst π π) := by
    rw [fst]
    infer_instance
  exact IsClosedImmersion.of_comp (embedding π g hg) (pullback.fst π π)

/-- A field-valued pair belongs to the graph exactly when its second
leg is the composite of its first leg with the given endomorphism. -/
theorem mem_iff {L : Type u} [Field L] (a : Spec (.of L) ⟶ pullback π π) :
    a default ∈ Set.range (embedding π g hg) ↔
      a ≫ pullback.snd π π = a ≫ pullback.fst π π ≫ g := by
  constructor
  · intro h
    have : Surjective (pullback.fst a (embedding π g hg)) := by
      rw [surjective_iff, ← Set.range_eq_univ, Scheme.Pullback.range_fst]
      apply Set.eq_univ_of_forall
      intro x
      rw [Subsingleton.elim x default]
      exact h
    have := isIso_of_isClosedImmersion_of_surjective (pullback.fst a (embedding π g hg))
    rw [← cancel_epi (pullback.fst a (embedding π g hg)), ← Category.assoc,
      ← Category.assoc, pullback.condition]
    simp
  · intro h
    have he : a = (a ≫ pullback.fst π π) ≫ embedding π g hg := by
      apply pullback.hom_ext
      · simp
      · simpa using h
    exact ⟨(a ≫ pullback.fst π π) default, congrArg (fun f ↦ f default) he.symm⟩

end HodgeConjecture.SchemeCycles.GraphPoint
