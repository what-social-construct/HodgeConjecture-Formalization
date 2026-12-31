module

public import HodgeConjecture.Realization.Betti.SingularMayerVietorisMaps
public import HodgeConjecture.Realization.Betti.SingularDegreeZeroNaturality
public import HodgeConjecture.Realization.Betti.SingularContractible

/-!
# First cohomology of two contractible open sets with path-connected overlap

Every degree-zero class on the overlap extends as a constant on the first
piece. Its connecting image vanishes, while contractibility of the two
pieces makes the connecting map surjective.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.SingularMayerVietoris

open CategoryTheory SingularDegreeZeroNaturality

/-- A constant on the first piece and zero on the second realize any overlap class. -/
theorem difference_surjective_of_connected_overlap (X : TopCat.{0}) (U V : Set X)
    [PathConnectedSpace ↥(U ∩ V)] : Function.Surjective (difference X U V 0) := by
  intro z
  obtain ⟨x⟩ : Nonempty ↥(U ∩ V) := inferInstance
  let e := SingularCochains.cohomologyZeroIso ↥(U ∩ V)
  let q := SingularDegreeZero.eval _ (e.hom z) x
  refine ⟨(constantClass U q, 0), ?_⟩
  rw [difference_apply, map_zero, sub_zero, intersectionToLeft, pullback_constantClass]
  change e.inv (SingularDegreeZero.constantClass _ q) = z
  rw [show SingularDegreeZero.constantClass _ q = e.hom z from
    SingularDegreeZero.constantClass_eval _ x (e.hom z)]
  simp

theorem h1_of_connected_overlap (X : TopCat.{0}) (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (h : U ∪ V = Set.univ)
    [ContractibleSpace U] [ContractibleSpace V] [PathConnectedSpace ↥(U ∩ V)] :
    Subsingleton (SingularCochains.Cohomology X 1) := by
  have hr : restriction X U V 1 = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    exact Prod.ext (SingularContractible.cohomology_eq_zero U 1 (by decide) _)
      (SingularContractible.cohomology_eq_zero V 1 (by decide) _)
  have hs : Function.Surjective (connecting X U V hU hV h 0) :=
    (ModuleCat.epi_iff_surjective _).mp
      ((unionSequence_exact X U V hU hV h 0).epi_f (by simpa using hr))
  have hz (z : SingularCochains.Cohomology X 1) : z = 0 := by
    obtain ⟨a, rfl⟩ := hs z
    obtain ⟨p, rfl⟩ := difference_surjective_of_connected_overlap X U V a
    exact congrArg (fun f ↦ f p) (difference_comp_connecting X U V hU hV h 0)
  exact ⟨fun a b ↦ (hz a).trans (hz b).symm⟩

end HodgeConjecture.SingularMayerVietoris
