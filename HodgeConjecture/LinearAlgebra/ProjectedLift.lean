module

public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Lifting a projector inside a prescribed subspace

A section of the class map on the prescribed subspace chooses one lift of
each projected class. The resulting projector depends on this choice.
-/

@[expose] public section

set_option autoImplicit false

namespace HodgeConjecture.RealizationSquare

open LinearMap

/-- If every class in the image of `Q` has a representative in `L`, one can
lift `Q` to a projector with image in `L` on which the class map is injective. -/
theorem exists_projected_lift {A V : Type*}
    [AddCommGroup A] [Module ℚ A] [AddCommGroup V] [Module ℚ V]
    (cl : A →ₗ[ℚ] V) (Q : Module.End ℚ V) (L : Submodule ℚ A)
    (hQ : IsIdempotentElem Q) (hl : range Q ≤ L.map cl) :
    ∃ P : Module.End ℚ A, IsIdempotentElem P ∧ (∀ a, cl (P a) = Q (cl a)) ∧
      range P ≤ L ∧ Disjoint (range P) (ker cl) := by
  let f := cl.domRestrict L
  have hr : range Q ≤ range f := by rwa [show range f = L.map cl from range_domRestrict L cl]
  obtain ⟨s, hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  let r := Q.codRestrict (range f) (fun v ↦ hr (mem_range_self Q v))
  let P : Module.End ℚ A := L.subtype.comp (s.comp (r.comp cl))
  have hcl (a : A) : cl (P a) = Q (cl a) :=
    congrArg Subtype.val (DFunLike.congr_fun hs (r (cl a)))
  have hp (a : A) : P (P a) = P a := by
    have he : r (cl (P a)) = r (cl a) := by
      apply Subtype.ext
      change Q (cl (P a)) = Q (cl a)
      rw [hcl]
      exact DFunLike.congr_fun (show Q * Q = Q from hQ) (cl a)
    exact congrArg (L.subtype.comp s) he
  refine ⟨P, LinearMap.ext hp, hcl, ?_, Submodule.disjoint_def.mpr ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact (s (r (cl a))).property
  · rintro _ ⟨a, rfl⟩ ha
    rw [← hp a]
    change (L.subtype.comp (s.comp r)) (cl (P a)) = 0
    rw [mem_ker.mp ha, map_zero]

end HodgeConjecture.RealizationSquare
