module

public import Mathlib.AlgebraicGeometry.PullbackCarrier

/-!
# Points of a fiber after extending the residue field

Extension of the residue field can split a point. Every original point
of the fiber is still reached, even for an inseparable extension.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace HodgeConjecture.SchemeCycles.GeometricFiberPoints

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

variable {S W : Scheme.{u}} (f : W ⟶ S) (s : S) {L : Type u} [Field L]
  (b : Spec (.of L) ⟶ Spec (S.residueField s))

/-- The projection from the extended fiber covers precisely the points over `s`. -/
theorem mem_range_iff (w : W) :
    w ∈ Set.range (pullback.fst f (b ≫ S.fromSpecResidueField s)) ↔ f w = s := by
  rw [Scheme.Pullback.range_fst, Set.mem_preimage]
  constructor
  · rintro ⟨x, hx⟩
    exact hx.symm.trans (S.fromSpecResidueField_apply s (b x))
  · intro hw
    exact ⟨default, (S.fromSpecResidueField_apply s (b default)).trans hw.symm⟩

theorem lies_over (x : (pullback f (b ≫ S.fromSpecResidueField s) : Scheme)) :
    f (pullback.fst f (b ≫ S.fromSpecResidueField s) x) = s :=
  (mem_range_iff f s b _).mp ⟨x, rfl⟩

end HodgeConjecture.SchemeCycles.GeometricFiberPoints
