module

public import HodgeConjecture.Cycles.FunctionFieldResidue
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-! # Residue degrees over an algebraically closed field -/

@[expose] public section

set_option autoImplicit false

namespace HodgeConjecture.SchemeCycles

open AlgebraicGeometry CategoryTheory

universe u

/-- At a closed point the structural residue map is already an isomorphism.
Since it factors through the residue map of `f`, that map is surjective. -/
theorem residueFieldDegree_eq_one_of_isClosed
    (k : Type u) [Field k] [IsAlgClosed k] {X Y : Scheme.{u}}
    (p : Y ⟶ Spec (.of k)) (f : X ⟶ Y) [LocallyOfFiniteType (f ≫ p)]
    (x : X) (hx : IsClosed ({x} : Set X)) :
    residueFieldDegree f x = 1 := by
  let e := residueFieldIsoBase (f ≫ p) x hx
  let a := Spec.preimage (Y.fromSpecResidueField (f.base x) ≫ p)
  have ha : a ≫ f.residueFieldMap x = e.inv := by
    apply Spec.map_injective
    rw [Spec.map_comp, show Spec.map a = _ from Spec.map_preimage _,
      Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField_assoc]
    exact (SpecMap_residueFieldIsoBase_inv (f ≫ p) x hx).symm
  let : Algebra (Y.residueField (f.base x)) (X.residueField x) :=
    (f.residueFieldMap x).hom.toAlgebra
  change Module.finrank (Y.residueField (f.base x)) (X.residueField x) = 1
  apply finrank_eq_one (1 : X.residueField x) one_ne_zero
  intro w
  obtain ⟨c, hc⟩ := e.symm.commRingCatIsoToRingEquiv.surjective w
  refine ⟨a c, ?_⟩
  change (a ≫ f.residueFieldMap x) c * 1 = w
  rw [ha, mul_one]
  exact hc

end HodgeConjecture.SchemeCycles
