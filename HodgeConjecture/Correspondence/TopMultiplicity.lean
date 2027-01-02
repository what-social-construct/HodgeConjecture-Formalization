module

public import HodgeConjecture.Correspondence.GraphImage
public import Mathlib.RingTheory.Length

/-!
# Generic multiplicities of a reduced source

At a top point of a reduced scheme the local ring is a field, so its
length as a module over itself is one. The finite pushforward of the
top fundamental cycle is therefore the reduced image class for a
closed immersion. Components below the chosen degree do not contribute.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.SchemeCycles.TopChow

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

variable {Z : Scheme.{u}} (δ : DimensionFunction Z) (m : ℤ) (bound : ∀ x, δ x ≤ m)

include bound in
theorem mem_genericPoints (x : Z) (hx : δ x = m) : x ∈ genericPoints Z := by
  let C : irreducibleComponents Z :=
    ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents _⟩
  let a := genericPoints.ofComponent C
  have ha : a.val ⤳ x :=
    (genericPoints.isGenericPoint_ofComponent C).specializes mem_irreducibleComponent
  have hb : a.val ≤ x := by
    by_contra h
    have hlt := δ.strictMono (lt_of_le_not_ge (Scheme.le_iff_specializes.mpr ha) h)
    exact hlt.not_ge ((bound _).trans_eq hx.symm)
  exact (ha.antisymm (Scheme.le_iff_specializes.mp hb)).eq ▸ a.property

include bound in
theorem stalk_length [IsReduced Z] (x : Z) (hx : δ x = m) :
    Module.length (Z.presheaf.stalk x) (Z.presheaf.stalk x) = 1 := by
  let _ : Field (Z.presheaf.stalk x) :=
    (isField_stalk_of_closure_mem_irreducibleComponents Z x
      (mem_genericPoints δ m bound x hx)).toField
  exact Module.length_eq_one _ _

variable [IsNoetherian Z]

/-- The degree-m fundamental cycle weighted by the actual generic stalk lengths. -/
def fundamental [IsReduced Z] (bound : ∀ x, δ x ≤ m) : cyclesOfDegree ℚ δ m :=
  (classEquiv δ m bound).symm ((coordinates δ m bound).symm fun V ↦
    let R := Z.presheaf.stalk (ambientGenericPoint V.val)
    ((Module.length R R).toNat : ℚ))

theorem fundamental_eq [IsReduced Z] (bound : ∀ x, δ x ≤ m) :
    fundamental δ m bound = (classEquiv δ m bound).symm (reduced δ m bound Set.univ) := by
  unfold fundamental reduced
  congr 2
  funext V
  simp [stalk_length δ m bound _ V.property]

/-- For a reduced closed source the cycle pushed in the graph formula is
the top fundamental cycle with its intrinsic multiplicities. -/
theorem pushReduced_val [IsReduced Z] {W : Scheme.{u}} (k : Type u) [Field k]
    (q : W ⟶ Spec (.of k)) [LocallyOfFiniteType q] (e : Z ⟶ W) [IsClosedImmersion e]
    (m : ℤ) (bound : ∀ w, DimensionFunction.ofLocallyOfFiniteType k W q w ≤ m) :
    (pushReduced k q e m bound).val = finitePushforward ℚ e
      (fundamental _ m (FiniteBoundary.degree_le k q e m bound)).val := by
  rw [fundamental_eq]
  rfl

end HodgeConjecture.SchemeCycles.TopChow
