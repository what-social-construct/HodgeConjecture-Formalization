module

public import HodgeConjecture.Correspondence.RulingRatio
public import HodgeConjecture.Correspondence.IdealOrder
public import HodgeConjecture.Correspondence.PrincipalMove

/-!
# Moving the return incidence in Chow

It suffices to cover the generic points of prime divisors. The section
equations give the integral divisor identity before passing to the
rational Chow group. There is no separate hypothesis on vertical orders.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace HodgeConjecture.Incidence.RulingMove

open AlgebraicGeometry SchemeCycles TopologicalSpace

universe u

variable {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
    (δ : DimensionFunction X) (I J : PrimeDivisor X)

include δ in
/-- At each codimension-one point the order is the difference of the
two reduced support coefficients, including when the supports coincide. -/
theorem order (Z : PrimeDivisor X) (d : Chart I.val J.val)
    (hz : ambientGenericPoint Z.val ∈ d.U.1) :
    primeDivisorOrder X Z d.ratio =
      fundamentalCycle ℤ I.val Z.val - fundamentalCycle ℤ J.val Z.val := by
  classical
  let z := ambientGenericPoint Z.val
  have : Ring.KrullDimLE 1 (X.presheaf.stalk z) :=
    divisorPoint_stalkKrullDimLE X ((divisorPointEquivPrimeDivisor X).symm Z)
  have hi := primeGerm_length δ I.val Z.val
    ((supportDegree_primeDivisor δ I).trans (supportDegree_primeDivisor δ Z).symm) d.U hz
  have hj := primeGerm_length δ J.val Z.val
    ((supportDegree_primeDivisor δ J).trans (supportDegree_primeDivisor δ Z).symm) d.U hz
  change localOrder (X.presheaf.stalk z) d.ratio = _
  rw [localOrder_ideal_ratio _ _ _ _ _ _ (d.germ_ne_zero z hz _ d.ha)
    (d.germ_ne_zero z hz _ d.hy) (d.ratio_germ z hz) (d.balanced z hz)
    (by rw [hi]; split <;> simp) (by rw [hj]; split <;> simp)]
  rw [hi, hj]
  simp only [fundamentalCycle, Finsupp.single_apply, eq_comm (a := I.val),
    eq_comm (a := J.val)]
  split <;> split <;> simp

/-- One reference chart and compatible charts around all divisor points. -/
def Covers (c : Chart I.val J.val) : Prop :=
  ∀ Z : PrimeDivisor X, ∃ d : Chart I.val J.val,
    ambientGenericPoint Z.val ∈ d.U.1 ∧ c.Agree d

include δ in
/-- The divisor of a/y is the difference of the two integral cycles. -/
theorem divisor (c : Chart I.val J.val) (cover : Covers I J c) :
    principalDivisor X c.ratio = fundamentalCycle ℤ I.val - fundamentalCycle ℤ J.val := by
  classical
  ext Z
  rw [principalDivisor_apply, Finsupp.sub_apply]
  split
  · rename_i hz
    obtain ⟨d, hd, he⟩ := cover ⟨Z, hz⟩
    rw [c.ratio_eq d he]
    exact order δ I J ⟨Z, hz⟩ d hd
  · rename_i hz
    have hi : I.val ≠ Z := fun h ↦ hz (h ▸ I.property)
    have hj : J.val ≠ Z := fun h ↦ hz (h ▸ J.property)
    simp [fundamentalCycle, hi, hj]

/-- The two incidences define the same class in the common ordering. -/
theorem chow (c : Chart I.val J.val) (cover : Covers I J c) :
    primeClass δ _ I.val (supportDegree_primeDivisor δ I) =
    primeClass δ _ J.val (supportDegree_primeDivisor δ J) :=
  primeClass_eq_of_divisor δ _ (by omega) _ _ _ _ _ (divisor δ I J c cover)

end HodgeConjecture.Incidence.RulingMove
