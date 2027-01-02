module

public import HodgeConjecture.Cycles.RationalChow

/-!
# Moving an integral support by an ambient principal divisor

Use the closure of the generic point as an actual relation carrier.
Transport the ambient function to that carrier and use the resulting
integral relation before passing to rational Chow classes.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace HodgeConjecture.SchemeCycles

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

variable {X : Scheme.{u}} [IsNoetherian X] (δ : DimensionFunction X) (n : ℤ)

/-- The rational class of a single integral closed support. -/
def primeClass (I : IntegralClosedSubscheme X) (hi : supportDegree δ I = n) :
    RationalChowGroup δ n :=
  rationalClassMap δ n ⟨fundamentalCycle ℚ I, fundamentalCycle_mem_cyclesOfDegree ℚ δ n I hi⟩

variable [IsIntegral X] (hδ : δ (genericPoint X) = n + 1)

include hδ in
/-- A principal divisor on the whole integral scheme is itself one
of the integral generators of the relation submodule. -/
theorem ambient_divisor_relation (u : X.functionFieldˣ) :
    ∃ d : PrincipalRelationData δ n, (principalRelation δ n d).val = principalDivisor X u := by
  let W := pointSupport X (genericPoint X)
  have hW : supportDegree δ W = n + 1 := by simp [W, supportDegree, hδ]
  let := W.property
  have hIso : IsIso W.val.subschemeι := by
    apply (Scheme.isIso_subschemeι_iff_eq_bot W.val).mpr
    have hc : Closeds.closure ({genericPoint X} : Set X) = ⊤ :=
      SetLike.coe_injective (genericPoint_spec X).def
    rw [show W = pointSupport X (genericPoint X) from rfl, pointSupport_val, hc,
      Scheme.IdealSheafData.vanishingIdeal_top, Scheme.nilradical_eq_bot]
  let e := asIso W.val.subschemeι
  let g := Units.map (functionFieldEquiv e).toMonoidHom u
  exact ⟨⟨⟨W, hW⟩, g⟩, principalDivisor_iso e u⟩

include hδ in
/-- A divisor identity between the two integral cycles suffices to move
one support to the other in the rational Chow quotient. -/
theorem primeClass_eq_of_divisor (I J : IntegralClosedSubscheme X)
    (hi : supportDegree δ I = n) (hj : supportDegree δ J = n)
    (u : X.functionFieldˣ) (h : principalDivisor X u = fundamentalCycle ℤ I - fundamentalCycle ℤ J) :
    primeClass δ n I hi = primeClass δ n J hj := by
  obtain ⟨d, hd⟩ := ambient_divisor_relation δ n hδ u
  let a : cyclesOfDegree ℤ δ n := ⟨Finsupp.single I 1, single_mem_cyclesOfDegree ℤ δ n I 1 hi⟩
  let b : cyclesOfDegree ℤ δ n := ⟨Finsupp.single J 1, single_mem_cyclesOfDegree ℤ δ n J 1 hj⟩
  have he : a - b = principalRelation δ n d := Subtype.ext (hd.trans h).symm
  have eq : rationalClassMap δ n (cyclesOfDegreeRationalize δ n a) =
      rationalClassMap δ n (cyclesOfDegreeRationalize δ n b) := by
    rw [← sub_eq_zero, ← map_sub, ← map_sub, he, rationalClassMap_principalRelation]
  simpa only [a, b, cyclesOfDegreeRationalize_single δ n I 1 hi,
    cyclesOfDegreeRationalize_single δ n J 1 hj, Int.cast_one, primeClass, fundamentalCycle] using eq

end HodgeConjecture.SchemeCycles
