module

public import HodgeConjecture.Correspondence.PrincipalMove
public import HodgeConjecture.Correspondence.MovedIncidence

/-!
# The class of an integral closed immersion

The top fundamental cycle of an integral source has one component of
multiplicity one. Pushing it forward gives the class of the closure
of the image of the generic point, even in a higher-dimensional ambient
scheme.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.SchemeCycles.TopChow

open AlgebraicGeometry CategoryTheory

universe u

variable {Z : Scheme.{u}} [IsNoetherian Z] [IsIntegral Z]

/-- The unique top component of an integral source has multiplicity one. -/
theorem fundamental_integral (d : DimensionFunction Z) (n : ℤ)
    (bound : ∀ z, d z ≤ n) (ht : d (genericPoint Z) = n) :
    (fundamental d n bound).val = fundamentalCycle ℚ (pointSupport Z (genericPoint Z)) := by
  let P := pointSupport Z (genericPoint Z)
  have hp : supportDegree d P = n := by simp [P, supportDegree, ht]
  let c : cyclesOfDegree ℚ d n :=
    ⟨fundamentalCycle ℚ P, fundamentalCycle_mem_cyclesOfDegree ℚ d n P hp⟩
  have he : fundamental d n bound = c := by
    apply (classEquiv d n bound).injective
    rw [fundamental_eq, LinearEquiv.apply_symm_apply]
    change reduced d n bound Set.univ = rationalClassMap d n c
    apply TopChow.ext d n bound
    intro x hx
    have ha : x ≤ genericPoint Z := Scheme.le_iff_specializes.mpr (genericPoint_specializes x)
    have hb : genericPoint Z ≤ x := by
      by_contra hn
      exact (d.strictMono (lt_of_le_not_ge ha hn)).ne (hx.trans ht.symm)
    have hxe : x = genericPoint Z := ((Scheme.le_iff_specializes.mp hb).antisymm
      (Scheme.le_iff_specializes.mp ha)).eq
    rw [atPoint_class, atPoint_reduced]
    simp [c, P, hxe]
  exact congrArg Subtype.val he

variable {X : Scheme.{u}} [IsNoetherian X] (k : Type u) [Field k]
  (q : X ⟶ Spec (.of k)) [LocallyOfFiniteType q]
  (e : Z ⟶ X) [IsClosedImmersion e] (n : ℤ)

local notation "δ" => DimensionFunction.ofLocallyOfFiniteType k X q
local notation "γ" => DimensionFunction.ofLocallyOfFiniteType k Z (e ≫ q)

/-- For a closed immersion of an integral source the geometric pushforward
is the prime class of the image, with no dimension bound on the ambient scheme. -/
theorem closedClass_eq_primeClass (bound : ∀ z, γ z ≤ n)
    (hi : supportDegree δ (pointSupport X (e (genericPoint Z))) = n) :
    closedClass k q e n bound = primeClass δ n (pointSupport X (e (genericPoint Z))) hi := by
  have ht : γ (genericPoint Z) = n := by
    rw [DimensionFunction.ofLocallyOfFiniteType_apply_of_isFinite k q e]
    simpa only [supportDegree, ambientGenericPoint_pointSupport] using hi
  unfold closedClass primeClass
  apply congrArg (rationalClassMap δ n)
  apply Subtype.ext
  change finitePushforward ℚ e (fundamental γ n bound).val =
    fundamentalCycle ℚ (pointSupport X (e (genericPoint Z)))
  rw [fundamental_integral γ n bound ht, finitePushforward_eq_closedImmersionPushforward,
    closedImmersionPushforward_fundamentalCycle, closedImage_pointSupport]

end HodgeConjecture.SchemeCycles.TopChow
