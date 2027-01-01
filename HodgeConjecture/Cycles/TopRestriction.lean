module

public import HodgeConjecture.Cycles.PrincipalRelationLifting
public import HodgeConjecture.Cycles.FiniteBoundary

/-!
# Restriction when the boundary misses a whole cycle degree

Every degree-`m` support meeting the open can be recovered by reduced
closure. Any rational relation on the open can also be lifted. Together
these facts imply injectivity on the Chow quotient without integrality
or reducedness of the ambient scheme.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace HodgeConjecture.SchemeCycles

open AlgebraicGeometry CategoryTheory

universe u v

section Open

variable {U X : Scheme.{u}} (δ : DimensionFunction X)
  (j : U ⟶ X) [IsOpenImmersion j] (m : ℤ)
  (hD : ∀ W : IntegralClosedSubscheme X, supportDegree δ W = m →
    ambientGenericPoint W ∈ Set.range j.base)

include hD in
/-- Coefficients are read back on the nonempty restrictions of their supports. -/
theorem gradedOpenRestriction_injective (R : Type v) [Semiring R] :
    Function.Injective (gradedOpenRestriction R δ j m) := by
  intro c d h
  apply Subtype.ext
  ext W
  by_cases hw : supportDegree δ W = m
  · let _ := (nonempty_openRestrictionSubscheme_iff j W).mpr (hD W hw)
    have e : openRestriction R j c.val (openRestrictionSubscheme j W) =
        openRestriction R j d.val (openRestrictionSubscheme j W) :=
      DFunLike.congr_fun (congrArg Subtype.val h) _
    rwa [openRestriction_apply, openRestriction_apply,
      openClosureSubscheme_openRestrictionSubscheme] at e
  · have zero (z : cyclesOfDegree R δ m) : z.val W = 0 :=
      not_ne_iff.mp fun h ↦ hw ((mem_cyclesOfDegree_iff R δ m _).mp z.property W h)
    exact (zero c).trans (zero d).symm

variable [IsNoetherian X]

include hD in
/-- If every integral support of degree `m` meets the open, restriction
is bijective on rational Chow groups in that degree. -/
theorem rationalChowOpenRestriction_bijective :
    letI := openImmersion_isNoetherian j
    Function.Bijective (rationalChowOpenRestriction δ j m) := by
  let _ := openImmersion_isNoetherian j
  refine ⟨(injective_iff_map_eq_zero _).mpr ?_, rationalChowOpenRestriction_surjective δ j m⟩
  intro x hx
  obtain ⟨c, rfl⟩ := rationalClassMap_surjective δ m x
  rw [rationalChowOpenRestriction_classMap, rationalClassMap_eq_zero_iff,
    ← rationalPrincipalRelations_map_openRestriction] at hx
  obtain ⟨d, hd, he⟩ := hx
  rw [rationalClassMap_eq_zero_iff, ← gradedOpenRestriction_injective δ j m hD ℚ he]
  exact hd

/-- The forward map is ordinary open restriction. Its inverse is unique. -/
def rationalChowOpenEquiv (hD : ∀ W : IntegralClosedSubscheme X, supportDegree δ W = m →
    ambientGenericPoint W ∈ Set.range j.base) :
    letI := openImmersion_isNoetherian j
    RationalChowGroup δ m ≃ₗ[ℚ] RationalChowGroup (δ.comapOpenImmersion j) m :=
  letI := openImmersion_isNoetherian j
  LinearEquiv.ofBijective _ (rationalChowOpenRestriction_bijective δ j m hD)

end Open

namespace FiniteBoundary

open CategoryTheory.Limits

variable {W S T : Scheme.{u}} [IsNoetherian S]

variable (k : Type u) [Field k] (p : S ⟶ Spec (.of k)) [LocallyOfFiniteType p]
  (f : W ⟶ S) [IsFinite f] (U : S.Opens) (m : ℤ)

/-- Finite maps preserve the grading at each point. A strict boundary
bound on the base therefore suffices, including for nonreduced sources. -/
theorem restriction_bijective
    (hD : ∀ s : S, s ∉ U → DimensionFunction.ofLocallyOfFiniteType k S p s < m) :
    letI := noetherian_of_finite f
    Function.Bijective (rationalChowOpenRestriction
      (DimensionFunction.ofLocallyOfFiniteType k W (f ≫ p)) (f ⁻¹ᵁ U).ι m) := by
  let _ := noetherian_of_finite f
  apply rationalChowOpenRestriction_bijective
  intro Z hZ
  rw [Scheme.Opens.range_ι]
  exact generic_mem k p f U m hD Z hZ

/-- Over a dense open, a bound on the dimension of the base is enough. -/
theorem restriction_bijective_of_dense
    (hS : ∀ s : S, DimensionFunction.ofLocallyOfFiniteType k S p s ≤ m)
    (hd : Dense (U : Set S)) :
    letI := noetherian_of_finite f
    Function.Bijective (rationalChowOpenRestriction
      (DimensionFunction.ofLocallyOfFiniteType k W (f ≫ p)) (f ⁻¹ᵁ U).ι m) :=
  restriction_bijective k p f U m (boundary_lt _ U m hS hd)

/-- Top rational Chow classes on the self-product of a finite cover
extend uniquely from its restriction to the dense open. -/
theorem product_restriction_bijective (π : T ⟶ S) [IsFinite π] (U : S.Opens) (m : ℤ)
    (hS : ∀ s : S, DimensionFunction.ofLocallyOfFiniteType k S p s ≤ m)
    (hd : Dense (U : Set S)) :
    let f := pullback.fst π π ≫ π
    letI := noetherian_of_finite f
    Function.Bijective (rationalChowOpenRestriction
      (DimensionFunction.ofLocallyOfFiniteType k (pullback π π) (f ≫ p)) (f ⁻¹ᵁ U).ι m) :=
  restriction_bijective_of_dense k p (pullback.fst π π ≫ π) U m hS hd

end FiniteBoundary

end HodgeConjecture.SchemeCycles
