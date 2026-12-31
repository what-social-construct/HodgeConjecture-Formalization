module

public import HodgeConjecture.Realization.PointOrientations

/-!
# Lower supports of curves

Every closed support of structural dimension below one consists of finitely
many points. Additivity on disjoint closed sets therefore reduces vanishing
with these supports to vanishing at individual complex points.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.AmbientCycleClass

open AlgebraicGeometry CategoryTheory SchemeCycles OpenCycleClass SingularSupports

variable {X : Scheme.{0}} (f : X ⟶ Spec (.of ℂ)) [LocallyOfFiniteType f] [IsNoetherian X]

/-- A closed support of structural dimension below one has finitely many complex points. -/
theorem finite_pointsOver_of_lt_one (D : Set X) (hc : IsClosed D)
    (hd : ∀ y ∈ D, DimensionFunction.ofLocallyOfFiniteType ℂ X f y < 1) :
    (pointsOver f D).Finite := by
  have hD : D.Finite := by
    obtain ⟨S, hS, hclosed, hirr, rfl⟩ :=
      TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible hc
    refine hS.sUnion fun T hT ↦ ?_
    obtain ⟨η, hη⟩ := QuasiSober.sober (hirr T hT) (hclosed T hT)
    refine (Set.finite_singleton η).subset fun y hy ↦ Set.mem_singleton_iff.mpr ?_
    have h := hη.specializes hy
    by_cases h' : y ⤳ η
    · exact (h'.antisymm h).eq
    have hlt := (DimensionFunction.ofLocallyOfFiniteType ℂ X f).strictMono
      (lt_of_le_not_ge (Scheme.le_iff_specializes.mpr h)
        (fun hle ↦ h' (Scheme.le_iff_specializes.mp hle)))
    have hbound := hd _ (Set.mem_sUnion_of_mem hη.mem hT)
    have hnonneg := DimensionFunction.ofLocallyOfFiniteType_nonneg ℂ X f y
    omega
  let t : Spec (.of ℂ) := IsLocalRing.closedPoint ℂ
  have hinj : Function.Injective (fun x : Scheme.ComplexPoints f ↦ x.hom t) :=
    fun x y h ↦ Subtype.ext (ext_of_apply_closedPoint_eq f x.2 y.2 h)
  refine (hD.preimage hinj.injOn).subset ?_
  rintro x ⟨u, hu⟩
  have : Subsingleton (Spec (.of ℂ)) := inferInstanceAs (Subsingleton (PrimeSpectrum ℂ))
  rwa [Subsingleton.elim u t] at hu

/-- For curves, pointwise vanishing suffices in the required Betti degree. -/
theorem lowerVanishing_one_of_points (m : ℕ) [T1Space (Scheme.ComplexPoints f)]
    (h : ∀ x : Scheme.ComplexPoints f, Subsingleton (Supported _ {x} m)) :
    LowerVanishing f (DimensionFunction.ofLocallyOfFiniteType ℂ X f) 1 m := by
  intro D hc hd
  induction pointsOver f D, finite_pointsOver_of_lt_one f D hc hd using Set.Finite.induction_on with
  | empty => exact ModuleCat.isZero_iff_subsingleton.mp (empty_isZero _ _)
  | @insert x s hx hs ih =>
    rw [Set.insert_eq]
    have := h x
    exact (coprod_extension_bijective _ isClosed_singleton hs.isClosed
      (Set.disjoint_singleton_left.mpr hx) Set.subset_union_left Set.subset_union_right
      rfl m).surjective.subsingleton

end HodgeConjecture.AmbientCycleClass
