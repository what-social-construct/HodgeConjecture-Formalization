module

public import HodgeConjecture.Cycles.FiniteGrading
public import HodgeConjecture.Cycles.DimensionFunctionRestriction
public import HodgeConjecture.Cycles.RationalChow

/-!
# The boundary of a finite correspondence space

The field grading is unchanged by finite maps. A dense open of a
Noetherian base therefore contains the images of all generic points of
top-degree supports upstairs. The closed boundary has no cycles in that
degree, already before imposing rational equivalence.
-/

public section

set_option autoImplicit false

namespace HodgeConjecture.SchemeCycles.FiniteBoundary

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u v

variable {S W D T : Scheme.{u}}

/-- Density forces strict dimension drop even on a reducible base. -/
theorem boundary_lt (δ : DimensionFunction S) [IsNoetherian S] (U : S.Opens) (m : ℤ)
    (hS : ∀ s : S, δ s ≤ m) (hd : Dense (U : Set S)) (s : S) (hs : s ∉ U) : δ s < m := by
  let G := genericPoints S ∩ (U : Set S)
  have hf : G.Finite :=
    (genericPoints.finite NoetherianSpace.finite_irreducibleComponents).subset Set.inter_subset_left
  have hU : (U : Set S) ⊆ ⋃ a ∈ G, closure {a} := by
    intro x hx
    let Z : irreducibleComponents S :=
      ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents _⟩
    let a := genericPoints.ofComponent Z
    have ha : a.val ⤳ x :=
      (genericPoints.isGenericPoint_ofComponent Z).specializes mem_irreducibleComponent
    exact Set.mem_iUnion₂.mpr ⟨a, ⟨a.property, ha.mem_open U.isOpen hx⟩, ha.mem_closure⟩
  obtain ⟨a, ha, hsa⟩ := Set.mem_iUnion₂.mp
    (closure_minimal hU (hf.isClosed_biUnion fun _ _ ↦ isClosed_closure) (hd s))
  have hlt : s < a := lt_of_le_not_ge
    (Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr hsa))
    (fun h ↦ hs ((Scheme.le_iff_specializes.mp h).mem_open U.isOpen ha.2))
  exact (δ.strictMono hlt).trans_le (hS a)

variable (k : Type u) [Field k] (p : S ⟶ Spec (.of k)) [LocallyOfFiniteType p]
  (f : W ⟶ S) [IsFinite f]

theorem degree_le (m : ℤ)
    (hS : ∀ s : S, DimensionFunction.ofLocallyOfFiniteType k S p s ≤ m) (w : W) :
    DimensionFunction.ofLocallyOfFiniteType k W (f ≫ p) w ≤ m := by
  rw [DimensionFunction.ofLocallyOfFiniteType_apply_of_isFinite]
  exact hS _

/-- A degree-m support on a finite source cannot lie over the boundary. -/
theorem generic_mem (U : S.Opens) (m : ℤ)
    (hD : ∀ s : S, s ∉ U → DimensionFunction.ofLocallyOfFiniteType k S p s < m)
    (Z : IntegralClosedSubscheme W)
    (hZ : supportDegree (DimensionFunction.ofLocallyOfFiniteType k W (f ≫ p)) Z = m) :
    ambientGenericPoint Z ∈ f ⁻¹ᵁ U := by
  rw [supportDegree, DimensionFunction.ofLocallyOfFiniteType_apply_of_isFinite] at hZ
  by_contra h
  exact (hD _ h).ne hZ

/-- Even over a nonreduced closed boundary the homogeneous cycle module
vanishes, with arbitrary coefficients. -/
theorem boundary_cycles (R : Type v) [Semiring R] (U : S.Opens) (m : ℤ)
    (hD : ∀ s : S, s ∉ U → DimensionFunction.ofLocallyOfFiniteType k S p s < m)
    (i : D ⟶ W) [IsClosedImmersion i] (hi : ∀ x : D, f (i x) ∉ U) :
    Subsingleton (cyclesOfDegree R
      ((DimensionFunction.ofLocallyOfFiniteType k W (f ≫ p)).comapClosedImmersion i) m) := by
  suffices ∀ c : cyclesOfDegree R
      ((DimensionFunction.ofLocallyOfFiniteType k W (f ≫ p)).comapClosedImmersion i) m, c = 0 from
    ⟨fun c d ↦ (this c).trans (this d).symm⟩
  intro c
  apply Subtype.ext
  apply Finsupp.ext
  intro Z
  change c.val Z = 0
  by_contra h
  have hZ := (mem_cyclesOfDegree_iff _ _ _ _).mp c.property Z h
  rw [supportDegree, DimensionFunction.comapClosedImmersion_apply,
    DimensionFunction.ofLocallyOfFiniteType_apply_of_isFinite] at hZ
  exact (hD _ (hi _)).ne hZ

theorem boundary_chow [IsNoetherian D] (U : S.Opens) (m : ℤ)
    (hD : ∀ s : S, s ∉ U → DimensionFunction.ofLocallyOfFiniteType k S p s < m)
    (i : D ⟶ W) [IsClosedImmersion i] (hi : ∀ x : D, f (i x) ∉ U) :
    Subsingleton (RationalChowGroup
      ((DimensionFunction.ofLocallyOfFiniteType k W (f ≫ p)).comapClosedImmersion i) m) := by
  have := boundary_cycles k p f ℚ U m hD i hi
  exact (rationalClassMap_surjective _ _).subsingleton

/-- A finite source over a Noetherian base is Noetherian. -/
theorem noetherian_of_finite {W S : Scheme.{u}} (f : W ⟶ S) [IsFinite f] [IsNoetherian S] :
    IsNoetherian W where
  toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian f
  toCompactSpace := QuasiCompact.compactSpace_of_compactSpace f

/-- The actual base change of the finite self-product to any closed
subscheme supported outside a dense open has zero degree-m Chow group. -/
theorem selfProduct_boundary_chow [IsNoetherian S] (π : T ⟶ S) [IsFinite π]
    (U : S.Opens) (m : ℤ)
    (hS : ∀ s : S, DimensionFunction.ofLocallyOfFiniteType k S p s ≤ m)
    (hd : Dense (U : Set S)) (i : D ⟶ S) [IsClosedImmersion i] (hi : ∀ x : D, i x ∉ U) :
    let g := pullback.fst π π ≫ π
    let j := pullback.fst g i
    letI := noetherian_of_finite (j ≫ g)
    Subsingleton (RationalChowGroup
      ((DimensionFunction.ofLocallyOfFiniteType k (pullback π π) (g ≫ p)).comapClosedImmersion j)
      m) := by
  intro g j
  have := noetherian_of_finite (j ≫ g)
  apply boundary_chow k p g U m (boundary_lt _ U m hS hd) j
  intro x
  change (pullback.fst g i ≫ g) x ∉ U
  rw [pullback.condition]
  exact hi _

end HodgeConjecture.SchemeCycles.FiniteBoundary
