module

public import HodgeConjecture.Correspondence.RulingCharts
public import HodgeConjecture.Correspondence.TopMultiplicity

/-!
# Image of a moved intersection

Glue the local intersection squares, then take the actual finite push
on top cycles. The graph identification precedes all generic splitting
data and applies also when the double cover has several components.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.Incidence.MovedRuling

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeCycles

universe u v

variable {S T Z : Scheme.{u}} {π : T ⟶ S} (e : Z ⟶ pullback π π)
  (τ : T ⟶ T) (ht : τ ≫ π = π) (𝒰 : T.OpenCover.{v})

/-- The charts describe the intersection with its two outer maps. -/
abbrev Charts := ∀ i, Chart (e ≫ pullback.fst π π) (e ≫ pullback.snd π π) τ 𝒰 i

variable (charts : Charts e τ 𝒰)

include charts in
theorem graph_factor :
    IsIso (e ≫ pullback.fst π π) ∧
    e = (e ≫ pullback.fst π π) ≫ GraphPoint.embedding π τ ht := by
  refine ⟨first_iso _ _ _ _ charts, ?_⟩
  apply pullback.hom_ext
  · simp
  · rw [Category.assoc, GraphPoint.snd]
    exact second_eq _ _ _ _ charts

variable [IsFinite π]

include charts ht in
theorem closed : IsClosedImmersion e := by
  obtain ⟨hi, he⟩ := graph_factor e τ ht 𝒰 charts
  exact he.symm ▸ (inferInstanceAs
    (IsClosedImmersion ((e ≫ pullback.fst π π) ≫ GraphPoint.embedding π τ ht)))

include charts in
omit [IsFinite π] in
theorem graph_range :
    Set.range e = Set.range (GraphPoint.embedding π τ ht) := by
  obtain ⟨hi, he⟩ := graph_factor e τ ht 𝒰 charts
  let a := e ≫ pullback.fst π π
  ext w
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨a z, congrArg (fun g ↦ g z) he.symm⟩
  · rintro ⟨t, rfl⟩
    refine ⟨inv a t, ?_⟩
    have eq : inv a ≫ e = GraphPoint.embedding π τ ht := by
      rw [he, ← Category.assoc, show inv a ≫ e ≫ pullback.fst π π = 𝟙 T from
        IsIso.inv_hom_id a, Category.id_comp]
    exact congrArg (fun g ↦ g t) eq

attribute [local instance] RulingCover.squareNoetherian

variable [IsNoetherian S] (k : Type u) [Field k]
  (p : S ⟶ Spec (.of k)) [LocallyOfFiniteType p] (m : ℤ)
  (bound : ∀ s, DimensionFunction.ofLocallyOfFiniteType k S p s ≤ m)

/-- Push the reduced top intersection cycle down the outer map.
No choice of sheets occurs in the construction. -/
def imageClass : RulingCover.Chow k p π m := by
  letI := closed e τ ht 𝒰 charts
  letI := FiniteBoundary.noetherian_of_finite e
  exact rationalClassMap _ m
    (TopChow.pushReduced k (Sheets.squareMap π ≫ p) e m
      (FiniteBoundary.degree_le k p (Sheets.squareMap π) m bound))

/-- This equality on the original square does not require generic
étaleness or any hypothesis on the number of components. -/
theorem imageClass_eq :
    imageClass e τ ht 𝒰 charts k p m bound =
      TopChow.reduced (RulingCover.grading k p π) m
        (FiniteBoundary.degree_le k p (Sheets.squareMap π) m bound)
        (Set.range (GraphPoint.embedding π τ ht)) := by
  let := closed e τ ht 𝒰 charts
  let := FiniteBoundary.noetherian_of_finite e
  rw [imageClass, TopChow.pushReduced_eq, graph_range e τ ht 𝒰 charts]

theorem image_exchange (D : RulingCover k p π m) (models : Charts e D.swap 𝒰) :
    imageClass e D.swap D.over 𝒰 models k p m D.bound = D.exchangeGraph := by
  let := closed e D.swap D.over 𝒰 models
  let := FiniteBoundary.noetherian_of_finite e
  exact D.pushReduced_exchange e (graph_range e D.swap D.over 𝒰 models)

include charts in
omit [IsFinite π] [AlgebraicGeometry.IsNoetherian S] in
theorem reduced_of_cover [IsReduced T] : IsReduced Z := by
  have := first_iso _ _ _ _ charts
  exact isReduced_of_isOpenImmersion (e ≫ pullback.fst π π)

/-- In the reduced case the output cycle is the push of the fundamental
cycle with its intrinsic generic lengths. -/
theorem image_representative [IsReduced T] :
    letI := closed e τ ht 𝒰 charts
    letI := FiniteBoundary.noetherian_of_finite e
    letI := reduced_of_cover e τ 𝒰 charts
    let q := Sheets.squareMap π ≫ p
    let b := FiniteBoundary.degree_le k p (Sheets.squareMap π) m bound
    ((TopChow.classEquiv (RulingCover.grading k p π) m b).symm
      (imageClass e τ ht 𝒰 charts k p m bound)).val =
      finitePushforward ℚ e
        (TopChow.fundamental _ m (FiniteBoundary.degree_le k q e m b)).val := by
  intro q b
  let := closed e τ ht 𝒰 charts
  let := FiniteBoundary.noetherian_of_finite e
  let := reduced_of_cover e τ 𝒰 charts
  change ((TopChow.classEquiv _ m b).symm
    (TopChow.classEquiv _ m b (TopChow.pushReduced k q e m b))).val = _
  rw [LinearEquiv.symm_apply_apply, TopChow.pushReduced_val]

omit [IsFinite π] [AlgebraicGeometry.IsNoetherian S] [LocallyOfFiniteType p] in
/-- Direct affine version, requiring neither a cover by charts nor a
splitting at the top points. -/
theorem affine_image {R : Type u} [CommRing R] (f : R)
    [IsNoetherian (base R)] (p₀ : base R ⟶ Spec (.of k)) [LocallyOfFiniteType p₀]
    (h : ∀ s, DimensionFunction.ofLocallyOfFiniteType k (base R) p₀ s ≤ m) :
    letI := FiniteBoundary.noetherian_of_finite (outer f)
    let q := Sheets.squareMap (projection f) ≫ p₀
    let b := FiniteBoundary.degree_le k p₀ (Sheets.squareMap (projection f)) m h
    rationalClassMap _ m (TopChow.pushReduced k q (outer f) m b) =
      TopChow.reduced _ m b
        (Set.range (GraphPoint.embedding (projection f) (swap f) (swap_over f))) := by
  intro q b
  let := FiniteBoundary.noetherian_of_finite (outer f)
  rw [TopChow.pushReduced_eq, outer_range]

end HodgeConjecture.Incidence.MovedRuling
