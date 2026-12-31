module

public import HodgeConjecture.Geometry.PencilCharts
public import HodgeConjecture.Geometry.PencilGluing
public import HodgeConjecture.Geometry.CurvePencil
public import HodgeConjecture.Geometry.ProjectiveProper
public import HodgeConjecture.Geometry.ProjectiveLinePoints

/-!
# Projection of an integral projective curve to the projective line

The two forms have no common zero on the curve. The ratio in the
first chart is finite at the generic point, and the second chart
sends a zero of the first form to infinity. Hence the map is dominant.
Properness follows from the projective embedding over the base field.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.GeometricHodge

open AlgebraicGeometry CategoryTheory SchemeCycles HomogeneousLocalization
open ProjectiveLineProper

namespace Pencil

attribute [local instance] MvPolynomial.gradedAlgebra

variable (N : ℕ) {d e : ℕ} {f g : MvPolynomial (Fin (N + 1)) ℂ}
  (hf : f ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ d)
  (hg : g ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ e) (hd : 0 < d) (he : 0 < e)

local notation "G" => MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ

private theorem param_zero {R : Type} [CommRing R] (φ : ℂ →+* R)
    (a : R) (x : Spec (.of R)) (hx : a ∈ x.asIdeal) :
    param φ a true x = projectiveLineInfinity ℂ := by
  apply congrArg (projectiveLineYChart ℂ).base
  apply eq_affineLineOrigin_of_X_mem
  change Polynomial.eval₂ φ a Polynomial.X ∈ x.asIdeal
  rwa [Polynomial.eval₂_X]

include hd he in
/-- At a zero of f, the second chart sends the point to infinity. -/
theorem coord_infinity (v : Spec (.of (Away G g)))
    (hv : Proj.awayι G g hg he v ∉ Proj.basicOpen G f) :
    coord N hg hf true v = projectiveLineInfinity ℂ := by
  change v ∉ Proj.awayι G g hg he ⁻¹ᵁ Proj.basicOpen G f at hv
  rw [Proj.awayι_preimage_basicOpen G hg he hf hd] at hv
  exact param_zero _ _ v (not_not.mp hv)

variable {C : Scheme.{0}} [IsIntegral C]

private theorem dominant_of_ne (p : C ⟶ projectiveLine ℂ) (x : C)
    (hne : p (genericPoint C) ≠ p x) : IsDominant p := by
  have he : p (genericPoint C) = genericPoint (projectiveLine ℂ) := by
    by_contra hn
    have hclosed := isClosed_singleton_of_curve_ne_genericPoint
      (topologicalKrullDim_projectiveLine ℂ).le hn
    have hx := ((genericPoint_specializes x).map p.continuous).mem_closure
    rw [hclosed.closure_eq] at hx
    exact hne (Eq.symm hx)
  refine ⟨fun z ↦ ?_⟩
  have h := (genericPoint_specializes z).mem_closure
  rw [← he] at h
  have hr : ({p (genericPoint C)} : Set (projectiveLine ℂ)) ⊆ Set.range p :=
    Set.singleton_subset_iff.mpr (Set.mem_range_self _)
  exact closure_mono hr h

/-- A basepoint-free pair separating one point from the generic point
gives a dominant morphism over the original complex base. -/
theorem projection (j : C ⟶ projectiveSpace N)
    (hη : j (genericPoint C) ∈ Proj.basicOpen G f)
    (hx : ∃ x : C, j x ∉ Proj.basicOpen G f)
    (cover : ∀ x : C, j x ∈ Proj.basicOpen G f ∨ j x ∈ Proj.basicOpen G g)
    (hf : f ∈ G d) (hg : g ∈ G e) (hd : 0 < d) (he : 0 < e) :
    ∃ p : C ⟶ projectiveLine ℂ, IsDominant p ∧
      p ≫ (projectiveLine ℂ ↘ Spec (.of ℂ)) = j ≫ projectiveSpaceMap N := by
  let i := Proj.awayι G f hf hd
  let l := Proj.awayι G g hg he
  have hi : i.opensRange = Proj.basicOpen G f := Proj.opensRange_awayι ..
  have hl : l.opensRange = Proj.basicOpen G g := Proj.opensRange_awayι ..
  obtain ⟨p, hp, ha, hb⟩ := glue j i l (by rw [hi, hl]; exact cover)
    (coord N hf hg false) (coord N hg hf true) (coord_overlap N hf hg hd he)
    _ _ (coord_over N hf hg hd false) (coord_over N hg hf he true)
  obtain ⟨x, hx⟩ := hx
  obtain ⟨u, _, hu⟩ := ha (genericPoint C) (hi.symm ▸ hη)
  obtain ⟨v, hv, hpx⟩ := hb x (hl.symm ▸ (cover x).resolve_left hx)
  refine ⟨p, dominant_of_ne p x ?_, hp⟩
  have hv' : l v ∉ Proj.basicOpen G f := hv.symm ▸ hx
  rw [hu, hpx, coord_infinity N hf hg hd he v hv']
  intro h
  apply projectiveLineInfinity_notMem_range_XChart ℂ
  unfold coord param at h
  exact ⟨_, h⟩

end Pencil

attribute [local instance] MvPolynomial.gradedAlgebra

/-- A projective integral curve over ℂ admits a proper dominant map
to the glued projective line. No regularity of its local rings is required. -/
theorem projective_curve_projection {C : Scheme.{0}} [IsIntegral C] [IsNoetherian C]
    (p : C ⟶ Spec (.of ℂ)) (hp : Projective p) (hC : topologicalKrullDim C = 1) :
    ∃ r : C ⟶ projectiveLine ℂ, IsProper r ∧ IsDominant r ∧
      r ≫ (projectiveLine ℂ ↘ Spec (.of ℂ)) = p := by
  obtain ⟨N, j, hj, rfl⟩ := hp
  let G := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ
  obtain ⟨d, f, g, hd, hf, hg, hη, hx, h⟩ := curve_pencil G j hC
  obtain ⟨r, hr, hr'⟩ := Pencil.projection N j hη hx h hf hg hd hd
  have := projectiveSpaceMap_isProper N
  have : IsProper (r ≫ (projectiveLine ℂ ↘ Spec (.of ℂ))) := by rw [hr']; infer_instance
  exact ⟨r, IsProper.of_comp r (projectiveLine ℂ ↘ Spec (.of ℂ)), hr, hr'⟩

end HodgeConjecture.GeometricHodge
