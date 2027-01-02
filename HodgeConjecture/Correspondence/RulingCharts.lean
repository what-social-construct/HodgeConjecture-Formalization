module

public import HodgeConjecture.Correspondence.MovedRuling
public import Mathlib.AlgebraicGeometry.Morphisms.IsIso
public import Mathlib.AlgebraicGeometry.Gluing

/-!
# Gluing the moved intersection over the cover

The input on each trivializing open is a cartesian square over the
affine quadric, with its two labels. No global equation for the branch
divisor or global choice of a square root is required.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.Incidence.MovedRuling

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeCycles

universe u v

/-- A homogeneous solution of the two incidence equations is on the
last chart. The coordinates are required to generate the unit ideal,
as they do in a local trivialization of the tautological line. -/
theorem last_unit {R : Type u} [CommRing R] (x y z d t : R)
    (gen : Ideal.span {x, y, z, d} = ⊤) (hx : x = 0) (hy : y = 0)
    (hz : z = t * d) : IsUnit d := by
  rw [← Ideal.span_singleton_eq_top]
  apply top_unique
  rw [← gen]
  apply Ideal.span_le.mpr
  intro r hr
  rw [SetLike.mem_coe, Ideal.mem_span_singleton]
  rcases Set.mem_insert_iff.mp hr with rfl | hr
  · rw [hx]
    exact dvd_zero _
  rcases Set.mem_insert_iff.mp hr with rfl | hr
  · rw [hy]
    exact dvd_zero _
  rcases Set.mem_insert_iff.mp hr with rfl | hr
  · rw [hz]
    exact dvd_mul_left _ _
  rw [Set.mem_singleton_iff.mp hr]

variable {Z T : Scheme.{u}} (a b : Z ⟶ T) (τ : T ⟶ T) (𝒰 : T.OpenCover.{v})

/-- Local equations for a given intersection Z with labels a and b.
The restriction of Z is taken along the first label. -/
structure Chart (i : 𝒰.I₀) where
  R : Type u
  [ring : CommRing R]
  f : R
  sheet : cover f ≅ 𝒰.X i
  l : (𝒰.pullback₁ a).X i ⟶ line f
  r : (𝒰.pullback₁ a).X i ⟶ line f
  meet : IsPullback l r (first f) (second f)
  source : 𝒰.pullbackHom a i = l ≫ label f ≫ sheet.hom
  target : (𝒰.pullback₁ a).f i ≫ b = r ≫ movedLabel f ≫ sheet.hom ≫ 𝒰.f i
  exchange : swap f ≫ sheet.hom ≫ 𝒰.f i = sheet.hom ≫ 𝒰.f i ≫ τ

attribute [local instance] Chart.ring

namespace Chart

variable {a b τ 𝒰} {i : 𝒰.I₀} (c : Chart a b τ 𝒰 i)

/-- The pullback isomorphism from the two local equations. -/
def identify : cover c.f ≅ (𝒰.pullback₁ a).X i :=
  (square c.f).isoPullback ≪≫ c.meet.isoPullback.symm

theorem identify_left : c.identify.hom ≫ c.l = origin c.f := by simp [identify]
theorem identify_right : c.identify.hom ≫ c.r = origin c.f := by simp [identify]

theorem identify_source : c.identify.hom ≫ 𝒰.pullbackHom a i = c.sheet.hom := by
  rw [c.source, ← Category.assoc, identify_left, ← Category.assoc, origin_label,
    Category.id_comp]

theorem identify_target : c.identify.hom ≫ (𝒰.pullback₁ a).f i ≫ b =
    c.sheet.hom ≫ 𝒰.f i ≫ τ := by
  rw [c.target, ← Category.assoc, identify_right, ← Category.assoc, origin_moved, c.exchange]

include c in
theorem source_iso : IsIso (𝒰.pullbackHom a i) := by
  have h : 𝒰.pullbackHom a i = c.identify.inv ≫ c.sheet.hom := by
    rw [← c.identify_source, Iso.inv_hom_id_assoc]
  rw [h]
  infer_instance

include c in
theorem label_eq : (𝒰.pullback₁ a).f i ≫ b = (𝒰.pullback₁ a).f i ≫ a ≫ τ := by
  apply (cancel_epi c.identify.hom).mp
  rw [identify_target, ← Category.assoc ((𝒰.pullback₁ a).f i),
    ← Scheme.Cover.pullbackHom_map, Category.assoc, ← Category.assoc c.identify.hom,
    identify_source]

end Chart

variable (charts : ∀ i, Chart a b τ 𝒰 i)

include charts in
theorem first_iso : IsIso a := by
  refine (IsZariskiLocalAtTarget.iff_of_openCover (P := .isomorphisms _) 𝒰).mpr ?_
  exact fun i ↦ (charts i).source_iso

include charts in
theorem second_eq : b = a ≫ τ :=
  Scheme.Cover.hom_ext (𝒰.pullback₁ a) _ _ fun i ↦ (charts i).label_eq

end HodgeConjecture.Incidence.MovedRuling
