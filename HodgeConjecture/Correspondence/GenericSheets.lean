module

public import HodgeConjecture.Cycles.DoubleFiber
public import HodgeConjecture.Cycles.GeometricFiberPoints
public import HodgeConjecture.Cycles.GraphPoint
public import HodgeConjecture.Cycles.TopCoordinates

/-!
# Generic sheets detect top Chow classes on a finite square

Use a splitting field at each base point of degree m. The two field-valued
points can have the same underlying point. We test the graph using their
morphisms and take coefficients at the resulting points of the square.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.Incidence

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeCycles

universe u

variable {S T : Scheme.{u}} (π : T ⟶ S)

/-- Two distinct field-valued sheets covering the points after extension.
Only the generic fibers will require such a presentation. -/
structure Sheets (s : S) where
  L : Type u
  field : Field L
  base : Spec (.of L) ⟶ Spec (S.residueField s)
  point : Bool → (Spec (.of L) ⟶ T)
  over : ∀ i, point i ≫ π = base ≫ S.fromSpecResidueField s
  distinct : Function.Injective point
  covers : ∀ z : (pullback π (base ≫ S.fromSpecResidueField s) : Scheme),
    ∃ (i : Bool) (x : Spec (.of L)), (pullback.lift (point i) (𝟙 _) (by simp [over])) x = z

attribute [instance] Sheets.field

namespace Sheets

variable {π} {s : S} (a : Sheets π s)

def pair (i j : Bool) : Spec (.of a.L) ⟶ pullback π π :=
  pullback.lift (a.point i) (a.point j) ((a.over i).trans (a.over j).symm)

abbrev squareMap (π : T ⟶ S) := pullback.fst π π ≫ π

theorem pair_over (i j : Bool) : squareMap π (a.pair i j default) = s := by
  have h : a.pair i j ≫ squareMap π = a.base ≫ S.fromSpecResidueField s := by
    rw [pair, squareMap, pullback.lift_fst_assoc, a.over]
  exact (congrArg (fun f ↦ f default) h).trans (S.fromSpecResidueField_apply s _)

/-- All four tests are over the same field, including the two crossed pairs. -/
theorem exhaustive (a : Sheets π s) (w : (pullback π π : Scheme)) (hw : squareMap π w = s) :
    ∃ i j, a.pair i j default = w := by
  obtain ⟨v, hv⟩ := (GeometricFiberPoints.mem_range_iff (squareMap π) s a.base w).mpr hw
  obtain ⟨i, j, x, h⟩ := DoubleFiber.cover π _ a.point a.over a.covers v
  rw [Subsingleton.elim x default] at h
  exact ⟨i, j, h.trans hv⟩

variable [IsFinite π]

theorem mem_graph (g : T ⟶ T) (hg : g ≫ π = π) (i j : Bool) :
    a.pair i j default ∈ Set.range (GraphPoint.embedding π g hg) ↔
      a.point j = a.point i ≫ g := by
  rw [GraphPoint.mem_iff]
  simp only [pair, pullback.lift_snd, pullback.lift_fst_assoc]

end Sheets

variable (k : Type u) [Field k] (p : S ⟶ Spec (.of k)) [LocallyOfFiniteType p]
  (π : T ⟶ S) (m : ℤ)

/-- Generic data for the double cover and the morphism exchanging its sheets. -/
structure RulingCover where
  bound : ∀ s, DimensionFunction.ofLocallyOfFiniteType k S p s ≤ m
  split : ∀ s, DimensionFunction.ofLocallyOfFiniteType k S p s = m → Sheets π s
  swap : T ⟶ T
  over : swap ≫ π = π
  exchange : ∀ s h i, (split s h).point i ≫ swap = (split s h).point (!i)

namespace RulingCover

open Sheets

variable [IsNoetherian S] [IsFinite π]

local instance squareNoetherian : IsNoetherian (pullback π π) :=
  FiniteBoundary.noetherian_of_finite (squareMap π)

abbrev grading := DimensionFunction.ofLocallyOfFiniteType k _ (squareMap π ≫ p)
abbrev Chow := RationalChowGroup (grading k p π) m

variable {k p π m} (D : RulingCover k p π m)

omit [AlgebraicGeometry.IsNoetherian S] in
theorem top (D : RulingCover k p π m) (w : (pullback π π : Scheme)) :
    grading k p π w ≤ m :=
  FiniteBoundary.degree_le k p (squareMap π) m D.bound w

local notation "δ" => DimensionFunction.ofLocallyOfFiniteType k S p
local notation "γ" => grading k p π

omit [AlgebraicGeometry.IsNoetherian S] in
theorem degree (w : (pullback π π : Scheme)) : γ w = δ (squareMap π w) :=
  DimensionFunction.ofLocallyOfFiniteType_apply_of_isFinite k p (squareMap π) w

def entry (s : S) (h : δ s = m) (i j : Bool) : Chow k p π m →ₗ[ℚ] ℚ :=
  TopChow.atPoint γ m D.top ((D.split s h).pair i j default)
    (by rw [degree, Sheets.pair_over, h])

/-- Joint injectivity permits testing once per top component after splitting. -/
theorem ext (D : RulingCover k p π m) {c d : Chow k p π m}
    (h : ∀ s hs i j, D.entry s hs i j c = D.entry s hs i j d) : c = d := by
  apply TopChow.ext γ m D.top
  intro w hw
  have hs : δ (squareMap π w) = m := (degree w).symm.trans hw
  obtain ⟨i,j,e⟩ := (D.split _ hs).exhaustive w rfl
  specialize h _ hs i j
  unfold entry at h
  simpa only [e] using h

/-- The reduced top class of the actual closed graph. -/
def graph (g : T ⟶ T) (hg : g ≫ π = π) : Chow k p π m :=
  TopChow.reduced γ m D.top (Set.range (GraphPoint.embedding π g hg))

def diagonal : Chow k p π m := D.graph (𝟙 T) (Category.id_comp π)
def exchangeGraph : Chow k p π m := D.graph D.swap D.over

open scoped Classical in
theorem entry_graph (s : S) (h : δ s = m) (i j : Bool) (g : T ⟶ T) (hg : g ≫ π = π) :
    D.entry s h i j (D.graph g hg) =
      if (D.split s h).point j = (D.split s h).point i ≫ g then 1 else 0 := by
  rw [entry, graph, TopChow.atPoint_reduced, Sheets.mem_graph]

theorem entry_diagonal (s : S) (h : δ s = m) (i j : Bool) :
    D.entry s h i j D.diagonal = if i = j then 1 else 0 := by
  rw [diagonal, entry_graph, Category.comp_id]
  simp only [(D.split s h).distinct.eq_iff, eq_comm]

theorem entry_exchange (s : S) (h : δ s = m) (i j : Bool) :
    D.entry s h i j D.exchangeGraph = if i = j then 0 else 1 := by
  rw [exchangeGraph, entry_graph, D.exchange]
  simp only [(D.split s h).distinct.eq_iff]
  cases i <;> cases j <;> decide

/-- Assemble a class from coefficients specified on the original space. -/
def assemble (f : ∀ w, γ w = m → ℚ) : Chow k p π m :=
  (TopChow.coordinates γ m D.top).symm fun Z ↦ f (ambientGenericPoint Z.val) Z.property

theorem entry_assemble (s : S) (h : δ s = m) (i j : Bool) (f : ∀ w, γ w = m → ℚ) :
    D.entry s h i j (D.assemble f) =
      f ((D.split s h).pair i j default) (by rw [degree, pair_over, h]) := by
  simp only [entry, TopChow.atPoint, LinearMap.comp_apply, LinearMap.proj_apply,
    LinearEquiv.coe_coe, assemble, LinearEquiv.apply_symm_apply, ambientGenericPoint_pointSupport]

end RulingCover
end HodgeConjecture.Incidence
