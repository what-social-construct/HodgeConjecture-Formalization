module

public import HodgeConjecture.Realization.GeometricPointTrace
public import HodgeConjecture.Realization.GeometricCycleFamily

/-!
# Cycle data after computing point supports

At codimension p + 1 we need new traces only for supports of positive
dimension. The crossing hypothesis starts at support dimension two.
Residue equations still involve the specific choice of relative units.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.GeometricHodge

open AlgebraicGeometry CategoryTheory SchemeCycles AmbientCycleClass OpenCycleClass SingularSupports

variable (V : Variety) (p : ℕ)

/-- A trace on a curve off a closed set of points extends across those
points by the two consecutive vanishing theorems. -/
def Variety.curveTraceOfRemoval (hd : V.dim = p + 2)
    (W : IntegralClosedSubscheme V.scheme) (D : Set V.scheme) (hc : IsClosed D)
    (hl : ∀ y ∈ D, grading V.map y < 1) (hs : D ⊆ W.val.support)
    (e : Supported _ (remaining _ (complexSupport V.map W) (pointsOver V.map D))
      (2 * (p + 1)) ≃ₗ[ℚ] ℚ) :
    Supported _ (complexSupport V.map W) (2 * (p + 1)) ≃ₗ[ℚ] ℚ :=
  traceOfRemoval V.map _ 1 _ (V.lowerVanishing_one _ (by omega))
    (V.lowerVanishing_one _ (by omega)) W D hc hl hs e

/-- Express the computed coordinate in the grading used for codimension p + 1. -/
def Variety.topPointTraces (hd : p + 1 = V.dim) : PointTraces V.map (2 * (p + 1)) := by
  rw [hd]
  exact V.pointTraces

/-- Use the chart trace at top codimension, with the same grading as
the rational Chow quotient. -/
def Variety.tracesInRange (hp : p < V.dim)
    (e : p + 1 < V.dim → PositiveTraces V.map V.dim p) :
    PositiveTraces V.map V.dim p := by
  by_cases h : p + 1 < V.dim
  · exact e h
  · have hd : p + 1 = V.dim := by omega
    exact fun W hw ↦ tracesOfPoints V.map _ (V.topPointTraces p hd) W
      (hw.trans (show (V.dim : ℤ) - (p + 1 : ℕ) = 0 by omega))

/-- The only local hypotheses still needed for each positive codimension. -/
structure ChartData (hp : p < V.dim) where
  traces : p + 1 < V.dim → PositiveTraces V.map V.dim p
  crossings : p + 2 < V.dim →
    CrossingsVanish V.map (grading V.map) ((V.dim : ℤ) - (p + 1 : ℕ)) (2 * (p + 1))
  residues : HasComponentResidues V.map (grading V.map) ((V.dim : ℤ) - (p + 1 : ℕ)) (2 * p + 1)
    (units V.map _ _ _ (V.tracesInRange p hp traces))

namespace ChartData

/-- At top codimension no trace, crossing condition or residue witness
is needed if the degree cancels and the computed absolute point classes
agree on each principal divisor. -/
def ofPointDegrees (hd : p + 1 = V.dim)
    (degree : ∀ b : PrincipalRelationData (grading V.map) 0,
      let c := coefficients _ _ (divisor _ _ b)
      ∑ i ∈ c.support, c i = 0)
    (same : ∀ b : PrincipalRelationData (grading V.map) 0, ∃ u : Betti V.map (p + 1),
      ∀ i ∈ (coefficients _ _ (divisor _ _ b)).support,
        absolute V.map (grading V.map) 0 _
          (units _ _ _ _ (tracesOfPoints _ _ (V.topPointTraces p hd))) i.val i.property = u) :
    ChartData V p (by omega) := by
  refine ⟨fun h ↦ False.elim (by omega), fun h ↦ False.elim (by omega), ?_⟩
  have aux (n : ℤ) (hn : n = 0) :
      HasComponentResidues V.map (grading V.map) n (2 * p + 1)
        (units _ _ _ _ (fun W hw ↦ tracesOfPoints _ _ (V.topPointTraces p hd) W
          (hw.trans hn))) := by
    subst n
    exact pointResidues_of_degree V.map p (V.topPointTraces p hd) degree same
  unfold Variety.tracesInRange
  rw [dite_eq_right (show ¬ p + 1 < V.dim by omega)]
  exact aux _ (by omega)

variable {V p} {hp : p < V.dim} (a : ChartData V p hp)

theorem crossingVanishing (a : ChartData V p hp) (h : p + 1 < V.dim) :
    CrossingsVanish V.map (grading V.map) ((V.dim : ℤ) - (p + 1 : ℕ)) (2 * (p + 1)) := by
  by_cases h' : p + 2 < V.dim
  · exact a.crossings h'
  · rw [show (V.dim : ℤ) - (p + 1 : ℕ) = 1 by omega]
    exact V.crossingsVanish_one _ (by omega)

def toLocalData (a : ChartData V p hp) : LocalData V.map V.dim p :=
  ⟨V.tracesInRange p hp a.traces, a.crossingVanishing, a.residues⟩

/-- The map constructed with these traces lifts each vanishing class on
the very support whose complement killed it. -/
theorem lift_away (W : IntegralClosedSubscheme V.scheme)
    (hw : supportDegree (grading V.map) W = (V.dim : ℤ) - (p + 1 : ℕ))
    (x : Betti V.map (p + 1)) (hx : away V.map (2 * (p + 1)) W x = 0) :
    ∃ q : ℚ, a.toLocalData.cycleMap hp (q • fundamentalClass _ _ W hw) = x :=
  AmbientCycleClass.lift_away V.map _ _ (2 * p + 1) a.toLocalData.traces
    (a.toLocalData.vanishing hp) a.residues W hw x hx

end ChartData

end HodgeConjecture.GeometricHodge
