module

public import HodgeConjecture.Realization.Betti.IsolatedPointTrace
public import HodgeConjecture.Realization.Betti.PointLowDegrees
public import HodgeConjecture.Realization.Betti.ChartIndependence
public import HodgeConjecture.Realization.FinitePointSupports
public import HodgeConjecture.Realization.ProjectiveTopology

/-!
# Point traces on smooth complex varieties

Compute the supported group in a chosen chart. Below twice the dimension
it vanishes. In the top degree the relative boundary and angular trace
provide a rational coordinate. Holomorphic changes of chart preserve
this coordinate and the relative unit exactly.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture

open scoped Manifold ContDiff
open IsManifold

namespace SingularSupports

def originTrace : ∀ d : ℕ, Supported (Fin d → ℂ) {0} (2 * d) ≃ₗ[ℚ] ℚ
  | 0 => isolatedPointTrace
  | d + 1 => positiveOriginTrace d

theorem origin_below (d m : ℕ) (hlt : m < 2 * d) :
    Subsingleton (Supported (Fin d → ℂ) {0} m) := by
  cases d with
  | zero => omega
  | succ d =>
    by_cases hm : m ≤ 1
    · exact point_low d m hm
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
      have := AngularCohomology.below d n (by omega) (by omega)
      exact (originBoundary (d + 1) n (by omega)).surjective.subsingleton

variable {X : Type} [TopologicalSpace X] [T1Space X] {d : ℕ}
  (e : OpenPartialHomeomorph X (Fin d → ℂ)) (x : X) (hx : x ∈ e.source)

/-- Excision to this chart, centered at the chosen point. -/
def chartTrace : Supported X {x} (2 * d) ≃ₗ[ℚ] ℚ :=
  (centeredChart e x hx (2 * d)).trans (originTrace d)

include e hx in
theorem chart_below (m : ℕ) (hlt : m < 2 * d) :
    Subsingleton (Supported X {x} m) := by
  have := origin_below d m hlt
  exact (centeredChart e x hx m).symm.surjective.subsingleton

/-- For arbitrary topological charts the transition scalar is nonzero. -/
theorem chartTrace_transition (e' : OpenPartialHomeomorph X (Fin d → ℂ))
    (hx' : x ∈ e'.source) :
    ∃ q : ℚ, q ≠ 0 ∧ (chartTrace e' x hx').symm 1 = q • (chartTrace e x hx).symm 1 := by
  let t := chartTrace e x hx
  let u := (chartTrace e' x hx').symm 1
  refine ⟨t u, ?_, ?_⟩
  · simp [t, u]
  · change u = t u • t.symm 1
    rw [← map_smul, smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]

section Analytic

variable [ChartedSpace (Fin d → ℂ) X]
  (e' : OpenPartialHomeomorph X (Fin d → ℂ)) (hx' : x ∈ e'.source)
  (he : e ∈ maximalAtlas 𝓘(ℂ, Fin d → ℂ) ω X)
  (he' : e' ∈ maximalAtlas 𝓘(ℂ, Fin d → ℂ) ω X)

include he he' in
/-- The entire trace is unchanged under analytic coordinate changes. -/
theorem chartTrace_eq :
    chartTrace e x hx = chartTrace e' x hx' := by
  unfold chartTrace
  rw [ChartOrientation.centeredChart_eq e e' x hx hx' he he']

include he he' in
/-- This identifies the scalar of any comparison of the two units. -/
theorem chartTrace_transition_eq_one {q : ℚ}
    (hq : (chartTrace e' x hx').symm 1 = q • (chartTrace e x hx).symm 1) :
    q = 1 := by
  rw [chartTrace_eq e x hx e' hx' he he'] at hq
  have h := congrArg (chartTrace e' x hx') hq
  simpa using h.symm

end Analytic

end SingularSupports

namespace GeometricHodge.Variety

open AlgebraicGeometry CategoryTheory SchemeCycles AmbientCycleClass SingularSupports

variable (V : Variety)

/-- Use the atlas from étale coordinates on the original complex point space. -/
def pointTraces : PointTraces V.map (2 * V.dim) := fun x ↦
  chartTrace (chartAt (Fin V.dim → ℂ) x) x (mem_chart_source _ _)

/-- Any chart in the maximal complex analytic atlas computes the same trace. -/
theorem pointTraces_eq_chartTrace (x : Scheme.ComplexPoints V.map)
    (e : OpenPartialHomeomorph (Scheme.ComplexPoints V.map) (Fin V.dim → ℂ))
    (hx : x ∈ e.source)
    (he : e ∈ maximalAtlas 𝓘(ℂ, Fin V.dim → ℂ) ω (Scheme.ComplexPoints V.map)) :
    V.pointTraces x = chartTrace e x hx :=
  chartTrace_eq (chartAt (Fin V.dim → ℂ) x) x (mem_chart_source _ _) e hx
    (chart_mem_maximalAtlas x) he

@[simp] theorem pointTraces_unit (x : Scheme.ComplexPoints V.map) :
    V.pointTraces x ((V.pointTraces x).symm 1) = 1 :=
  LinearEquiv.apply_symm_apply _ _

theorem point_below (x : Scheme.ComplexPoints V.map) (m : ℕ) (hlt : m < 2 * V.dim) :
    Subsingleton (Supported _ {x} m) :=
  chart_below (chartAt (Fin V.dim → ℂ) x) x (mem_chart_source _ _) m hlt

/-- Vanishing on lower supports for curves, including both degrees used
in the removal of finitely many points from the curve. -/
theorem lowerVanishing_one (m : ℕ) (hlt : m < 2 * V.dim) :
    LowerVanishing V.map (DimensionFunction.ofLocallyOfFiniteType ℂ _ V.map) 1 m :=
  lowerVanishing_one_of_points V.map m (fun x ↦ V.point_below x m hlt)

theorem crossingsVanish_one (m : ℕ) (hlt : m < 2 * V.dim) :
    CrossingsVanish V.map (DimensionFunction.ofLocallyOfFiniteType ℂ _ V.map) 1 m :=
  crossingsVanish_of_lower _ _ _ m (V.lowerVanishing_one m hlt)

end GeometricHodge.Variety

end HodgeConjecture
