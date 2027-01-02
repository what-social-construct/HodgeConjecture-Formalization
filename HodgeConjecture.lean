module

public import HodgeConjecture.Correspondence.GenericIncidence
public import HodgeConjecture.Correspondence.SignComparison
public import HodgeConjecture.LinearAlgebra.BoundaryProjector
public import HodgeConjecture.LinearAlgebra.TransferReconstruction
public import HodgeConjecture.Realization.CollapseInvolution
public import HodgeConjecture.Realization.CorrespondenceSquare
public import HodgeConjecture.Realization.FourfoldReconstruction
public import HodgeConjecture.Realization.QuadricContinuity
public import HodgeConjecture.LinearAlgebra.RelationSequence
public import HodgeConjecture.Realization.FourfoldSupport
public import HodgeConjecture.Realization.GeometricAboveDimension
public import HodgeConjecture.Realization.GeometricConnected
public import HodgeConjecture.Realization.GeometricCollapse
public import HodgeConjecture.Realization.PointDegreeDescent
public import HodgeConjecture.Realization.PrincipalDegrees

/-!
# Specialization and the rational Hodge target

The geometric statement fixes the rational Hodge test independently
of the cycle map. With maps and specialization data supplied only for
positive codimensions up to the dimension, the path criterion on
algebraic components accounts for codimension zero. We prove this
criterion using analytic constancy in smooth coordinates.

An independently supplied pure structure requires a comparison of its
middle filtration step. In positive codimension we build cycle maps from
supported traces, crossing vanishing and residue equations. Each support
gives a commuting square of linear projectors. Its image comparison supplies
the lift, and independent period tests give the detection step. Moving a point along a path preserves
its absolute class. A finite projection proves the principal degree formula
on every carrier curve. Together with the same component paths,
this proves the point residue equations.
Crossing vanishing is proved for points and curves. Higher support data,
classical normalization and the period tests remain open in general.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace HodgeConjecture.GeometricHodge

open LinearMap

/-- The test family can vary with both the variety and the codimension. -/
structure SpecializationData (X : Variety) (p : ℕ)
    (cl : Chow X.map X.dim p →ₗ[ℚ] Betti X.map p) where
  I : Type*
  W : I → Type*
  [groups : ∀ i, AddCommGroup (W i)]
  [modules : ∀ i, Module ℚ (W i)]
  B : Submodule ℚ (Betti X.map p)
  sp : ∀ i, Betti X.map p →ₗ[ℚ] W i
  T : I → Module.End ℚ (Betti X.map p)
  /-- Representatives are known on B. -/
  known : B ≤ range cl
  /-- Each specialization is constant along the corresponding operator. -/
  invariant : ∀ i x, sp i (T i x) = sp i x
  /-- No invariant functional zero on B separates a Hodge class from B. -/
  detect : ∀ φ : Module.Dual ℚ (Betti X.map p), (∀ i, φ.comp (T i) = φ) →
    (∀ x ∈ B, φ x = 0) → ∀ x ∈ hodgeClasses X.map X.dim p, φ x = 0
  /-- Every vanishing class has a rational Chow representative. -/
  lift : ∀ i, ker (sp i) ≤ range cl

/-- Apply the linear criterion to one variety and one codimension. -/
theorem SpecializationData.toAt {V : Variety} {p : ℕ}
    {cl : Chow V.map V.dim p →ₗ[ℚ] Betti V.map p}
    (data : SpecializationData V p cl) : At V.map V.dim p cl := by
  intro α hα
  obtain ⟨I, W, B, sp, T, known, invariant, detect, lift⟩ := data
  exact Specialization.descent cl B (hodgeClasses V.map V.dim p)
    sp T known invariant detect lift hα

/-- Specialization data in codimensions zero through the dimension suffice
for the statement in every codimension. -/
theorem statement_of_bounded_specialization (cl : CycleMaps)
    (data : ∀ (X : Variety) (p : ℕ), p ≤ X.dim → SpecializationData X p (cl X p)) :
    Statement cl := by
  intro X p
  by_cases hp : p ≤ X.dim
  · exact (data X p hp).toAt
  · exact at_of_dim_lt (lt_of_not_ge hp) (cl X p)

/-- The original criterion follows by restricting the supplied data. -/
theorem statement_of_specialization (cl : CycleMaps)
    (data : ∀ X p, SpecializationData X p (cl X p)) : Statement cl :=
  statement_of_bounded_specialization cl (fun X p _ ↦ data X p)

/-- For a pure structure whose middle step maps onto holomorphic
truncation, bounded specialization gives a Chow representative of each
rational class of type (p,p). The structure and the comparison of steps
are independent of the cycle map. -/
theorem represents_piece_of_bounded_specialization (cl : CycleMaps)
    (data : ∀ (X : Variety) (p : ℕ), p ≤ X.dim → SpecializationData X p (cl X p))
    (V : Variety) (p : ℕ) (S : PureRationalHodgeStructure (Betti V.map p) (2 * (p : ℤ)))
    (h : (S.filtration p).map
        (AlgebraicGeometry.Scheme.ComplexPoints.holomorphicBettiComparison
          (x := V.map) V.dim (2 * p)) = V.holomorphicStep p p) :
    ∀ x : Betti V.map p, RationalComplexification.embedding _ x ∈ S.piece p p →
      ∃ z, cl V p z = x :=
  (V.at_iff_of_comparison p S h (cl V p)).mp (statement_of_bounded_specialization cl data V p)

/-- Only positive codimensions up to the dimension require proposed maps.
The index p represents codimension p + 1. -/
abbrev PositiveCycleMaps :=
  ∀ (V : Variety) (p : ℕ), p < V.dim → Chow V.map V.dim (p + 1) →ₗ[ℚ] Betti V.map (p + 1)

/-- Use the component indicator map in codimension zero and the zero map
above the dimension. -/
def fromPositive (cl : PositiveCycleMaps) : CycleMaps := fun V q ↦
  match q with
  | 0 => componentCycleZero V.map V.dim
  | p + 1 => if hp : p < V.dim then cl V p hp else 0

/-- Under positive-codimension specialization, the remaining condition is
exactly that two points of one algebraic component can be joined by a path.
In dimension zero each component has a single complex point. -/
theorem statement_iff_of_positive_specialization (cl : PositiveCycleMaps)
    (data : ∀ (V : Variety) (p : ℕ) (hp : p < V.dim),
      SpecializationData V (p + 1) (cl V p hp)) :
    Statement (fromPositive cl) ↔ ∀ V : Variety, 0 < V.dim → ComponentPaths V.map := by
  constructor
  · exact fun h V _ ↦ (at_zero_iff_componentPaths V.map V.dim).mp (h V 0)
  · intro paths V q
    cases q with
    | zero =>
      apply (at_zero_iff_componentPaths V.map V.dim).mpr
      rcases Nat.eq_zero_or_pos V.dim with hd | hd
      · have : AlgebraicGeometry.SmoothOfRelativeDimension 0 V.map := by
          rw [← hd]
          exact V.smooth
        exact componentPaths_zero V.map
      · exact paths V hd
    | succ p =>
      by_cases hp : p < V.dim
      · simp only [fromPositive, dite_eq_left hp]
        exact (data V p hp).toAt
      · exact at_of_dim_lt (Nat.lt_succ_of_le (not_lt.mp hp)) _

/-- The rational diagonal has representatives for the assembled family
under the same middle-step comparison as in the bounded criterion. -/
theorem represents_piece_of_positive_specialization (cl : PositiveCycleMaps)
    (data : ∀ (V : Variety) (p : ℕ) (hp : p < V.dim),
      SpecializationData V (p + 1) (cl V p hp))
    (paths : ∀ V : Variety, 0 < V.dim → ComponentPaths V.map)
    (V : Variety) (q : ℕ) (S : PureRationalHodgeStructure (Betti V.map q) (2 * (q : ℤ)))
    (h : (S.filtration q).map
        (AlgebraicGeometry.Scheme.ComplexPoints.holomorphicBettiComparison
          (x := V.map) V.dim (2 * q)) = V.holomorphicStep q q) :
    ∀ x : Betti V.map q, RationalComplexification.embedding _ x ∈ S.piece q q →
      ∃ z, fromPositive cl V q z = x :=
  (V.at_iff_of_comparison q S h _).mp
    ((statement_iff_of_positive_specialization cl data).mpr paths V q)

section Local

open AmbientCycleClass OpenCycleClass SingularSupports TopologicalSpace

/-- Restrict to the actual complements of the selected integral supports.
Each lift uses the Chow image in the realization square for that support.
Only detection uses the period test. -/
def LocalData.specialization {V : Variety} {p : ℕ} (a : LocalData V.map V.dim p)
    (hp : p < V.dim) (t : PeriodTest V.map V.dim p a.traces) :
    SpecializationData V (p + 1) (a.cycleMap hp) := by
  let square := fun i ↦ a.supportSquare hp (t.support i) (t.degree i)
  let T := fun i ↦ (square i).T
  refine {
    I := Fin t.r
    W := fun i ↦ ↥((SubcomplexCochains.complex
      (boundary _ (complexSupport V.map (t.support i))).toSSet).homology (2 * (p + 1)))
    B := ⊥
    sp := fun i ↦ away V.map (2 * (p + 1)) (t.support i)
    T := T
    known := bot_le
    invariant := fun i ↦ (square i).invariant
    detect := ?_
    lift := ?_ }
  · have := t.finite
    intro φ hf _
    exact detect_by_periods V.map V.dim (p + 1) t.vectors t.independent t.type t.periods
      (by simpa using t.bound) T (fun i ↦ (square i).neg) φ hf
  · intro i
    exact (square i).ker_eq_map.le.trans LinearMap.map_le_range

variable (A : ∀ (V : Variety) (p : ℕ), p < V.dim → LocalData V.map V.dim p)
  (tests : ∀ (V : Variety) (p : ℕ) (hp : p < V.dim),
    PeriodTest V.map V.dim p (A V p hp).traces)

/-- The component map, oriented positive classes and the zero map above
the dimension give one family for the original geometric statement. -/
def fromLocalData : CycleMaps :=
  fromPositive (fun V p hp ↦ (A V p hp).cycleMap hp)

include tests in
/-- This equivalence identifies the role of analytic connectedness.
No positive cycle map or lift is supplied as an extra hypothesis. -/
theorem statement_iff_of_local_data :
    Statement (fromLocalData A) ↔ ∀ V : Variety, 0 < V.dim →
      ∀ a : genericPoints V.scheme, IsConnected (componentPoints V.map a) := by
  unfold fromLocalData
  rw [statement_iff_of_positive_specialization _
    (fun V p hp ↦ (A V p hp).specialization hp (tests V p hp))]
  exact forall_congr' fun V ↦ forall_congr' fun _ ↦ componentPaths_iff_connected V.map V.dim

include tests in
/-- Transfer to a supplied pure structure under the middle-step comparison. -/
theorem represents_piece_of_local_data
    (connected : ∀ V : Variety, 0 < V.dim →
      ∀ a : genericPoints V.scheme, IsConnected (componentPoints V.map a))
    (V : Variety) (q : ℕ) (S : PureRationalHodgeStructure (Betti V.map q) (2 * (q : ℤ)))
    (h : (S.filtration q).map
        (AlgebraicGeometry.Scheme.ComplexPoints.holomorphicBettiComparison
          (x := V.map) V.dim (2 * q)) = V.holomorphicStep q q) :
    ∀ x : Betti V.map q, RationalComplexification.embedding _ x ∈ S.piece q q →
      ∃ z, fromLocalData A V q z = x :=
  (V.at_iff_of_comparison q S h _).mp
    ((statement_iff_of_local_data A tests).mpr connected V q)

end Local

section Charts

open TopologicalSpace

variable (A : ∀ (V : Variety) (p : ℕ) (hp : p < V.dim), ChartData V p hp)
  (tests : ∀ (V : Variety) (p : ℕ) (hp : p < V.dim),
    PeriodTest V.map V.dim p (A V p hp).toLocalData.traces)

/-- Only positive-dimensional supports take traces as input. Only supports
of dimension at least two take crossing vanishing as input. -/
def fromCharts : CycleMaps :=
  fromLocalData (fun V p hp ↦ (A V p hp).toLocalData)

include tests in
theorem statement_iff_of_chart_data :
    Statement (fromCharts A) ↔ ∀ V : Variety, 0 < V.dim →
      ∀ a : genericPoints V.scheme, IsConnected (componentPoints V.map a) :=
  statement_iff_of_local_data (fun V p hp ↦ (A V p hp).toLocalData) tests

end Charts

section Degrees

open AlgebraicGeometry SchemeCycles AmbientCycleClass OpenCycleClass TopologicalSpace

variable
  (A : ∀ (V : Variety) (p : ℕ) (h : p + 1 < V.dim),
    ChartData V p (Nat.lt_trans (Nat.lt_succ_self p) h))
  (connected : ∀ V : Variety, 0 < V.dim →
    ∀ a : genericPoints V.scheme, IsConnected (componentPoints V.map a))
  (degrees : ∀ V : Variety, 0 < V.dim → PrincipalDegrees V)

/-- Supply chart data only for positive-dimensional supports. In top
codimension use the component paths already needed in codimension zero. -/
def chartsOfDegrees (V : Variety) (p : ℕ) (hp : p < V.dim) : ChartData V p hp := by
  by_cases h : p + 1 < V.dim
  · exact A V p h
  have hd : p + 1 = V.dim := by omega
  have hv : 0 < V.dim := by omega
  refine ChartData.ofDegree V p hd
    ((componentPaths_iff_connected V.map V.dim).mpr (connected V hv)) ?_
  intro b
  exact (divisor_degree_eq b).trans (Int.cast_eq_zero.mpr (degrees V hv b))

/-- Point residues and all point orientations are constructed in this
version. The period tests still apply in every positive codimension. -/
theorem statement_of_degrees
    (tests : ∀ (V : Variety) (p : ℕ) (hp : p < V.dim),
      PeriodTest V.map V.dim p (chartsOfDegrees A connected degrees V p hp).toLocalData.traces) :
    Statement (fromCharts (chartsOfDegrees A connected degrees)) :=
  (statement_iff_of_chart_data _ tests).mpr connected

/-- Construct all point residues by projecting the actual carrier curves.
The remaining chart inputs concern positive-dimensional supports alone. -/
theorem statement_of_positive_supports
    (tests : ∀ (V : Variety) (p : ℕ) (hp : p < V.dim),
      PeriodTest V.map V.dim p
        (chartsOfDegrees A connected (fun X _ ↦ principalDegrees X) V p hp).toLocalData.traces) :
    Statement (fromCharts (chartsOfDegrees A connected (fun X _ ↦ principalDegrees X))) :=
  statement_of_degrees A connected (fun X _ ↦ principalDegrees X) tests

/-- Complete the chart family by supplying the point traces and residues. -/
def chartsOfSupports (V : Variety) (p : ℕ) (hp : p < V.dim) : ChartData V p hp :=
  chartsOfDegrees A (fun X _ ↦ component_connected X.map X.dim)
    (fun X _ ↦ principalDegrees X) V p hp

/-- Only positive-dimensional supports require chart data. Period tests
are still required in every positive codimension through the dimension. -/
theorem statement_of_supports
    (tests : ∀ (V : Variety) (p : ℕ) (hp : p < V.dim),
      PeriodTest V.map V.dim p (chartsOfSupports A V p hp).toLocalData.traces) :
    Statement (fromCharts (chartsOfSupports A)) :=
  statement_of_positive_supports A (fun X _ ↦ component_connected X.map X.dim) tests

end Degrees

end HodgeConjecture.GeometricHodge
