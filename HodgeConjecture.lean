module

public import HodgeConjecture.Realization.GeometricAboveDimension
public import HodgeConjecture.Realization.GeometricComponentPaths

/-!
# Specialization and the rational Hodge target

The geometric statement fixes the rational Hodge test independently
of the cycle map. With maps and specialization data supplied only for
positive codimensions up to the dimension, the remaining condition is
exactly the path condition on algebraic components. The component map
in codimension zero is constructed here.

An independently supplied pure structure requires a comparison of its
middle filtration step. The positive cycle maps, specialization inputs
and the geometric identifications remain open in general.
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

end HodgeConjecture.GeometricHodge
