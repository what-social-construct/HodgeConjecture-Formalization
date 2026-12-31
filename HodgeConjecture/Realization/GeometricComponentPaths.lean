module

public import Solution
public import HodgeConjecture.Realization.GeometricCycleZeroLift
public import HodgeConjecture.Realization.GeometricFilteredComparison

/-!
# The exact geometric condition in codimension zero

The image of the component map is constant on each algebraic component.
A singular zero-cocycle distinguishes points in different path components.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.GeometricHodge

open AlgebraicGeometry CategoryTheory TopologicalSpace

section Filtration

variable {X : Scheme.{0}} (f : X ⟶ Spec (.of ℂ)) (d : ℕ) [SmoothOfRelativeDimension d f]

/-- The whole holomorphic complex starts in degree zero. -/
@[simp] theorem filtration_zero (p : ℕ) : filtration f d p 0 = ⊤ := by
  simp [filtration]

/-- Every rational degree-zero Betti class passes the intrinsic filtration test.
This holds even when the complex point space has multiple components. -/
@[simp] theorem hodgeClasses_zero : hodgeClasses f d 0 = ⊤ := by
  apply top_unique
  intro α _
  simp [hodgeClasses, HodgeFiltration.mem_rationalHodgeClasses_iff]

end Filtration

section Components

variable {X : Scheme.{0}} (f : X ⟶ Spec (.of ℂ)) [LocallyOfFiniteType f]
  [IsNoetherian X] (d : ℕ) [SmoothOfRelativeDimension d f]

/-- Different path components are distinguished by a rational zero-class. -/
private def pathIndicator (x : Scheme.ComplexPoints f) :
    SingularDegreeZero.H0 (Scheme.ComplexPoints f) := by
  classical
  let g (y : Scheme.ComplexPoints f) : ℚ := if Joined x y then 1 else 0
  refine ⟨fun σ ↦ g (σ default), (SingularDegreeZero.mem_kernel_iff _ _).mpr ?_⟩
  intro γ
  have he (y z : Scheme.ComplexPoints f) (h : Joined y z) : g y = g z := by
    have hj : Joined x y ↔ Joined x z := ⟨fun a ↦ a.trans h, fun b ↦ b.trans h.symm⟩
    simp [g, hj]
  exact he _ _ ((PathConnectedSpace.joined _ _).map γ.continuous)

open Specialization (aVanishingCycle)

omit [LocallyOfFiniteType f] [AlgebraicGeometry.IsNoetherian X] in
/-- The signed evaluation at y minus the evaluation at x vanishes on
all of H⁰ precisely when the two points can be joined by a path. -/
theorem aVanishingCycle_eq_zero_iff_joined (x y : Scheme.ComplexPoints f) :
    aVanishingCycle (readZero f x) (readZero f y) = 0 ↔ Joined x y := by
  classical
  rw [aVanishingCycle, sub_eq_zero, eq_comm]
  constructor
  · intro h
    let e := (SingularCochains.cohomologyZeroIso (Scheme.ComplexPoints f)).toLinearEquiv
    have he := LinearMap.congr_fun h (e.symm (pathIndicator f x))
    change SingularDegreeZero.eval _ (e (e.symm _)) x =
      SingularDegreeZero.eval _ (e (e.symm _)) y at he
    rw [LinearEquiv.apply_symm_apply] at he
    by_contra hn
    change (if Joined x x then (1 : ℚ) else 0) = (if Joined x y then 1 else 0) at he
    simp [Joined.refl, hn] at he
  · intro h
    apply LinearMap.ext
    intro α
    exact SingularDegreeZero.eval_eq_of_joined
      ((SingularCochains.cohomologyZeroIso (Scheme.ComplexPoints f)).hom α) h

/-- The image consists exactly of the zero-classes killed by every signed
pair of evaluations on the same algebraic component. -/
theorem mem_range_componentCycleZero_iff (α : Betti f 0) :
    α ∈ LinearMap.range (componentCycleZero f d) ↔
      ∀ a : genericPoints X, ∀ x ∈ componentPoints f a, ∀ y ∈ componentPoints f a,
        aVanishingCycle (readZero f x) (readZero f y) α = 0 := by
  classical
  constructor
  · rintro ⟨z, rfl⟩ a x hx y hy
    rw [aVanishingCycle, LinearMap.sub_apply, sub_eq_zero, ← reconstructZero_leftInverse f d z]
    simp only [reconstructZero, LinearMap.sum_apply, LinearMap.smulRight_apply, map_sum, map_smul,
      readZero_generator f d _ hx, readZero_generator f d _ hy]
  · intro h
    refine ⟨reconstructZero f d α, ?_⟩
    apply (SingularCochains.cohomologyZeroIso _).toLinearEquiv.injective
    apply SingularDegreeZero.eval_injective
    funext x
    change readZero f x (componentCycleZero f d (reconstructZero f d α)) = readZero f x α
    obtain ⟨a, ha⟩ := exists_component_of_point f x
    rw [readZero_reconstructZero f d ha]
    exact sub_eq_zero.mp (h a x ha _ (component_nonempty f a).choose_spec)

/-- The degree-zero Hodge target is equivalent to the component path condition. -/
theorem at_zero_iff_componentPaths :
    At f d 0 (componentCycleZero f d) ↔ ComponentPaths f := by
  refine ⟨?_, at_zero_of_componentPaths f d⟩
  intro h a x hx y hy
  apply (aVanishingCycle_eq_zero_iff_joined f x y).mp
  apply LinearMap.ext
  intro α
  exact (mem_range_componentCycleZero_iff f d α).mp
    (h α (by rw [hodgeClasses_zero]; trivial)) a x hx y hy

include d in
/-- Smooth charts reduce the path test to ordinary analytic connectedness
of the complex points of each algebraic component. -/
theorem componentPaths_iff_connected :
    ComponentPaths f ↔ ∀ a : genericPoints X, IsConnected (componentPoints f a) := by
  have : LocallyPathConnectedSpace (Scheme.ComplexPoints f) :=
    ChartedSpace.locallyPathConnectedSpace (Fin d → ℂ) _
  constructor
  · intro h a
    obtain ⟨x, hx⟩ := component_nonempty f a
    have he : componentPoints f a = pathComponent x := by
      ext y
      rw [mem_pathComponent_iff]
      refine ⟨h a x hx y, fun hy ↦ ?_⟩
      exact (TopDimensionalCycleClass.pathStable_of_open f _ d (isOpen_top_support f d)
        _ (component_degree f d a) hy).mp hx
    rw [he, pathComponent_eq_connectedComponent]
    exact isConnected_connectedComponent
  · intro h a x hx y hy
    rw [← mem_pathComponent_iff, pathComponent_eq_connectedComponent]
    exact (h a).isPreconnected.subset_connectedComponent hx hy

include d in
/-- Finitely many component evaluations are sufficient for finiteness of H⁰. -/
theorem finite_betti_zero (hc : ComponentPaths f) : FiniteDimensional ℚ (Betti f 0) := by
  classical
  let : Fintype (genericPoints X) :=
    (genericPoints.finite NoetherianSpace.finite_irreducibleComponents).fintype
  let r := LinearMap.pi (fun a : genericPoints X ↦ readZero f (component_nonempty f a).choose)
  apply FiniteDimensional.of_injective r
  intro x y hxy
  apply (reconstructZero_rightInverse f d hc).injective
  simp only [reconstructZero, LinearMap.sum_apply, LinearMap.smulRight_apply]
  exact Finset.sum_congr rfl (fun a _ ↦ congrArg (fun q : ℚ ↦ q • componentGenerator f d a)
    (congrFun hxy a))

end Components

theorem comparison_zero_of_componentPaths (V : Variety) (hc : ComponentPaths V.map) :
    Function.Bijective
      (Scheme.ComplexPoints.holomorphicBettiComparison (x := V.map) V.dim 0) := by
  let : FiniteDimensional ℚ (SchemeBetti.Cohomology V.map 0) := finite_betti_zero V.map V.dim hc
  exact V.comparison_bijective 0

end HodgeConjecture.GeometricHodge
