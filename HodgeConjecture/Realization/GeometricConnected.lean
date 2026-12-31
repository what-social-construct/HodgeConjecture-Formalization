module

public import HodgeConjecture.Geometry.Connected.ChartBridge
public import HodgeConjecture.Geometry.Connected.Constancy
public import HodgeConjecture.Geometry.Connected.Localization
public import HodgeConjecture.Geometry.Connected.StandardLocal
public import HodgeConjecture.Realization.GeometricPathGluing

/-!
# Complex paths on smooth algebraic components

The clopen test on a prime equation passes through standard étale charts,
localization and smooth coordinates. Applying it to a path component
supplies the common geometric input to the two extreme codimensions.
-/

public section

set_option autoImplicit false

namespace HodgeConjecture.GeometricHodge

open AlgebraicGeometry CategoryTheory TopologicalSpace AnalyticConnected

/-- Any two complex points on the same component can be joined in the ambient space. -/
theorem componentPaths_of_smooth {X : Scheme.{0}} (f : X ⟶ Spec (.of ℂ))
    [LocallyOfFiniteType f] (d : ℕ) [SmoothOfRelativeDimension d f] : ComponentPaths f :=
  componentPaths_of_clopens f d
    (local_of_smooth f d (etale_local (standard_local (rootTest (Fin d)))))

/-- Every irreducible component has connected complex points in the analytic topology. -/
theorem component_connected {X : Scheme.{0}} (f : X ⟶ Spec (.of ℂ))
    [LocallyOfFiniteType f] [IsNoetherian X] (d : ℕ) [SmoothOfRelativeDimension d f]
    (a : genericPoints X) : IsConnected (componentPoints f a) :=
  (componentPaths_iff_connected f d).mp (componentPaths_of_smooth f d) a

/-- The signed evaluation difference vanishes on all of H⁰ on one component. -/
theorem aVanishingCycle_on_component (V : Variety) {a : genericPoints V.scheme}
    {x y : Scheme.ComplexPoints V.map} (hx : x ∈ componentPoints V.map a)
    (hy : y ∈ componentPoints V.map a) :
    Specialization.aVanishingCycle (readZero V.map x) (readZero V.map y) = 0 :=
  (aVanishingCycle_eq_zero_iff_joined V.map x y).mpr
    (componentPaths_of_smooth V.map V.dim a x hx y hy)

/-- The normalized component map is an isomorphism onto rational Betti H⁰. -/
theorem bijective_zero (V : Variety) : Function.Bijective (componentCycleZero V.map V.dim) :=
  componentCycleZero_bijective V.map V.dim (componentPaths_of_smooth V.map V.dim)

theorem at_zero (V : Variety) : At V.map V.dim 0 (componentCycleZero V.map V.dim) :=
  at_zero_of_componentPaths V.map V.dim (componentPaths_of_smooth V.map V.dim)

theorem comparison_zero (V : Variety) :
    Function.Bijective
      (Scheme.ComplexPoints.holomorphicBettiComparison (x := V.map) V.dim 0) :=
  comparison_zero_of_componentPaths V (componentPaths_of_smooth V.map V.dim)

end HodgeConjecture.GeometricHodge
