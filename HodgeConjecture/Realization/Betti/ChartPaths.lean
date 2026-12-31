module

public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Path invariance from charts

Constancy along paths inside chart sources gives local constancy and
hence constancy along all paths. For a family over a parameter space,
a path between two parameters gives a homotopy of the two inclusions.
-/

@[expose] public section

set_option autoImplicit false

namespace HodgeConjecture.ChartPaths

/-- Paths in individual chart sources suffice to check path invariance. -/
theorem eq_of_joined {X H B : Type} [TopologicalSpace X] [TopologicalSpace H]
    [ChartedSpace H X] [LocallyPathConnectedSpace H] (f : X → B)
    (h : ∀ e ∈ atlas H X, ∀ a b : e.source, Joined a b → f a.val = f b.val)
    {x y : X} (hxy : Joined x y) : f x = f y := by
  have := ChartedSpace.locallyPathConnectedSpace H X
  have hf : IsLocallyConstant f := by
    refine (IsLocallyConstant.iff_eventually_eq f).mpr fun u ↦ ?_
    filter_upwards [pathComponentIn_mem_nhds (chart_source_mem_nhds H u)] with v hv
    have huv : JoinedIn (chartAt H u).source u v := hv
    exact (h _ (chart_mem_atlas H u) _ _ huv.joined_subtype).symm
  exact hf.apply_eq_of_isPreconnected isPathConnected_pathComponent.isConnected.isPreconnected
    (mem_pathComponent_self x) hxy

/-- Include the fiber with fixed second coordinate. -/
def slice (X : Type) [TopologicalSpace X] {T : Type} [TopologicalSpace T] (a : T) :
    C(X, X × T) :=
  ⟨fun x ↦ (x, a), continuous_id.prodMk continuous_const⟩

theorem slices_homotopic {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
    {a b : T} (h : Joined a b) : ContinuousMap.Homotopic (slice X a) (slice X b) := by
  obtain ⟨γ⟩ := h
  exact ⟨{
    toFun := fun p ↦ (p.2, γ p.1)
    continuous_toFun := by fun_prop
    map_zero_left := fun _ ↦ Prod.ext rfl γ.source
    map_one_left := fun _ ↦ Prod.ext rfl γ.target }⟩

end HodgeConjecture.ChartPaths
