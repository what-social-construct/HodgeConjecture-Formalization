module

public import HodgeConjecture.Realization.GeometricComponentPaths

/-!
# Gluing the local clopen test on each irreducible component

Two Zariski neighborhoods of complex points on the same component both
contain its generic point. A closed point of their intersection compares
the two local values of an analytic clopen test.
-/

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.GeometricHodge

open AlgebraicGeometry CategoryTheory SchemeCycles TopologicalSpace

variable {X : Scheme.{0}}

private theorem generic_mem_of_component {f : X ⟶ Spec (.of ℂ)}
    {a : genericPoints X} {x : Scheme.ComplexPoints f} {U : X.Opens}
    (hx : x ∈ componentPoints f a) (hU : x.Mem U) : a.val ∈ U := by
  obtain ⟨t, ht⟩ := hx
  rw [pointSupport_support] at ht
  have hs : a.val ⤳ x.hom t := specializes_iff_mem_closure.mpr ht
  exact hs.mem_open U.isOpen ((Scheme.ComplexPoints.mem_iff t).mp hU)

/-- Smooth complex points on one algebraic component can be joined by
paths if each analytic clopen test is locally constant in Zariski opens. -/
theorem componentPaths_of_clopens (f : X ⟶ Spec (.of ℂ)) [LocallyOfFiniteType f]
    (d : ℕ) [SmoothOfRelativeDimension d f]
    (h : ∀ (A : Set (Scheme.ComplexPoints f)), IsClopen A → ∀ x : Scheme.ComplexPoints f,
      ∃ U : X.Opens, x.Mem U ∧ ∀ y : Scheme.ComplexPoints f, y.Mem U → (y ∈ A ↔ x ∈ A)) :
    ComponentPaths f := by
  have : LocallyPathConnectedSpace (Scheme.ComplexPoints f) :=
    ChartedSpace.locallyPathConnectedSpace (Fin d → ℂ) _
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  intro a x hx y hy
  rw [← mem_pathComponent_iff, pathComponent_eq_connectedComponent]
  obtain ⟨U, hxU, hU⟩ := h (connectedComponent x) isClopen_connectedComponent x
  obtain ⟨V, hyV, hV⟩ := h (connectedComponent x) isClopen_connectedComponent y
  have hUV : (↑(U ⊓ V) : Set X).Nonempty :=
    ⟨a.val, generic_mem_of_component hx hxU, generic_mem_of_component hy hyV⟩
  obtain ⟨z, hz, hc⟩ := nonempty_inter_closedPoints hUV (U ⊓ V).isOpen.isLocallyClosed
  let q : Scheme.ComplexPoints f := ⟨pointOfClosedPoint f z hc, pointOfClosedPoint_comp f z hc⟩
  have hq : q.Mem (U ⊓ V) := by
    apply (Scheme.ComplexPoints.mem_iff (IsLocalRing.closedPoint ℂ)).mpr
    change pointOfClosedPoint f z hc _ ∈ U ⊓ V
    rw [pointOfClosedPoint_apply]
    exact hz
  exact (hV q (hq.mono inf_le_right)).mp
    ((hU q (hq.mono inf_le_left)).mpr mem_connectedComponent)

end HodgeConjecture.GeometricHodge
