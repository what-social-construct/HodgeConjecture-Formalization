module

public import HodgeConjecture.Realization.GeometricPointTrace
public import HodgeConjecture.Realization.Betti.ChartPaths
public import HodgeConjecture.Realization.Betti.SupportExcision

/-!
# Moving the point class along a path

Over a chart U, the graph of U ↪ X is closed in X × U. In U × U the
coordinate difference pulls the unit at zero back to a class on this
graph. By excision it extends to X × U. Its restriction to each slice
gives the prescribed point unit. After forgetting supports these
restrictions agree along paths, and chart independence gives the result
on the entire manifold.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture

open ChartPaths SingularSupports

namespace SingularSupports

variable {X : Type} [TopologicalSpace X] [T2Space X] {d : ℕ}
  (e : OpenPartialHomeomorph X (Fin d → ℂ))

/-- A single class supported on the graph realizes all the chart units. -/
theorem exists_graph_class :
    ∃ w : Supported (X × ↥e.source) {p : X × ↥e.source | p.1 = p.2.val} (2 * d),
      ∀ a : e.source, supportPull {a.val} {p : X × ↥e.source | p.1 = p.2.val}
        (slice X a) (fun _ h ↦ h) (2 * d) w = (chartTrace e a.val a.property).symm 1 := by
  let F := {p : X × ↥e.source | p.1 = p.2.val}
  let U := {p : X × ↥e.source | p.1 ∈ e.source}
  have hF : IsClosed F := isClosed_eq continuous_fst (continuous_subtype_val.comp continuous_snd)
  have hU : IsOpen U := e.open_source.preimage continuous_fst
  have hFU : F ⊆ U := by
    intro p hp
    change p.1 ∈ e.source
    rw [show p.1 = p.2.val from hp]
    exact p.2.property
  let G := (Subtype.val : U → X × ↥e.source) ⁻¹' F
  let k : C(U, Fin d → ℂ) := ⟨fun p ↦ e p.val.1 - e p.val.2.val,
    (e.continuousOn.comp_continuous (continuous_fst.comp continuous_subtype_val)
      (fun p ↦ p.property)).sub
    (e.continuousOn.comp_continuous
      (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
      (fun p ↦ p.val.2.property))⟩
  have hk : ∀ p, k p ∈ ({0} : Set (Fin d → ℂ)) → p ∈ G :=
    fun p hp ↦ e.injOn p.property p.val.2.property (sub_eq_zero.mp hp)
  obtain ⟨w, hw⟩ := supportPull_open_surjective F U hF hU hFU (2 * d)
    (supportPull G {0} k hk (2 * d) ((originTrace d).symm 1))
  refine ⟨w, fun a ↦ ?_⟩
  let j : C(↥e.source, U) := ⟨fun y ↦ ⟨(y.val, a), y.property⟩, by fun_prop⟩
  have hj : ∀ y, j y ∈ G → y ∈ ({a} : Set e.source) := fun _ h ↦ Subtype.ext h
  have hkj : ∀ y, (k.comp j) y = 0 → y = a := fun y h ↦ hj y (hk _ h)
  let i := ContinuousMap.subtypeVal e.source
  have hi : ∀ y, i y = a.val → y = a := fun _ h ↦ Subtype.ext h
  apply pointPull_open_injective e.source e.open_source a.val a.property (2 * d)
  refine (LinearMap.congr_fun (supportPull_comp {a} {a.val} F i (slice X a) hi
    (fun _ h ↦ h) (2 * d)) w).trans ?_
  refine (LinearMap.congr_fun (supportPull_comp {a} G F j (ContinuousMap.subtypeVal U)
    hj (fun _ h ↦ h) (2 * d)).symm w).trans ?_
  rw [LinearMap.comp_apply, hw]
  refine (LinearMap.congr_fun (supportPull_comp {a} G {0} j k hj hk (2 * d))
    ((originTrace d).symm 1)).trans ?_
  refine Eq.trans ?_ (centeredChart_pull e a.val a.property a i (fun y ↦ y.property)
    hi (k.comp j) (fun _ ↦ rfl) hkj (2 * d) ((chartTrace e a.val a.property).symm 1)).symm
  exact congrArg (pointPull a 0 (k.comp j) hkj (2 * d))
    ((centeredChart e a.val a.property (2 * d)).apply_symm_apply ((originTrace d).symm 1)).symm

/-- Forgetting the support allows comparison by homotopy of the two slices. -/
theorem chartPoint_eq_of_joined {a b : e.source} (h : Joined a b) :
    forget X {a.val} (2 * d) ((chartTrace e a.val a.property).symm 1) =
      forget X {b.val} (2 * d) ((chartTrace e b.val b.property).symm 1) := by
  obtain ⟨w, hw⟩ := exists_graph_class e
  rw [← hw a, ← hw b, supportPull_forget, supportPull_forget,
    SingularHomotopy.cohomologyPullback_eq_of_homotopic (slices_homotopic (X := X) h)]

end SingularSupports

namespace GeometricHodge.Variety

open AlgebraicGeometry

variable (V : Variety)

/-- The absolute image of the intrinsic local unit at a complex point. -/
def absolutePoint (x : Scheme.ComplexPoints V.map) :=
  forget _ {x} (2 * V.dim) ((V.pointTraces x).symm 1)

theorem absolutePoint_eq_of_joined {x y : Scheme.ComplexPoints V.map} (h : Joined x y) :
    V.absolutePoint x = V.absolutePoint y := by
  refine ChartPaths.eq_of_joined (H := Fin V.dim → ℂ) V.absolutePoint ?_ h
  intro e he a b hab
  unfold absolutePoint
  rw [V.pointTraces_eq_chartTrace _ e a.property (IsManifold.subset_maximalAtlas he),
    V.pointTraces_eq_chartTrace _ e b.property (IsManifold.subset_maximalAtlas he)]
  exact chartPoint_eq_of_joined e hab

end GeometricHodge.Variety

end HodgeConjecture
