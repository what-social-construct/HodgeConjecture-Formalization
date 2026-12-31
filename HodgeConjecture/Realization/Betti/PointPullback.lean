module

public import HodgeConjecture.Realization.Betti.PointBoundary

/-!
# Pullback of point-supported classes in coordinates

The chart equivalence is compatible with the pullback of singular pairs.
For maps landing in the chart, one may compute the pullback in centered
coordinates without changing the class on the source.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.SingularSupports

open CategoryTheory HomologicalComplex SingularSupportsPullback

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Pull back along a map that sends the punctured source into the punctured target. -/
def pointPull (x : X) (y : Y) (g : C(X, Y)) (h : ∀ z, g z = y → z = x) (m : ℕ) :
    Supported Y {y} m →ₗ[ℚ] Supported X {x} m :=
  pullback (TopCat.ofHom g) (F := {x}) (G := {y}) (fun z hz ↦ h z hz) m

theorem pointPull_congr (x : X) (y : Y) {g k : C(X, Y)}
    (he : ∀ z, g z = k z) (hg : ∀ z, g z = y → z = x) (hk : ∀ z, k z = y → z = x)
    (m : ℕ) : pointPull x y g hg m = pointPull x y k hk m := by
  have : g = k := ContinuousMap.ext he
  subst k
  rfl

theorem pointPull_comp (x : X) (y : Y) (z : Z) (g : C(X, Y)) (f : C(Y, Z))
    (hg : ∀ w, g w = y → w = x) (hf : ∀ w, f w = z → w = y) (m : ℕ) :
    (pointPull x y g hg m).comp (pointPull y z f hf m) =
      pointPull x z (f.comp g) (fun w h ↦ hg w (hf _ h)) m := by
  unfold pointPull pullback
  rw [← ModuleCat.hom_comp, ← homologyMap_comp]
  congr 2

/-- The forward excision map is restriction by the open inclusion. -/
theorem pointPull_open [T1Space X] (U : Set X) (hU : IsOpen U)
    (x : X) (hx : x ∈ U) (m : ℕ) :
    pointPull (⟨x, hx⟩ : U) x (ContinuousMap.subtypeVal U)
        (fun _ h ↦ Subtype.ext h) m = (openPointEquiv U hU x hx m).toLinearMap := by
  have trans {A B C : ModuleCat ℚ} (i : A ≃ₗ[ℚ] B) (j : B ≃ₗ[ℚ] C) :
      (i.trans j).toLinearMap = j.toLinearMap.comp i.toLinearMap := rfl
  unfold openPointEquiv pointPull pullback
  dsimp only
  rw [trans, equalityEquiv_toLinearMap, Iso.toLinearMap_toLinearEquiv,
    Iso.trans_hom, RelativeExcision.excisionIso_hom, homologyMapIso_hom, extension,
    ← ModuleCat.hom_comp, ← homologyMap_comp, ← homologyMap_comp]
  congr 2

theorem pointPull_open_injective [T1Space X] (U : Set X) (hU : IsOpen U)
    (x : X) (hx : x ∈ U) (m : ℕ) :
    Function.Injective (pointPull (⟨x, hx⟩ : U) x (ContinuousMap.subtypeVal U)
      (fun _ h ↦ Subtype.ext h) m) := by
  rw [pointPull_open U hU x hx m]
  exact (openPointEquiv U hU x hx m).injective

/-- Forward pullback undoes transport by the homeomorphism. -/
theorem pointPull_homeo (e : X ≃ₜ Y) (x : X) (m : ℕ) :
    pointPull x (e x) ⟨e, e.continuous⟩ (fun _ h ↦ e.injective h) m =
      (homeoPointEquiv e x m).symm.toLinearMap := rfl

private theorem pullThroughOpen [T1Space X] (U : Set X) (hU : IsOpen U)
    (x : X) (hx : x ∈ U) (z : Z) (g : C(Z, U)) (h : ∀ w, g w = ⟨x, hx⟩ → w = z)
    (m : ℕ) (u : Supported X {x} m) :
    pointPull z x ((ContinuousMap.subtypeVal U).comp g)
        (fun w hw ↦ h w (Subtype.ext hw)) m u =
      pointPull z ⟨x, hx⟩ g h m (openPointEquiv U hU x hx m u) := by
  have hc := pointPull_comp z (⟨x, hx⟩ : U) x g (ContinuousMap.subtypeVal U) h
    (fun _ hw ↦ Subtype.ext hw) m
  rw [pointPull_open U hU x hx m] at hc
  exact LinearMap.congr_fun hc.symm u

private theorem pullThroughHomeo (e : X ≃ₜ Y) (x : X) (y : Y) (hy : e x = y)
    (z : Z) (g : C(Z, X)) (h : ∀ w, g w = x → w = z)
    (k : C(Z, Y)) (hk : ∀ w, k w = e (g w)) (h' : ∀ w, k w = y → w = z)
    (m : ℕ) (u : Supported X {x} m) :
    pointPull z x g h m u =
      pointPull z y k h' m (equalityEquiv Y (congrArg (fun a ↦ {a}) hy) m
        (homeoPointEquiv e x m u)) := by
  subst y
  let f : C(X, Y) := ⟨e, e.continuous⟩
  have hf : ∀ w, f w = e x → w = x := fun _ hw ↦ e.injective hw
  rw [pointPull_congr z (e x) (k := f.comp g) hk h' (fun w hw ↦ h w (hf _ hw)),
    ← pointPull_comp z x (e x) g f h hf, LinearMap.comp_apply, pointPull_homeo]
  exact congrArg (pointPull z x g h m) ((homeoPointEquiv e x m).symm_apply_apply u).symm

/-- Pulling back a point-supported class through the chart domain agrees with
pulling back its centered chart image along the coordinate map. -/
theorem centeredChart_pull [T1Space X] {d : ℕ}
    (e : OpenPartialHomeomorph X (Fin d → ℂ)) (x : X) (hx : x ∈ e.source)
    (z : Z) (g : C(Z, X)) (hg : ∀ w, g w ∈ e.source) (h : ∀ w, g w = x → w = z)
    (k : C(Z, Fin d → ℂ)) (hk : ∀ w, k w = e (g w) - e x)
    (h' : ∀ w, k w = 0 → w = z) (m : ℕ) (u : Supported X {x} m) :
    pointPull z x g h m u = pointPull z 0 k h' m (centeredChart e x hx m u) := by
  let a : C(Z, e.source) := ⟨fun w ↦ ⟨g w, hg w⟩, g.continuous.subtype_mk hg⟩
  have ha : ∀ w, a w = ⟨x, hx⟩ → w = z := fun w hw ↦ h w (congrArg Subtype.val hw)
  let t := e.toHomeomorphSourceTarget
  let b : C(Z, e.target) := ⟨fun w ↦ t (a w), t.continuous.comp a.continuous⟩
  have hb : ∀ w, b w = t ⟨x, hx⟩ → w = z := fun w hw ↦ ha w (t.injective hw)
  let l := (ContinuousMap.subtypeVal e.target).comp b
  have hl : ∀ w, l w = e x → w = z := fun w hw ↦ hb w (Subtype.ext hw)
  refine (pullThroughOpen e.source e.open_source x hx z a ha m u).trans ?_
  refine (pullThroughHomeo t ⟨x, hx⟩ _ rfl z a ha b (fun _ ↦ rfl) hb m _).trans ?_
  have htarget := pullThroughOpen e.target e.open_target (e x) (e.map_source hx)
    z b hb m (chartEquiv e x hx m u)
  refine Eq.trans ?_ (htarget.symm.trans ?_)
  · exact congrArg (pointPull z (t ⟨x, hx⟩) b hb m)
      ((openPointEquiv e.target e.open_target (e x) (e.map_source hx) m).apply_symm_apply
        (homeoPointEquiv t ⟨x, hx⟩ m (openPointEquiv e.source e.open_source x hx m u))).symm
  exact pullThroughHomeo (Homeomorph.addRight (-e x)) (e x) 0 (by simp) z l hl k
    (fun w ↦ (hk w).trans (sub_eq_add_neg _ _)) h' m (chartEquiv e x hx m u)

end HodgeConjecture.SingularSupports
