module

public import HodgeConjecture.Realization.Betti.ChartDerivative
public import HodgeConjecture.Realization.Betti.PuncturedPullback

/-!
# Holomorphic changes of chart preserve the local comparison

Intersect the domain of the centered transition with a ball small
enough for the derivative homotopy. Pull back by the two coordinates
there. Their punctured restrictions are homotopic. Injectivity of
excision gives equality of the original comparison maps.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.ChartOrientation

open SingularSupports IsManifold
open scoped Manifold ContDiff

variable {d : ℕ} {X : Type} [TopologicalSpace X] [T1Space X]
  (e e' : OpenPartialHomeomorph X (Fin d → ℂ)) (x : X)
  (hx : x ∈ e.source) (hx' : x ∈ e'.source)

/-- Only invertibility of the complex derivative at the center is needed. -/
theorem centeredChart_eq_of_derivative
    (A : (Fin d → ℂ) ≃L[ℂ] (Fin d → ℂ))
    (hA : HasFDerivAt (transition e e' x) A.toContinuousLinearMap 0) :
    centeredChart e x hx (2 * d) = centeredChart e' x hx' (2 * d) := by
  obtain ⟨r, hr, ht⟩ := DerivativeHomotopy.exists_radius
    (transition e e' x) A (transition_zero e e' x hx) hA
  let U := domain e e' x ∩ Metric.ball 0 r
  have ho : IsOpen U := (domain_open e e' x).inter Metric.isOpen_ball
  have h0 : 0 ∈ U := ⟨mem_domain e e' x hx hx', Metric.mem_ball_self hr⟩
  let z : U := ⟨0, h0⟩
  let i := ContinuousMap.subtypeVal U
  have hi : ∀ w, i w = 0 → w = z := fun _ h ↦ Subtype.ext h
  have htarget (w : U) : i w + e x ∈ e.target := w.property.1.1
  let g : C(U, X) := ⟨fun w ↦ e.symm (i w + e x),
    e.continuousOn_symm.comp_continuous (i.continuous.add continuous_const) htarget⟩
  have hg (w : U) : g w ∈ e.source := e.map_target (htarget w)
  have hg' (w : U) : g w ∈ e'.source := w.property.1.2
  have hcoord (w : U) : i w = e (g w) - e x := by
    change i w = e (e.symm (i w + e x)) - e x
    rw [e.right_inv (htarget w), add_sub_cancel_right]
  have hpoint (w : U) (hw : g w = x) : w = z :=
    hi w (by rw [hcoord, hw, sub_self])
  let k : C(U, Fin d → ℂ) := ⟨fun w ↦ e' (g w) - e' x,
    (e'.continuousOn.comp_continuous g.continuous hg').sub continuous_const⟩
  have hk (w : U) (hw : k w = 0) : w = z :=
    hpoint w (e'.injOn (hg' w) hx' (sub_eq_zero.mp hw))
  have hh := DerivativeHomotopy.homotopic z k i hk hi A
    (fun t w hw ↦ ht t (i w) w.property.2 (fun he ↦ hw (hi w he)))
  have hp := pointPull_eq_of_punctured_homotopy z k i hk hi hh
  apply LinearEquiv.ext
  intro u
  apply pointPull_open_injective U ho 0 h0 (2 * d)
  exact (centeredChart_pull e x hx z g hg hpoint i hcoord hi _ u).symm.trans
    ((centeredChart_pull e' x hx' z g hg' hpoint k (fun _ ↦ rfl) hk _ u).trans
      (LinearMap.congr_fun hp _))

/-- The centered comparison is independent of the analytic chart,
including for dimension zero. -/
theorem centeredChart_eq [ChartedSpace (Fin d → ℂ) X]
    (he : e ∈ maximalAtlas 𝓘(ℂ, Fin d → ℂ) ω X)
    (he' : e' ∈ maximalAtlas 𝓘(ℂ, Fin d → ℂ) ω X) :
    centeredChart e x hx (2 * d) = centeredChart e' x hx' (2 * d) := by
  obtain ⟨A, hA⟩ := transition_derivative e e' x he he' hx hx'
  exact centeredChart_eq_of_derivative e e' x hx hx' A hA

end HodgeConjecture.ChartOrientation
