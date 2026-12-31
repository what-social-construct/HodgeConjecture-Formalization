module

public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
public import Mathlib.Analysis.Complex.Basic

/-!
# Centered analytic transitions

In the complex model the source of a coordinate change is open.
Its derivative within that source is the ordinary complex derivative.
Translations center both coordinates at the origin.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace HodgeConjecture.ChartOrientation

open scoped Manifold ContDiff Topology
open IsManifold

variable {d : ℕ} {X : Type} [TopologicalSpace X]
  (e e' : OpenPartialHomeomorph X (Fin d → ℂ)) (x : X)

def transition (v : Fin d → ℂ) : Fin d → ℂ :=
  e' (e.symm (v + e x)) - e' x

theorem transition_zero (hx : x ∈ e.source) : transition e e' x 0 = 0 := by
  rw [transition, zero_add, e.left_inv hx, sub_self]

def domain : Set (Fin d → ℂ) :=
  (fun v ↦ v + e x) ⁻¹' (e.symm.trans e').source

theorem domain_open : IsOpen (domain e e' x) :=
  (e.symm.trans e').open_source.preimage (continuous_id.add continuous_const)

theorem mem_domain (hx : x ∈ e.source) (hx' : x ∈ e'.source) :
    0 ∈ domain e e' x := by
  change (0 : Fin d → ℂ) + e x ∈ (e.symm.trans e').source
  rw [zero_add, OpenPartialHomeomorph.trans_source]
  exact ⟨e.map_source hx, show e.symm (e x) ∈ e'.source by rwa [e.left_inv hx]⟩

variable [ChartedSpace (Fin d → ℂ) X]

/-- Invertibility at the common center of two charts in the maximal analytic atlas. -/
theorem transition_derivative
    (he : e ∈ maximalAtlas 𝓘(ℂ, Fin d → ℂ) ω X)
    (he' : e' ∈ maximalAtlas 𝓘(ℂ, Fin d → ℂ) ω X)
    (hx : x ∈ e.source) (hx' : x ∈ e'.source) :
    ∃ A : (Fin d → ℂ) ≃L[ℂ] (Fin d → ℂ),
      HasFDerivAt (transition e e' x) A.toContinuousLinearMap 0 := by
  let I := 𝓘(ℂ, Fin d → ℂ)
  have hs : e x ∈ (e.symm.trans e').source := by
    exact ⟨e.map_source hx, show e.symm (e x) ∈ e'.source by rwa [e.left_inv hx]⟩
  have heq : (I.extendCoordChange e e').source = (e.symm.trans e').source := by
    rw [I.extendCoordChange_source]
    exact Set.image_id _
  have hi := I.isInvertible_fderivWithin_extendCoordChange (by simp : ω ≠ 0)
    he he' (x := e x) (heq.symm ▸ hs)
  obtain ⟨A, ha⟩ := hi
  have hc := I.contDiffOn_extendCoordChange he he'
  rw [heq] at hc ha
  rw [fderivWithin_of_isOpen (e.symm.trans e').open_source hs] at ha
  have hd : HasFDerivAt (I.extendCoordChange e e') A.toContinuousLinearMap (e x) := by
    rw [ha]
    exact ((hc.contDiffAt ((e.symm.trans e').open_source.mem_nhds hs)).differentiableAt
      (by simp)).hasFDerivAt
  have ht : HasFDerivAt (I.extendCoordChange e e') A.toContinuousLinearMap
      ((fun v ↦ v + e x) 0) := by simpa using hd
  have add := (hasFDerivAt_id (𝕜 := ℂ) (0 : Fin d → ℂ)).add_const (e x)
  exact ⟨A, (ht.comp (0 : Fin d → ℂ) add).sub_const (e' x)⟩

end HodgeConjecture.ChartOrientation
