module

public import HodgeConjecture.Geometry.EtaleAnalyticCoordinates
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Analysis.Analytic.Uniqueness

/-! # Avoiding exceptional parameters on a monic irreducible hypersurface -/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.AnalyticConnected

open AlgebraicGeometry.Scheme.ComplexPoints Filter Topology Polynomial
open scoped ContDiff Classical

variable {ι : Type} [Fintype ι]

omit [Fintype ι] in
/-- A second equation which does not vanish identically on the hypersurface
can meet it only above a proper algebraic subset of the base. -/
theorem avoid_common {P Q : Polynomial (MvPolynomial ι ℂ)} (hm : P.Monic) (hp : Prime P)
    (hn : ¬ P ∣ Q) :
    ∃ D : MvPolynomial ι ℂ, D ≠ 0 ∧ ∀ x t, polyFun P (x,t) = 0 →
      polyFun Q (x,t) = 0 → MvPolynomial.eval x D = 0 := by
  let _ := AdjoinRoot.isDomain_of_prime hp
  let _ := AdjoinRoot.isIntegral_of_monic hm
  let I := Ideal.span {AdjoinRoot.mk P Q}
  have hI : I ≠ ⊥ := by
    intro e
    exact hn (AdjoinRoot.mk_eq_zero.mp (Ideal.span_singleton_eq_bot.mp e))
  have hu : I.under (MvPolynomial ι ℂ) ≠ ⊥ := mt Ideal.eq_bot_of_under_eq_bot hI
  obtain ⟨D, hD, hne⟩ := (I.under (MvPolynomial ι ℂ)).ne_bot_iff.mp hu
  refine ⟨D, hne, fun x t ht hq ↦ ?_⟩
  simp only [polyFun, Polynomial.eval_map] at ht hq
  have hm' : AdjoinRoot.of P D ∈ I := hD
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hm'
  have h := congrArg (AdjoinRoot.lift (MvPolynomial.eval x) t ht) ha
  simpa only [AdjoinRoot.lift_of, map_mul, AdjoinRoot.lift_mk, hq, zero_mul] using h

/-- No nonzero complex polynomial vanishes on a neighborhood. -/
theorem eval_near {D : MvPolynomial ι ℂ} (h : D ≠ 0) (x : ι → ℂ) :
    ∃ᶠ y in 𝓝 x, MvPolynomial.eval y D ≠ 0 := by
  intro hn
  have he : (fun y ↦ MvPolynomial.eval y D) =ᶠ[𝓝 x] (fun _ ↦ (0 : ℂ)) := by
    simpa only [Filter.EventuallyEq, not_not] using hn
  have hall := (AnalyticOnNhd.eval_mvPolynomial D).eq_of_eventuallyEq
    (analyticOnNhd_const) he
  exact h (MvPolynomial.funext fun y ↦ by simpa using congrFun hall y)

end HodgeConjecture.AnalyticConnected
