module

public import HodgeConjecture.Geometry.Connected.Avoidance
public import HodgeConjecture.Geometry.Connected.RootTest
public import HodgeConjecture.Geometry.Connected.SelectionPolynomial

/-!
# Analytic constancy on the simple locus of an irreducible equation

A selected branch forces the polynomial detecting the selection to be
divisible by the defining equation. This is incompatible with an omitted
branch. Both tests can be made outside any exceptional hypersurface by
the implicit function theorem.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.AnalyticConnected

open AlgebraicGeometry.Scheme.ComplexPoints Filter Topology Polynomial
open scoped ContDiff Classical

variable {ι : Type} [Fintype ι]

variable {P Q : Polynomial (MvPolynomial ι ℂ)} {A : Set ((ι → ℂ) × ℂ)}

omit [Fintype ι] in
theorem polyFun_zero_of_dvd {x : ι → ℂ} {t : ℂ} (h : P ∣ Q) (hx : polyFun P (x,t) = 0) :
    polyFun Q (x,t) = 0 := by
  obtain ⟨B,rfl⟩ := h
  simp only [polyFun, Polynomial.map_mul, Polynomial.eval_mul] at hx ⊢
  rw [hx, zero_mul]

private theorem sample {x : ι → ℂ} {t : ℂ}
    (h : polyFun P (x,t) = 0)
    (hs : polyFun (Polynomial.derivative P) (x,t) ≠ 0 ∧ StableAt P A x t)
    {D : MvPolynomial ι ℂ} (hD : D ≠ 0) :
    ∃ y u, MvPolynomial.eval y D ≠ 0 ∧ polyFun P (y,u) = 0 ∧ ((y,u) ∈ A ↔ (x,t) ∈ A) := by
  obtain ⟨O, hO, ho, hx⟩ := mem_nhds_iff.mp hs.2
  obtain ⟨W, _, ψ, hw, hxw, _, _, _, he, _⟩ :=
    exists_analyticImplicitFunction (contDiff_polyFun P) h
      (by rw [deriv_polyFun]; exact hs.1) ho hx
  obtain ⟨y,hy,hy'⟩ := ((eval_near hD x).and_eventually (hw.eventually_mem hxw)).exists
  have hψ := he y hy'
  exact ⟨y, ψ y, hy, hψ.2.1, hO hψ.2.2.1 hψ.2.1⟩

theorem rootTest (ι : Type) [Fintype ι] : RootTest ι := by
  intro P Q A hm hp hs x t y u hx hq hy hr
  have hn : ¬ P ∣ Q := fun h ↦ hq (polyFun_zero_of_dvd h hx)
  obtain ⟨D,hD,havoid⟩ := avoid_common hm hp hn
  obtain ⟨B,hB⟩ := selected_polynomial hm A D (fun z hz v hv ↦
    hs z v hv (fun h ↦ hz (havoid z v hv h)))
  have det (z v) (hz : MvPolynomial.eval z D ≠ 0) (hv : polyFun P (z,v) = 0) :
      polyFun B (z,v) = 0 ↔ (z,v) ∈ A := by
    rw [hB, mul_eq_zero, or_iff_right (pow_ne_zero _ hz), selected_eq_zero_iff hm A hv]
  have equiv (z v) (hz : polyFun P (z,v) = 0) (hv : polyFun Q (z,v) ≠ 0) :
      (z,v) ∈ A ↔ P ∣ B := by
    constructor
    · intro h
      by_contra hd
      obtain ⟨E,hE,he⟩ := avoid_common hm hp hd
      obtain ⟨w,a,ha,hw,hm'⟩ := sample hz (hs z v hz hv) (mul_ne_zero hD hE)
      rw [map_mul] at ha
      exact (right_ne_zero_of_mul ha) (he w a hw
        ((det w a (left_ne_zero_of_mul ha) hw).mpr (hm'.mpr h)))
    · intro hd
      obtain ⟨w,a,ha,hw,hm'⟩ := sample hz (hs z v hz hv) hD
      exact hm'.mp ((det w a ha hw).mp (polyFun_zero_of_dvd hd hw))
  exact (equiv x t hx hq).trans (equiv y u hy hr).symm

end HodgeConjecture.AnalyticConnected
