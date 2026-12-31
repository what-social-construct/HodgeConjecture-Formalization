module

public import HodgeConjecture.Geometry.Connected.Factors
public import HodgeConjecture.Geometry.Connected.StandardPoints

/-!
# Zariski constancy on a standard étale chart

At a simple root choose the monic prime factor through that point.
Inverting the complementary factor cuts out a neighborhood on which
every point lies on the chosen factor. The root test compares all of them.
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

omit [Fintype ι] in
private theorem value_mul (u v : Polynomial (MvPolynomial ι ℂ)) (z : (ι → ℂ) × ℂ) :
    polyFun (u * v) z = polyFun u z * polyFun v z := by
  simp only [polyFun, Polynomial.map_mul, Polynomial.eval_mul]

/-- Clopen tests are constant on the principal open of the complementary factor. -/
theorem standard_local (h : RootTest ι)
    (S : Type) [CommRing S] [Algebra (MvPolynomial ι ℂ) S]
    (L : StandardEtalePresentation (MvPolynomial ι ℂ) S) : ZariskiLocal ι S := by
  intro A hA ρ hρ
  obtain ⟨B,hB,hBA⟩ := standard_choice L A hA
  let φ : Polynomial (MvPolynomial ι ℂ) →+* ℂ := ρ.comp (Polynomial.aeval L.x).toRingHom
  have hφ : φ L.f = 0 := by
    change ρ (aeval L.x L.f) = 0
    rw [L.hasMap.1, map_zero]
  obtain ⟨u,v,hm,hp,he,hu⟩ := monic_prime_factor L.f L.monic_f φ hφ
  change ρ (aeval L.x u) = 0 at hu
  have hv : ρ (aeval L.x v) ≠ 0 := by
    intro hv
    apply (L.hasMap.isUnit_derivative_f.map ρ).ne_zero
    rw [he, derivative_mul, map_add, map_mul, map_mul, map_add, map_mul, map_mul,
      hu, hv, mul_zero, zero_mul, add_zero]
  let Q := v * (L.g * Polynomial.derivative L.f)
  have stable (x t) (hx : polyFun u (x,t) = 0) (hq : polyFun Q (x,t) ≠ 0) :
      polyFun (Polynomial.derivative u) (x,t) ≠ 0 ∧ StableAt u B x t := by
    simp only [Q, value_mul] at hq
    have hgd := right_ne_zero_of_mul hq
    constructor
    · intro hd
      apply right_ne_zero_of_mul hgd
      rw [he, derivative_mul]
      simp only [polyFun, Polynomial.map_add, Polynomial.eval_add, Polynomial.map_mul,
        Polynomial.eval_mul] at hx hd ⊢
      rw [hx, hd, zero_mul, zero_mul, add_zero]
    · have hz : polyFun L.f (x,t) = 0 := by rw [he, value_mul, hx, zero_mul]
      filter_upwards [hB x t hz (left_ne_zero_of_mul hgd)] with z hz' hz''
      apply hz'
      rw [he, value_mul, hz'', zero_mul]
  have good (τ : S →+* ℂ) (hτ : OverBase ι τ) (ht : τ (aeval L.x v) ≠ 0) :
      let z := ((fun i ↦ τ (algebraMap (MvPolynomial ι ℂ) S (MvPolynomial.X i))), τ L.x)
      polyFun u z = 0 ∧ polyFun Q z ≠ 0 := by
    dsimp only
    rw [← eval_presentation L τ hτ, ← eval_presentation L τ hτ]
    constructor
    · have hf := congrArg τ L.hasMap.1
      rw [he, map_mul, map_mul, map_zero] at hf
      exact (mul_eq_zero.mp hf).resolve_right ht
    · simp only [Q, map_mul]
      exact mul_ne_zero ht (mul_ne_zero (L.hasMap.2.map τ).ne_zero
        (L.hasMap.isUnit_derivative_f.map τ).ne_zero)
  refine ⟨aeval L.x v, hv, ?_⟩
  intro σ hσ hs
  obtain ⟨hsu,hsq⟩ := good σ hσ hs
  obtain ⟨hru,hrq⟩ := good ρ hρ hv
  exact (hBA σ hσ).symm.trans ((h u Q B hm hp stable _ _ _ _ hsu hsq hru hrq).trans (hBA ρ hρ))

end HodgeConjecture.AnalyticConnected
