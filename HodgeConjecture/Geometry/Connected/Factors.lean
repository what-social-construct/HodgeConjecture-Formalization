module

public import HodgeConjecture.Geometry.Connected.PrimeFactor
public import HodgeConjecture.Geometry.Connected.RootTest

/-! # The monic factor through a given simple root -/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.AnalyticConnected

open AlgebraicGeometry.Scheme.ComplexPoints Filter Topology Polynomial
open scoped ContDiff Classical

variable {ι : Type} [Fintype ι]

/-- A complex point of a monic equation lies on a monic prime factor. -/
theorem monic_prime_factor {R : Type} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    (P : R[X]) (hP : P.Monic) (φ : R[X] →+* ℂ) (h : φ P = 0) :
    ∃ U V : R[X], U.Monic ∧ Prime U ∧ P = U * V ∧ φ U = 0 := by
  have : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime _
  obtain ⟨p,hp,hmem,hpd⟩ := GeometricHodge.prime_factor_mem
    (RingHom.ker φ) P hP.ne_zero (RingHom.mem_ker.mpr h)
  obtain ⟨u,hu⟩ := hP.isUnit_leadingCoeff_of_dvd hpd
  obtain ⟨v,hv⟩ := hpd
  refine ⟨p * C (↑u⁻¹ : R), C (↑u : R) * v, ?_, ?_, ?_, ?_⟩
  · rw [Monic.def, leadingCoeff_mul, leadingCoeff_C, ← hu, Units.mul_inv]
  · exact (prime_mul_isUnit (isUnit_C.mpr (u⁻¹).isUnit)).mpr hp
  · rw [hv, mul_assoc, ← mul_assoc (C _), ← C_mul, Units.inv_mul, C_1, one_mul]
  · rw [map_mul, RingHom.mem_ker.mp hmem, zero_mul]

end HodgeConjecture.AnalyticConnected
