module

public import HodgeConjecture.Cycles.LocalOrder

/-!
# Local order of a ratio relating two ideals

If yI = aJ then the exact sequences for yI and aJ have the same
middle quotient. The order of a/y is the difference of the colengths
of I and J. This calculation works for nonprincipal ideals.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace HodgeConjecture.SchemeCycles

open scoped Pointwise

universe u v

variable (R : Type u) [CommRing R] [IsDomain R]

/-- Multiplication by a nonzero element adds its principal quotient
length to the colength of the ideal. -/
theorem length_quotient_principal_mul (r : R) (hr : r ≠ 0) (I : Ideal R) :
    Module.length R (R ⧸ (Ideal.span {r} * I)) =
      Module.length R (R ⧸ I) + Module.length R (R ⧸ Ideal.span {r}) := by
  have h : Ideal.span {r} * I = r • I := Submodule.ideal_span_singleton_smul r I
  rw [h]
  exact Module.length_eq_add_of_exact (Ideal.mulQuot r I) (Ideal.quotOfMul r I)
    (Ideal.mulQuot_injective I (mem_nonZeroDivisors_of_ne_zero hr))
    (Ideal.quotOfMul_surjective I) (Ideal.exact_mulQuot_quotOfMul I)

variable [IsNoetherianRing R] [Ring.KrullDimLE 1 R]
  {K : Type v} [Field K] [Algebra R K] [IsFractionRing R K]

/-- A fractional equality of ideals computes the actual signed order. -/
theorem localOrder_ideal_ratio (I J : Ideal R) (f : Kˣ) (a y : R)
    (ha : a ≠ 0) (hy : y ≠ 0) (hf : (f : K) = algebraMap R K a / algebraMap R K y)
    (h : Ideal.span {y} * I = Ideal.span {a} * J)
    (hi : Module.length R (R ⧸ I) ≠ ⊤) (hj : Module.length R (R ⧸ J) ≠ ⊤) :
    localOrder R f =
      ((Module.length R (R ⧸ I)).toNat : ℤ) - ((Module.length R (R ⧸ J)).toNat : ℤ) := by
  have hu : f = Units.mk0 (algebraMap R K a)
      (by simpa only [map_zero] using (IsFractionRing.injective R K).ne ha) /
    Units.mk0 (algebraMap R K y)
      (by simpa only [map_zero] using (IsFractionRing.injective R K).ne hy) := by
    apply Units.ext
    simpa only [Units.val_div_eq_div_val, Units.val_mk0] using hf
  have he := length_quotient_principal_mul R y hy I
  rw [h, length_quotient_principal_mul R a ha J] at he
  have hn := congrArg ENat.toNat he
  rw [ENat.toNat_add hj (principalQuotient_length_ne_top R a ha),
    ENat.toNat_add hi (principalQuotient_length_ne_top R y hy)] at hn
  rw [hu, localOrder_fraction R a y ha hy]
  omega

end HodgeConjecture.SchemeCycles
