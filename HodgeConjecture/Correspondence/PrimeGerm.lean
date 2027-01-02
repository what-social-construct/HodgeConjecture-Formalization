/-
The point-closure calculation adapts HodgeConjecture.Cycles.IdealStalk
at cd3501fdf1a100e59eb57b2bb77d32f954801288, from AxiomMath/Stacks at
f8e70c5dd04bfabcb423d5e325461f527c85a5d6. Apache-2.0. See
third_party/axiom-stacks/LICENSE and README.md.
-/
module

public import HodgeConjecture.Cycles.DimensionFunction
public import Mathlib.RingTheory.Length

@[expose] public section

/-!
# Local coefficients of integral supports

At a generic point of the same degree the ideal of a reduced integral
support gives a quotient of length one on that support and zero elsewhere.
This calculation uses any affine neighbourhood of the point.
-/

set_option autoImplicit false

namespace HodgeConjecture.SchemeCycles

open AlgebraicGeometry CategoryTheory TopologicalSpace

noncomputable section

universe u

variable {X : Scheme.{u}}

/-- Extend the ideal of an integral support to the local ring on an affine chart. -/
def primeGerm (I : IntegralClosedSubscheme X) (x : X) (U : X.affineOpens) (h : x ∈ U.1) :
    Ideal (X.presheaf.stalk x) :=
  (I.val.ideal U).map (X.presheaf.germ U.1 x h).hom

private theorem primeGerm_affine (x : X) (U : X.affineOpens) (hx : x ∈ U.1) :
    (pointSupport X x).val.ideal U = (U.2.primeIdealOf ⟨x, hx⟩).asIdeal := by
  have hU : IsAffineOpen U.1 := U.2
  let : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  have hsingle : hU.fromSpec.base ⁻¹' ({x} : Set X) = {hU.primeIdealOf ⟨x, hx⟩} := by
    ext z
    exact ⟨fun hz ↦ hU.fromSpec.isOpenEmbedding.injective
        (by rw [hU.fromSpec_primeIdealOf]; exact hz),
      by rintro rfl; exact hU.fromSpec_primeIdealOf ⟨x, hx⟩⟩
  have hcl : hU.fromSpec.base ⁻¹' closure ({x} : Set X) =
      closure {hU.primeIdealOf ⟨x, hx⟩} := by
    rewrite [hU.fromSpec.isOpenEmbedding.isOpenMap.preimage_closure_eq_closure_preimage
      hU.fromSpec.continuous, hsingle]
    rfl
  rw [pointSupport_val, Scheme.IdealSheafData.vanishingIdeal_ideal]
  exact (congrArg PrimeSpectrum.vanishingIdeal hcl).trans
    (by rw [PrimeSpectrum.vanishingIdeal_closure, PrimeSpectrum.vanishingIdeal_singleton])

/-- The reduced closure of a point cuts out its residue field at that point. -/
theorem primeGerm_self (x : X) (U : X.affineOpens) (h : x ∈ U.1) :
    primeGerm (pointSupport X x) x U h = IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
  rw [primeGerm, primeGerm_affine x U h]
  let : Algebra Γ(X, U.1) (X.presheaf.stalk x) := (X.presheaf.germ U.1 x h).hom.toAlgebra
  let : IsLocalization.AtPrime (X.presheaf.stalk x)
      (U.2.primeIdealOf ⟨x, h⟩).asIdeal := U.2.isLocalization_stalk ⟨x, h⟩
  exact IsLocalization.AtPrime.map_eq_maximalIdeal _ (X.presheaf.stalk x)

/-- A section of the ideal becomes a unit away from its support. -/
theorem primeGerm_eq_top (I : IntegralClosedSubscheme X) (x : X) (U : X.affineOpens)
    (h : x ∈ U.1) (outside : x ∉ I.val.support) :
    primeGerm I x U h = ⊤ := by
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := U) h, X.mem_zeroLocus_iff] at outside
  push Not at outside
  obtain ⟨f, hf, hu⟩ := outside
  exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hf) ((X.mem_basicOpen f x h).mp hu)

open scoped Classical in
/-- Equal dimension excludes a proper specialization between the two generic points. -/
theorem primeGerm_eq (δ : DimensionFunction X) (I Z : IntegralClosedSubscheme X)
    (same : supportDegree δ I = supportDegree δ Z) (U : X.affineOpens)
    (h : ambientGenericPoint Z ∈ U.1) :
    primeGerm I (ambientGenericPoint Z) U h =
      if Z = I then IsLocalRing.maximalIdeal (X.presheaf.stalk (ambientGenericPoint Z)) else ⊤ := by
  split
  · subst I
    simpa only [pointSupport_ambientGenericPoint] using primeGerm_self (ambientGenericPoint Z) U h
  · rename_i hne
    apply primeGerm_eq_top
    intro hm
    have hle : ambientGenericPoint Z ≤ ambientGenericPoint I :=
      Scheme.le_iff_specializes.mpr ((ambientGenericPoint_isGenericPoint I).specializes hm)
    have hge : ambientGenericPoint I ≤ ambientGenericPoint Z := by
      by_contra hn
      exact (δ.strictMono (lt_iff_le_not_ge.mpr ⟨hle, hn⟩)).ne same.symm
    have he := ((Scheme.le_iff_specializes.mp hge).antisymm (Scheme.le_iff_specializes.mp hle)).eq
    exact hne (by simpa only [pointSupport_ambientGenericPoint] using congrArg (pointSupport X) he)

open scoped Classical in
/-- The local quotient length is exactly the coefficient of the integral cycle. -/
theorem primeGerm_length (δ : DimensionFunction X) (I Z : IntegralClosedSubscheme X)
    (same : supportDegree δ I = supportDegree δ Z) (U : X.affineOpens)
    (h : ambientGenericPoint Z ∈ U.1) :
    Module.length (X.presheaf.stalk (ambientGenericPoint Z))
      ((X.presheaf.stalk (ambientGenericPoint Z)) ⧸ primeGerm I (ambientGenericPoint Z) U h) =
      if Z = I then 1 else 0 := by
  rw [primeGerm_eq δ I Z same U h]
  by_cases he : Z = I
  · rw [ite_eq_left he, ite_eq_left he, Module.length_eq_one_iff,
      isSimpleModule_iff_isCoatom, ← Ideal.isMaximal_def]
    infer_instance
  · rw [ite_eq_right he, ite_eq_right he]
    exact Module.length_eq_zero_iff.mpr (Submodule.Quotient.subsingleton_iff.mpr rfl)

end

end HodgeConjecture.SchemeCycles
