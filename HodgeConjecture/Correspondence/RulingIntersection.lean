module

public import HodgeConjecture.Correspondence.RulingEquations
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Ring.NonZeroDivisors
public import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Ring

/-!
# Exactness for the two ruling equations

The one-equation resolution for y stays exact on x = 0. The
two-equation Koszul complex resolves the coordinate ring of the
cover on this chart. No invertibility of the branch equation is used.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace HodgeConjecture.Incidence.RulingEquations

universe u

variable {R : Type u} [CommRing R] (f : R)

private theorem exact_of_ker {A B : Type u} [CommRing A] [CommRing B]
    (r : A) (q : A →+* B) (h : RingHom.ker q = Ideal.span {r}) :
    Function.Exact (LinearMap.mulRight A r) q := by
  intro z
  rw [← RingHom.mem_ker, h, Ideal.mem_span_singleton']
  rfl

/-- The divisor y = 0 on the surface chart. -/
theorem right_resolution :
    Function.Injective (LinearMap.mulRight (Surface f) (y f)) ∧
    Function.Exact (LinearMap.mulRight (Surface f) (y f)) (right f) ∧
    Function.Surjective (right f) :=
  ⟨(isRegular_iff_mem_nonZeroDivisors.mpr (y_regular f)).2,
    exact_of_ker _ _ (ker_right f), right_surjective f⟩

/-- Restricting the equation of the second divisor to the first. -/
theorem restrict_multiplication :
    left f ∘ LinearMap.mulRight (Surface f) (y f) =
      LinearMap.mulRight (Line f) (left f (y f)) ∘ left f := by
  funext z
  exact map_mul (left f) z (y f)

/-- Multiplication by the restricted equation remains injective.
The cokernel is the coordinate ring of the cover. -/
theorem restricted_resolution :
    Function.Injective (LinearMap.mulRight (Line f) (left f (y f))) ∧
    Function.Exact (LinearMap.mulRight (Line f) (left f (y f))) (zeroSection f) ∧
    Function.Surjective (zeroSection f) :=
  ⟨(isRegular_iff_mem_nonZeroDivisors.mpr (left_y_regular f)).2,
    exact_of_ker _ _ (ker_zeroSection f), zeroSection_surjective f⟩

def koszul₂ : Surface f →ₗ[Surface f] Surface f × Surface f :=
  (LinearMap.mulRight _ (-y f)).prod (LinearMap.mulRight _ (x f))

def koszul₁ : Surface f × Surface f →ₗ[Surface f] Surface f :=
  (LinearMap.mulRight _ (x f)).coprod (LinearMap.mulRight _ (y f))

theorem koszul_injective : Function.Injective (koszul₂ f) := by
  intro a b h
  exact (isRegular_iff_mem_nonZeroDivisors.mpr (x_regular f)).2 (congrArg Prod.snd h)

/-- Every relation between the two incidence equations is a unique
multiple of the alternating relation (-y,x). -/
theorem koszul_exact : Function.Exact (koszul₂ f) (koszul₁ f) := by
  rintro ⟨a, b⟩
  change a * x f + b * y f = 0 ↔ ∃ t, (t * -y f, t * x f) = (a, b)
  constructor
  · intro h
    have hx := exact_of_ker _ _ (ker_left f)
    have h0 : left f b = 0 := by
      apply mem_nonZeroDivisors_iff_right.mp (left_y_regular f)
      have hb := congrArg (left f) h
      have he : left f (a * x f) = 0 := hx.apply_apply_eq_zero a
      simpa only [map_add, he, zero_add, map_mul, map_zero] using hb
    obtain ⟨t, ht⟩ := (hx b).mp h0
    change t * x f = b at ht
    refine ⟨t, Prod.ext ?_ ht⟩
    change t * -y f = a
    apply (isRegular_iff_mem_nonZeroDivisors.mpr (x_regular f)).2
    change t * -y f * x f = a * x f
    rw [eq_neg_of_add_eq_zero_left h, ← ht]
    ring
  · rintro ⟨t, ht⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ht
    ring

/-- The common quotient map has exactly the two defining equations
as kernel. -/
theorem ker_intersection :
    RingHom.ker ((zeroSection f).comp (left f)) = Ideal.span {x f, y f} := by
  have hx := exact_of_ker _ _ (ker_left f)
  have hy := (restricted_resolution f).2.1
  ext z
  rw [RingHom.mem_ker, RingHom.comp_apply, hy, Ideal.mem_span_pair]
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨b, rfl⟩ := left_surjective f v
    change left f b * left f (y f) = left f z at hv
    obtain ⟨a, ha⟩ := (hx (z - b * y f)).mp (by rw [map_sub, map_mul, hv, sub_self])
    change a * x f = z - b * y f at ha
    exact ⟨a, b, eq_sub_iff_add_eq.mp ha⟩
  · rintro ⟨a, b, rfl⟩
    refine ⟨left f b, ?_⟩
    have he : left f (a * x f) = 0 := hx.apply_apply_eq_zero a
    rw [map_add, he, zero_add, map_mul]
    rfl

theorem koszul_augmentation :
    Function.Exact (koszul₁ f) ((zeroSection f).comp (left f)) := by
  intro z
  rw [← RingHom.mem_ker, ker_intersection, Ideal.mem_span_pair]
  exact ⟨fun ⟨a, b, h⟩ ↦ ⟨(a, b), h⟩, fun ⟨⟨a, b⟩, h⟩ ↦ ⟨a, b, h⟩⟩

/-- Exactness of the full augmented Koszul complex on this chart. -/
theorem koszul_resolution :
    Function.Injective (koszul₂ f) ∧
    Function.Exact (koszul₂ f) (koszul₁ f) ∧
    Function.Exact (koszul₁ f) ((zeroSection f).comp (left f)) ∧
    Function.Surjective ((zeroSection f).comp (left f)) :=
  ⟨koszul_injective f, koszul_exact f, koszul_augmentation f,
    (zeroSection_surjective f).comp (left_surjective f)⟩

end HodgeConjecture.Incidence.RulingEquations
