module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.Polynomial.Ideal

/-!
# Two transverse incidences on the affine quadric chart

With the last projective coordinate set to one, the equation is
`z² = f + x*y`. The two rulings cut out by x and y intersect in the
original double cover. Both restrictions remember z without a sign.
The sign for the moved ruling belongs to its map to the cover.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace HodgeConjecture.Incidence.RulingEquations

open Polynomial

universe u

variable {R : Type u} [CommRing R] (f : R)

abbrev Cover := QuadraticAlgebra R f 0
abbrev Line := QuadraticAlgebra R[X] (C f) 0
abbrev Surface := QuadraticAlgebra R[X][X] (C (C f) + X * C X) 0

def x : Surface f := algebraMap R[X][X] (Surface f) X
def y : Surface f := algebraMap R[X][X] (Surface f) (C X)

section Coefficients

variable {A B : Type u} [CommRing A] [CommRing B] {a : A} {b : B}
    (g : A →+* B) (h : g a = b)

/-- Apply a coefficient homomorphism preserving the defining equation. -/
def specialize : QuadraticAlgebra A a 0 →+* QuadraticAlgebra B b 0 where
  toFun z := ⟨g z.re, g z.im⟩
  map_zero' := by ext <;> simp
  map_one' := QuadraticAlgebra.ext (map_one g) (map_zero g)
  map_add' _ _ := by ext <;> simp
  map_mul' _ _ := by ext <;> simp [h]

theorem specialize_surjective (hg : Function.Surjective g) :
    Function.Surjective (specialize g h) := by
  intro z
  obtain ⟨s, hs⟩ := hg z.re
  obtain ⟨t, ht⟩ := hg z.im
  exact ⟨⟨s,t⟩, by ext <;> simp [specialize, hs, ht]⟩

theorem ker_specialize (r : A) (hr : ∀ p, g p = 0 ↔ r ∣ p) :
    RingHom.ker (specialize g h) = Ideal.span {algebraMap A (QuadraticAlgebra A a 0) r} := by
  ext z
  rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  constructor
  · intro hz
    have hs : g z.re = 0 := congrArg QuadraticAlgebra.re hz
    have ht : g z.im = 0 := congrArg QuadraticAlgebra.im hz
    obtain ⟨s, hs⟩ := (hr _).mp hs
    obtain ⟨t, ht⟩ := (hr _).mp ht
    exact ⟨⟨s,t⟩, by ext <;> simp [hs, ht]⟩
  · rintro ⟨u, rfl⟩
    rw [map_mul]
    have h0 : g r = 0 := (hr _).mpr dvd_rfl
    have he : specialize g h (algebraMap A (QuadraticAlgebra A a 0) r) = 0 := by
      ext <;> simp [specialize, h0]
    rw [he, zero_mul]

end Coefficients

def left : Surface f →+* Line f :=
  specialize constantCoeff (by simp)

def right : Surface f →+* Line f :=
  specialize (mapRingHom constantCoeff) (by simp)

def zeroSection : Line f →+* Cover f :=
  specialize constantCoeff (by simp)

theorem left_surjective : Function.Surjective (left f) :=
  specialize_surjective _ _ constantCoeff_surjective

theorem right_surjective : Function.Surjective (right f) := by
  apply specialize_surjective
  intro p
  refine ⟨p.map C, ?_⟩
  ext i
  simp [coeff_map]

theorem zeroSection_surjective : Function.Surjective (zeroSection f) :=
  specialize_surjective _ _ constantCoeff_surjective

theorem both_legs : (zeroSection f).comp (left f) = (zeroSection f).comp (right f) := by
  apply RingHom.ext
  intro z
  ext <;> simp [left, right, zeroSection, specialize, constantCoeff_apply, coeff_map]

theorem left_y : left f (y f) = algebraMap R[X] (Line f) X := by
  ext <;> simp [left, y, specialize]

theorem right_y : right f (y f) = 0 := by
  ext <;> simp [right, y, specialize]

theorem ker_left : RingHom.ker (left f) = Ideal.span {x f} :=
  ker_specialize _ _ X (fun _ ↦ X_dvd_iff.symm)

theorem ker_right : RingHom.ker (right f) = Ideal.span {y f} := by
  apply ker_specialize
  intro p
  rw [C_dvd_iff_dvd_coeff]
  simp [Polynomial.ext_iff, coeff_map, X_dvd_iff, constantCoeff_apply]

theorem ker_zeroSection : RingHom.ker (zeroSection f) = Ideal.span {left f (y f)} := by
  rw [left_y]
  exact ker_specialize _ _ X (fun _ ↦ X_dvd_iff.symm)

theorem x_regular : x f ∈ nonZeroDivisors (Surface f) :=
  QuadraticAlgebra.algebraMap_mem_nonZeroDivisors_iff.mpr X_mem_nonZeroDivisors

theorem left_y_regular : left f (y f) ∈ nonZeroDivisors (Line f) := by
  rw [left_y]
  exact QuadraticAlgebra.algebraMap_mem_nonZeroDivisors_iff.mpr X_mem_nonZeroDivisors

theorem y_regular : y f ∈ nonZeroDivisors (Surface f) := by
  apply QuadraticAlgebra.algebraMap_mem_nonZeroDivisors_iff.mpr
  rw [mem_nonZeroDivisors_iff_right]
  intro p hp
  apply Polynomial.ext
  intro i
  have he := congrArg (fun q : R[X][X] ↦ q.coeff i) hp
  simp only [coeff_mul_C, coeff_zero] at he
  rw [coeff_zero]
  exact mem_nonZeroDivisors_iff_right.mp X_mem_nonZeroDivisors _ he

/-- The canonical generators satisfy the chart and cover equations. -/
theorem coordinate_equations :
    (QuadraticAlgebra.omega : Surface f) ^ 2 =
      algebraMap R[X][X] (Surface f) (C (C f)) + x f * y f ∧
    (QuadraticAlgebra.omega : Cover f) ^ 2 = algebraMap R (Cover f) f := by
  constructor <;> rw [sq, QuadraticAlgebra.omega_mul_omega_eq_algebraMap] <;>
    simp only [x, y, map_zero, zero_mul, add_zero, map_add, map_mul]

/-- The two lines retain the middle coordinate. The cover labels on
the common zero section are respectively the root and its negative. -/
theorem coordinate_labels :
    left f QuadraticAlgebra.omega = QuadraticAlgebra.omega ∧
    right f QuadraticAlgebra.omega = QuadraticAlgebra.omega ∧
    (zeroSection f).comp (specialize (a := f) (b := C f) C rfl)
      QuadraticAlgebra.omega = QuadraticAlgebra.omega ∧
    ((zeroSection f).comp (specialize (a := f) (b := C f) C rfl)).comp
      (starRingEnd (Cover f)) QuadraticAlgebra.omega = -QuadraticAlgebra.omega := by
  have hs : starRingEnd (Cover f) QuadraticAlgebra.omega = -QuadraticAlgebra.omega := by
    change star (QuadraticAlgebra.omega : Cover f) = _
    ext <;> simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext <;> simp [left, specialize]
  · ext <;> simp [right, specialize]
  · ext <;> simp [zeroSection, specialize]
  · rw [RingHom.comp_apply, hs, map_neg]
    ext <;> simp [zeroSection, specialize]

end HodgeConjecture.Incidence.RulingEquations
