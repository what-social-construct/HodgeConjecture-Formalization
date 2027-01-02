module

public import HodgeConjecture.Correspondence.RulingEquations

/-!
# Two prime lines on the split affine chart

On `z² = w² + xy`, restrict first to a ruling and then set `z = w`
or `z = -w`. Each resulting map has target the polynomial ring in
the free coordinate. The kernel computations also apply at `w = 0`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace HodgeConjecture.Incidence.RulingEquations

open Polynomial

universe u

variable {R : Type u} [CommRing R] (w : R)

def a : Surface (w ^ 2) :=
  QuadraticAlgebra.omega - algebraMap R[X][X] (Surface (w ^ 2)) (C (C w))

def b : Surface (w ^ 2) :=
  QuadraticAlgebra.omega + algebraMap R[X][X] (Surface (w ^ 2)) (C (C w))

theorem ab_eq_xy : a w * b w = x (w ^ 2) * y (w ^ 2) := by
  rw [a, b, mul_comm, ← sq_sub_sq, (coordinate_equations (w ^ 2)).1,
    ← map_pow, ← map_pow, ← map_pow, add_sub_cancel_left]

theorem a_ne_zero [Nontrivial R] : a w ≠ 0 := by
  intro h
  have he := congrArg QuadraticAlgebra.im h
  simp [a] at he

theorem y_ne_zero (f : R) [Nontrivial R] : y f ≠ 0 :=
  nonZeroDivisors.ne_zero (y_regular f)

/-- Substitute a chosen root of the cover equation on a ruling. -/
def atRoot (t : R[X]) (h : t * t = C (w ^ 2)) : Line (w ^ 2) →+* R[X] :=
  (QuadraticAlgebra.lift ⟨t, by simpa using h⟩ : Line (w ^ 2) →ₐ[R[X]] R[X]).toRingHom

theorem atRoot_apply (t : R[X]) (h : t * t = C (w ^ 2)) (p : Line (w ^ 2)) :
    atRoot w t h p = p.re + p.im * t := by
  change p.re * 1 + p.im * t = _
  rw [mul_one]

theorem atRoot_surjective (t : R[X]) (h : t * t = C (w ^ 2)) :
    Function.Surjective (atRoot w t h) := by
  intro p
  exact ⟨algebraMap R[X] _ p, by simp [atRoot_apply]⟩

theorem ker_atRoot (t : R[X]) (h : t * t = C (w ^ 2)) :
    RingHom.ker (atRoot w t h) =
      Ideal.span {QuadraticAlgebra.omega - algebraMap R[X] (Line (w ^ 2)) t} := by
  ext p
  rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  constructor
  · rw [atRoot_apply]
    intro hp
    refine ⟨algebraMap R[X] _ p.im, ?_⟩
    ext <;> simp [eq_neg_of_add_eq_zero_left hp, mul_comm]
  · rintro ⟨q, rfl⟩
    rw [map_mul, atRoot_apply]
    simp

private theorem ker_pair {U V W : Type u} [CommRing U] [CommRing V] [CommRing W]
    (g : U →+* V) (e : V →+* W) (hg : Function.Surjective g)
    (r s : U) (hr : RingHom.ker g = Ideal.span {r}) (hs : RingHom.ker e = Ideal.span {g s}) :
    RingHom.ker (e.comp g) = Ideal.span {r, s} := by
  change Ideal.comap g (RingHom.ker e) = _
  rw [hs, ← Set.image_singleton, ← Ideal.map_span, Ideal.comap_map_of_surjective' g hg,
    hr, Ideal.span_insert r, sup_comm]

/-- Restrict to the line `x = 0, z = w`, parametrized by `y`. -/
def restrictLeft : Surface (w ^ 2) →+* R[X] :=
  (atRoot w (C w) (by rw [map_pow, sq])).comp (left (w ^ 2))

/-- Restrict to the line `y = 0, z = -w`, parametrized by `x`. -/
def restrictRight : Surface (w ^ 2) →+* R[X] :=
  (atRoot w (-C w) (by rw [neg_mul_neg, map_pow, sq])).comp (right (w ^ 2))

theorem restrictLeft_surjective : Function.Surjective (restrictLeft w) :=
  (atRoot_surjective w (C w) (by rw [map_pow, sq])).comp (left_surjective _)

theorem restrictRight_surjective : Function.Surjective (restrictRight w) :=
  (atRoot_surjective w (-C w) (by rw [neg_mul_neg, map_pow, sq])).comp (right_surjective _)

theorem restrictLeft_y : restrictLeft w (y (w ^ 2)) = X := by
  simp [restrictLeft, left_y, atRoot_apply]

theorem restrictRight_x : restrictRight w (x (w ^ 2)) = X := by
  simp [restrictRight, right, specialize, x, atRoot_apply]

theorem ker_restrictLeft :
    RingHom.ker (restrictLeft w) = Ideal.span {x (w ^ 2), a w} := by
  unfold restrictLeft
  apply ker_pair _ _ (left_surjective _) _ _ (ker_left _)
  rw [ker_atRoot]
  congr 2
  ext <;> simp [a, left, specialize]

theorem ker_restrictRight :
    RingHom.ker (restrictRight w) = Ideal.span {y (w ^ 2), b w} := by
  unfold restrictRight
  apply ker_pair _ _ (right_surjective _) _ _ (ker_right _)
  rw [ker_atRoot]
  congr 2
  ext <;> simp [b, right, specialize]

theorem y_notMem_leftLine [Nontrivial R] : y (w ^ 2) ∉ Ideal.span {x (w ^ 2), a w} := by
  rw [← ker_restrictLeft, RingHom.mem_ker, restrictLeft_y]
  exact X_ne_zero

theorem x_notMem_rightLine [Nontrivial R] : x (w ^ 2) ∉ Ideal.span {y (w ^ 2), b w} := by
  rw [← ker_restrictRight, RingHom.mem_ker, restrictRight_x]
  exact X_ne_zero

theorem isPrime_leftLine [IsDomain R] : (Ideal.span {x (w ^ 2), a w}).IsPrime := by
  rw [← ker_restrictLeft]
  exact RingHom.ker_isPrime _

theorem isPrime_rightLine [IsDomain R] : (Ideal.span {y (w ^ 2), b w}).IsPrime := by
  rw [← ker_restrictRight]
  exact RingHom.ker_isPrime _

end HodgeConjecture.Incidence.RulingEquations
