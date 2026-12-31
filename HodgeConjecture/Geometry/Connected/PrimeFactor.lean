module

public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.Ideal.Maps

/-! # A prime factor through a specified point -/

@[expose] public noncomputable section

set_option autoImplicit false

namespace HodgeConjecture.GeometricHodge

theorem prime_factor_mem {A : Type*} [CommRing A] [IsDomain A]
    [UniqueFactorizationMonoid A] (I : Ideal A) [I.IsPrime] (a : A)
    (ha : a ≠ 0) (hI : a ∈ I) : ∃ p, Prime p ∧ p ∈ I ∧ p ∣ a := by
  induction a using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (ha rfl).elim
  | h₂ a hu => exact (Ideal.notMem_of_isUnit _ hu hI).elim
  | h₃ a p h hp ih =>
    rcases ‹I.IsPrime›.mem_or_mem hI with hpI | haI
    · exact ⟨p, hp, hpI, dvd_mul_right p a⟩
    · obtain ⟨q, hq, hqI, hqa⟩ := ih h haI
      exact ⟨q, hq, hqI, hqa.trans (dvd_mul_left a p)⟩

end HodgeConjecture.GeometricHodge
