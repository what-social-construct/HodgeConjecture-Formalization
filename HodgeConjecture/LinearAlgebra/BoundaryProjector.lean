module

public import Mathlib.RingTheory.Idempotents
public import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Correcting a projector across a boundary

For restriction of a correspondence ring to an open locus, the defect of
a proposed extension belongs to the restriction kernel. Nilpotence of that
defect is an additional geometric hypothesis. Boundary support alone does
not supply it.
-/

@[expose] public section

set_option autoImplicit false

namespace HodgeConjecture.BoundaryProjector

variable {R S : Type*} [Ring R] [Ring S] (f : R →+* S)

/-- A single nilpotent defect suffices, even in a noncommutative ring.
The corrected element is a polynomial in the proposed extension. -/
theorem lift_of_nilpotent_defect (x : R) (hx : IsIdempotentElem (f x))
    (hd : IsNilpotent (x * x - x)) :
    ∃ p : R, IsIdempotentElem p ∧ f p = f x := by
  have h : IsNilpotent (x - x ^ 2) := by simpa only [neg_sub, pow_two] using hd.neg
  obtain ⟨n, hn⟩ := h
  have hs : (x - x ^ 2) ^ (n + 1) = 0 := by rw [pow_succ, hn, zero_mul]
  refine ⟨_, isIdempotentElem_one_sub_one_sub_pow_pow x (n + 1) hs, ?_⟩
  simp only [map_sub, map_one, map_pow, hx.pow_succ_eq, hx.one_sub.pow_succ_eq, sub_sub_cancel]

/-- If the restriction kernel is nilpotent, every idempotent admitting
an extension as an element admits an extension as an idempotent. -/
theorem lift_of_nilpotent_ker (hker : IsNilpotent (RingHom.ker f))
    (e : S) (he : e ∈ f.range) (hi : IsIdempotentElem e) :
    ∃ p : R, IsIdempotentElem p ∧ f p = e := by
  obtain ⟨x, rfl⟩ := he
  apply lift_of_nilpotent_defect f x hi
  have hd : x * x - x ∈ RingHom.ker f := by
    rw [RingHom.mem_ker, map_sub, map_mul, hi.eq, sub_self]
  obtain ⟨n, hn⟩ := hker
  exact ⟨n, by simpa only [hn, Ideal.zero_eq_bot, Ideal.mem_bot] using Ideal.pow_mem_pow hd n⟩

end HodgeConjecture.BoundaryProjector
