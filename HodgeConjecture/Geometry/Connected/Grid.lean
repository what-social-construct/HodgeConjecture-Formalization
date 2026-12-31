module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Lagrange

/-!
# Multivariate interpolation along coordinate lines

A uniform bound on the degrees of the one-variable restrictions permits
the same interpolation nodes in every slice. Pinning one coordinate at
each node reduces the number of active variables.
-/

@[expose] public section

set_option autoImplicit false

namespace HodgeConjecture.AnalyticConnected

open MvPolynomial
open Function (update update_of_ne update_eq_self update_comm)

variable {ι : Type}

private theorem eval_in_variable (p : Polynomial ℂ) (x : ι → ℂ) (i : ι) :
    eval x (p.eval₂ C (X i)) = p.eval (x i) := by
  have h : (eval x).comp C = RingHom.id ℂ := RingHom.ext fun z ↦ eval_C z
  rw [Polynomial.hom_eval₂, eval_X, h]
  rfl

private theorem polynomial_on_grid [DecidableEq ι] (s : Finset ι) (F : (ι → ℂ) → ℂ) (n : ℕ)
    (hs : ∀ x y, (∀ i ∈ s, x i = y i) → F x = F y)
    (h : ∀ (x : ι → ℂ) (i : ι), i ∈ s → ∃ p : Polynomial ℂ, p.natDegree ≤ n ∧
      ∀ z : ℂ, F (update x i z) = p.eval z) :
    ∃ P : MvPolynomial ι ℂ, ∀ x, F x = eval x P := by
  induction s using Finset.induction_on generalizing F with
  | empty =>
    exact ⟨C (F 0), fun x ↦ (hs x 0 (by simp)).trans (eval_C _).symm⟩
  | @insert i s hi ih =>
    have pinned (j : ℕ) : ∃ P : MvPolynomial ι ℂ, ∀ x, F (update x i (j : ℂ)) = eval x P := by
      apply ih (fun x ↦ F (update x i (j : ℂ)))
      · intro x y hxy
        apply hs
        intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hk
        · simp
        · have hki : k ≠ i := fun e ↦ hi (e ▸ hk)
          rw [update_of_ne hki, update_of_ne hki, hxy k hk]
      · intro x k hk
        have hki : k ≠ i := fun e ↦ hi (e ▸ hk)
        obtain ⟨p, hp, he⟩ := h (update x i (j : ℂ)) k (Finset.mem_insert_of_mem hk)
        refine ⟨p, hp, fun z ↦ ?_⟩
        rw [update_comm hki, he]
    choose P hP using pinned
    let t := Finset.range (n + 1)
    let v : ℕ → ℂ := Nat.cast
    refine ⟨∑ j ∈ t, P j * (Lagrange.basis t v j).eval₂ C (X i), fun x ↦ ?_⟩
    obtain ⟨p, hp, he⟩ := h x i (Finset.mem_insert_self _ _)
    have hdeg : p.degree < t.card := by
      apply lt_of_le_of_lt Polynomial.degree_le_natDegree
      apply WithBot.coe_lt_coe.mpr
      rw [Finset.card_range]
      exact Nat.lt_succ_of_le hp
    have hv : Set.InjOn v t := (Nat.cast_injective (R := ℂ)).injOn
    have e := Lagrange.eq_interpolate_of_eval_eq (fun j ↦ eval x (P j)) hv hdeg
      (fun j _ ↦ (he (v j)).symm.trans (hP j x))
    have hx := he (x i)
    rw [update_eq_self, e, Lagrange.interpolate_apply, Polynomial.eval_finsetSum] at hx
    simpa only [map_sum, map_mul, Polynomial.eval_mul, Polynomial.eval_C, eval_in_variable] using hx

/-- Bounded-degree polynomial restrictions on every axis-parallel line
give one polynomial on the entire affine space, including dimension zero. -/
theorem polynomial_of_lines [Fintype ι] [DecidableEq ι] (F : (ι → ℂ) → ℂ) (n : ℕ)
    (h : ∀ (x : ι → ℂ) (i : ι), ∃ p : Polynomial ℂ, p.natDegree ≤ n ∧
      ∀ z : ℂ, F (update x i z) = p.eval z) :
    ∃ P : MvPolynomial ι ℂ, ∀ x, F x = eval x P :=
  polynomial_on_grid Finset.univ F n
    (fun _ _ hxy ↦ congrArg F (funext fun i ↦ hxy i (Finset.mem_univ i))) (fun x i _ ↦ h x i)

end HodgeConjecture.AnalyticConnected
