module

public import HodgeConjecture.Geometry.Connected.Selected
public import HodgeConjecture.Geometry.Connected.RootBound

/-!
# Growth and zeros of the selected product

Each linear factor has a common bound in the parameter and the last
coordinate. Even when roots coalesce the number of distinct factors
cannot exceed the degree of the original monic polynomial.
-/

public section

set_option autoImplicit false

namespace HodgeConjecture.AnalyticConnected

open AlgebraicGeometry.Scheme.ComplexPoints Polynomial
open scoped Classical

variable {ι : Type} [Fintype ι] {P : Polynomial (MvPolynomial ι ℂ)}

omit [Fintype ι] in
/-- On the hypersurface the selected product vanishes precisely at the chosen points. -/
theorem selected_eq_zero_iff (hm : P.Monic) (A : Set ((ι → ℂ) × ℂ))
    {x : ι → ℂ} {t : ℂ} (ht : polyFun P (x, t) = 0) :
    selected P A (x, t) = 0 ↔ (x, t) ∈ A := by
  rw [selected, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨u, _, hu⟩
    split at hu
    · next h =>
        rw [show t = u from sub_eq_zero.mp hu]
        exact h
    · exact (one_ne_zero hu).elim
  · intro h
    refine ⟨t, Multiset.mem_toFinset.mpr ((mem_roots (hm.map _).ne_zero).mpr ht), ?_⟩
    simp [h]

/-- A polynomial growth estimate independent of the selection and the multiplicities. -/
theorem selected_growth (hm : P.Monic) (A : Set ((ι → ℂ) × ℂ)) :
    ∃ (n : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ z : (ι → ℂ) × ℂ, ‖selected P A z‖ ≤ C * (1 + ‖z‖) ^ n := by
  obtain ⟨n, c, hc, h⟩ := root_growth P hm
  have hc' : 1 ≤ 1 + c := le_add_of_nonneg_right (zero_le_one.trans hc)
  refine ⟨(n + 1) * P.natDegree, (1 + c) ^ P.natDegree, one_le_pow₀ hc', fun z ↦ ?_⟩
  let S := (P.map (MvPolynomial.eval z.1)).roots.toFinset
  have hS : S.card ≤ P.natDegree :=
    (Multiset.toFinset_card_le _).trans ((card_roots' _).trans natDegree_map_le)
  have hz : 1 ≤ 1 + ‖z‖ := le_add_of_nonneg_right (norm_nonneg z)
  have hB : 1 ≤ (1 + c) * (1 + ‖z‖) ^ (n + 1) :=
    one_le_mul_of_one_le_of_one_le hc' (one_le_pow₀ hz)
  rw [selected, norm_prod, pow_mul, ← mul_pow]
  refine le_trans ?_ (pow_le_pow_right₀ hB hS)
  rw [← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun t ht ↦ ?_
  split
  · have ht' := h z.1 t (isRoot_of_mem_roots (Multiset.mem_toFinset.mp ht))
    rw [add_mul, one_mul]
    refine (norm_sub_le _ _).trans (add_le_add ?_ (ht'.trans ?_))
    · exact (norm_snd_le z).trans ((le_add_of_nonneg_left zero_le_one).trans
        (le_self_pow₀ hz (Nat.succ_ne_zero n)))
    · exact mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ (by positivity) (add_le_add_right (norm_fst_le z) 1) n).trans
          (pow_le_pow_right₀ hz (Nat.le_succ n))) (zero_le_one.trans hc)
  · rw [norm_one]
    exact hB

end HodgeConjecture.AnalyticConnected
