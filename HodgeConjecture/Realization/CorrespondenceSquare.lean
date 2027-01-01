module

public import HodgeConjecture.LinearAlgebra.ProductProjector
public import HodgeConjecture.LinearAlgebra.RealizationSquare
public import HodgeConjecture.Realization.Betti.Collapse

/-!
# Two actions of a product correspondence

A common product law and compatible actions give a realization square.
When the product reading agrees with evaluation on the vanishing line,
subtracting its normalized action gives a class pulled back from the target.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace HodgeConjecture.ProductProjector

variable {A R : Type*} [AddCommGroup A] [Module ℚ A] [Ring R] [Algebra ℚ R]
  (p : A →ₗ[ℚ] A →ₗ[ℚ] R) (deg : A →ₗ[ℚ] Module.Dual ℚ A)

/-- Both projectors are actions of the same element of the correspondence algebra. -/
def square {V : Type*} [AddCommGroup V] [Module ℚ V]
    (comp : ∀ a b c d, p a b * p c d = (deg b c) • p a d)
    (alg : R →ₐ[ℚ] Module.End ℚ A) (coh : R →ₐ[ℚ] Module.End ℚ V)
    (cl : A →ₗ[ℚ] V) (compatible : ∀ a b x, cl (alg (p a b) x) = coh (p a b) (cl x))
    (z : A) (hz : deg z z ≠ 0) : RealizationSquare cl where
  alg := alg (projector p deg z)
  coh := coh (projector p deg z)
  alg_idem := by rw [IsIdempotentElem, ← map_mul, (projector_idempotent p deg comp z hz).eq]
  coh_idem := by rw [IsIdempotentElem, ← map_mul, (projector_idempotent p deg comp z hz).eq]
  commutes x := by
    simp only [projector, map_smul, LinearMap.smul_apply, compatible]

open CategoryTheory SingularCochains SingularHomologyEvaluation

/-- The product action supplies the correction coefficient of the collapse. -/
theorem complement_descends {X Y : TopCat.{0}} {n : ℕ}
    (q : X ⟶ Y) (γ : Homology X n)
    (hk : LinearMap.ker (push q n) = Submodule.span ℚ {γ})
    (act : R →ₗ[ℚ] Module.End ℚ (Cohomology X n)) (cl : A →ₗ[ℚ] Cohomology X n)
    (read : A →ₗ[ℚ] Module.Dual ℚ (Cohomology X n))
    (action : ∀ a b x, act (p a b) x = (read b x) • cl a)
    (z : A) (hz : deg z z ≠ 0) (hd : deg z z = evaluation X n (cl z) γ)
    (hr : ∀ x, read z x = evaluation X n x γ) (α : Cohomology X n) :
    ∃ w, cohomologyPullback q n w = α - act (projector p deg z) α := by
  rw [projector_action p deg act cl read action, hr, hd]
  exact (Collapse.correction_iff q γ hk (cl z) (hd ▸ hz) α _).mpr rfl

end HodgeConjecture.ProductProjector
