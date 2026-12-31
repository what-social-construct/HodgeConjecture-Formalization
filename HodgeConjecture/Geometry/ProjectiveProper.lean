module

public import HodgeConjecture.Realization.GeometricHodgeStatement

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.GeometricHodge

open AlgebraicGeometry CategoryTheory

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Properness over ℂ follows from properness of Proj over its degree-zero ring.
For the homogeneous coordinate ring this ring consists of constants. -/
theorem projectiveSpaceMap_isProper (N : ℕ) : IsProper (projectiveSpaceMap N) := by
  let G := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ
  let _ : IsScalarTower ℂ (G 0) (MvPolynomial (Fin (N + 1)) ℂ) :=
    IsScalarTower.of_algebraMap_eq (R := ℂ) (S := ↥(G 0))
      (A := MvPolynomial (Fin (N + 1)) ℂ) fun _ ↦ rfl
  let _ : Algebra.FiniteType (G 0) (MvPolynomial (Fin (N + 1)) ℂ) :=
    Algebra.FiniteType.of_restrictScalars_finiteType ℂ _ _
  have hc : Function.Bijective (algebraMap ℂ ↥(G 0)) := by
    constructor
    · intro x y h
      exact MvPolynomial.C_injective (Fin (N + 1)) ℂ (congrArg Subtype.val h)
    · rintro ⟨p, hp⟩
      unfold G at hp
      rw [MvPolynomial.homogeneousSubmodule_zero, Submodule.mem_one] at hp
      obtain ⟨c, hc⟩ := hp
      exact ⟨c, Subtype.ext hc⟩
  let _ : IsIso (CommRingCat.ofHom (algebraMap ℂ ↥(G 0))) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr hc
  unfold projectiveSpaceMap
  infer_instance

end HodgeConjecture.GeometricHodge
