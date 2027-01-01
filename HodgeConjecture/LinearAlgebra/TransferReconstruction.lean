module

public import HodgeConjecture.LinearAlgebra.BlowupTransfer

/-!
# Reconstruction from a double cover and a common resolution

The averaging identity models pullback after trace to the quotient.
The transfer through the two splittings models the twisted summand from
the discriminant cover. The two input cycles need represent only the
two indicated source classes.
-/

@[expose] public section

set_option autoImplicit false

namespace HodgeConjecture.BlowupTransfer

open Specialization

variable {U V W P A B C : Type*}
  [AddCommGroup U] [Module ℚ U] [AddCommGroup V] [Module ℚ V]
  [AddCommGroup W] [Module ℚ W] [AddCommGroup P] [Module ℚ P]
  [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
  [AddCommGroup C] [Module ℚ C]
  {s : Module.End ℚ U} {t : Module.End ℚ V} {u : Module.End ℚ W}
  (X : Splitting s u) (Y : Splitting t u)

/-- The two source realizations suffice at this specific class.
The last equality realizes the signed correction itself. -/
theorem reconstruct (cl : A →ₗ[ℚ] U) (cover : B →ₗ[ℚ] V) (base : C →ₗ[ℚ] P)
    (F : B →ₗ[ℚ] A) (pull : C →ₗ[ℚ] A) (i : P →ₗ[ℚ] U) (tr : U →ₗ[ℚ] P)
    (trace : ∀ x, i (tr x) = x + s x)
    (hf : ∀ b, cl (F b) = X.proj (Y.incl (cover b)))
    (hp : ∀ c, cl (pull c) = i (base c))
    (α : U) (b : B) (c : C)
    (hb : cover b = signProjector t (Y.proj (X.incl α)))
    (hc : base c = tr α) :
    cl (F b + (1 / 2 : ℚ) • pull c) = α ∧
      cl (F b) = signProjector s α := by
  have hm : cl (F b) = signProjector s α := by rw [hf, hb, transfer_sign]
  refine ⟨?_, hm⟩
  rw [map_add, hm, map_smul, hp, hc, trace]
  change (-(1 / 2) : ℚ) • (s α - α) + (1 / 2 : ℚ) • (α + s α) = α
  rw [neg_smul, ← smul_neg, neg_sub, ← smul_add,
    sub_add_add_cancel, ← two_smul ℚ, smul_smul, div_mul_cancel₀ _ two_ne_zero, one_smul]

end HodgeConjecture.BlowupTransfer
