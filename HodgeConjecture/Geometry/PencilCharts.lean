module

public import HodgeConjecture.Geometry.ProjectiveLineProper
public import HodgeConjecture.Realization.GeometricHodgeStatement

/-!
# A pair of projective charts for a pencil

For forms f and g of positive degrees d and e the two parameters
g^d / f^e and f^e / g^d are inverse on the intersection. The
resulting maps to the two-chart projective line therefore agree.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.GeometricHodge.Pencil

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousLocalization
open ProjectiveLineProper

attribute [local instance] MvPolynomial.gradedAlgebra

variable (N : ℕ) {d e : ℕ} {f g : MvPolynomial (Fin (N + 1)) ℂ}

variable (hf : f ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ d)
  (hg : g ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ e) (hd : 0 < d) (he : 0 < e)

local notation "G" => MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ

/-- The degree-zero fraction viewed in one of the two affine charts. -/
def coord (b : Bool) : Spec (.of (Away G f)) ⟶ projectiveLine ℂ :=
  param ((fromZeroRingHom G (.powers f)).comp (algebraMap ℂ ↥(G 0)))
    (Away.isLocalizationElem hf hg) b

theorem coord_over (b : Bool) :
    coord N hf hg b ≫ (projectiveLine ℂ ↘ Spec (.of ℂ)) =
      Proj.awayι G f hf hd ≫ projectiveSpaceMap N := by
  unfold coord projectiveSpaceMap
  rw [param_over, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
  rfl

private theorem ratios_mul :
    awayMap G hg (rfl : f * g = f * g) (Away.isLocalizationElem hf hg) *
      awayMap G hf (mul_comm f g) (Away.isLocalizationElem hg hf) = 1 := by
  ext
  simp only [Away.isLocalizationElem, val_mul, val_one, awayMap_mk, Away.val_mk,
    Localization.mk_mul]
  rw [← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  use 1
  simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, mul_one, mul_pow]
  ring

theorem coord_overlap :
    pullback.fst (Proj.awayι G f hf hd) (Proj.awayι G g hg he) ≫ coord N hf hg false =
      pullback.snd (Proj.awayι G f hf hd) (Proj.awayι G g hg he) ≫ coord N hg hf true := by
  rw [← cancel_epi (Proj.pullbackAwayιIso G hf hd hg he rfl).inv,
    Proj.pullbackAwayιIso_inv_fst_assoc, Proj.pullbackAwayιIso_inv_snd_assoc,
    coord, coord, param_map, param_map]
  have h :
      (awayMap G hg (rfl : f * g = f * g)).comp
          ((fromZeroRingHom G (.powers f)).comp (algebraMap ℂ ↥(G 0))) =
      (awayMap G hf (mul_comm f g)).comp
          ((fromZeroRingHom G (.powers g)).comp (algebraMap ℂ ↥(G 0))) := by
    apply RingHom.ext
    intro z
    simp only [RingHom.comp_apply, awayMap_fromZeroRingHom]
  rw [h]
  exact param_inv _ _ _ (ratios_mul N hf hg)

end HodgeConjecture.GeometricHodge.Pencil
