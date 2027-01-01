module

public import RulingIncidence
public import HodgeConjecture.Realization.Betti.QuadricRulingTransport
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Comparison after the Chow calculation

The projection pairing agrees with singular evaluation on every divisor.
The corrected class is detected on the actual conjugation graph.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.RulingDegree

open ProjectiveLineProductBetti ProjectiveLineProductGraph ProjectiveLineProductChow
open ProjectiveLineProductSpanning ProjectiveLineProductChowFiberRealization
open QuadricRulingHomology QuadricRulingPush
open SingularHomologyEvaluation (evaluation)

local notation "cl" => ordinaryChowCycleClass
local notation "ev" => evaluation ProductSpace 2

/-- Comparison of the two full pairings using independent cycle constructions. -/
theorem pairing_evaluation (c d : Divisors ℂ) :
    pairing ℂ c d = ev (cl c) (rulings (cl d)) := by
  obtain ⟨⟨a,b⟩,rfl⟩ := fiberChowSection_surjective c
  obtain ⟨⟨u,v⟩,rfl⟩ := fiberChowSection_surjective d
  rw [evaluation_rulings, ordinaryChowCycleClass, fiberBettiRealization_section,
    fiberBettiRealization_section, coordinateProbe_section, coordinateProbe_section, pairing_eq]
  simp [fiberChowSection]
  ring

theorem graph_pairing (c : Divisors ℂ) :
    pairing ℂ c signedRulings = ev (cl c) vanishingCycle := by
  rw [pairing_evaluation]
  exact congrArg (ev (cl c)) rulings_delta

/-- Agreement with the scheme exchange on the Chow quotient uses no
injectivity of a realization. -/
theorem correction_is_sign (c : Divisors ℂ) :
    correction ℂ c = InvolutionSplitting.sign push c := by
  obtain ⟨⟨a,b⟩,rfl⟩ := fiberChowSection_surjective c
  rw [correction_eq, InvolutionSplitting.sign_apply, push_section]
  simp only [fiberChowSection, LinearMap.coe_mk, AddHom.coe_mk, map_sub, LinearMap.sub_apply,
    pairing_second, pairing_first, map_add, map_smul, d₁_first, d₁_second, d₂_first,
    d₂_second, smul_eq_mul]
  module

theorem correction_square (c : Divisors ℂ) :
    cl (correction ℂ c) = InvolutionSplitting.sign ProjectiveLineProductGraph.swap (cl c) := by
  rw [correction_is_sign, InvolutionSplitting.sign_apply, InvolutionSplitting.sign_apply,
    map_smul, map_sub, realize_push]

theorem correction_formula (c : Divisors ℂ) :
    correction ℂ c = (-ev (cl c) vanishingCycle / 2) • signedRulings := by
  rw [correction_eq, ← graph_pairing, symmetry ℂ c, signedRulings, smul_smul]
  congr 1
  ring

theorem correction_remainder (c : Divisors ℂ) :
    ev (cl (c - correction ℂ c)) vanishingCycle = 0 := by
  rw [← graph_pairing, map_sub, LinearMap.sub_apply, correction_formula,
    map_smul, LinearMap.smul_apply, graph_pairing, signedRulings, signed_square]
  simp only [smul_eq_mul]
  ring

end HodgeConjecture.RulingDegree

/-!
## Image of the Chow incidence and kernel of the quadric collapse

Here sp acts on singular homology. The realization includes the proved
ruling identification from rational degree-two cohomology to homology.
-/

namespace HodgeConjecture.RulingDegree

open ProjectiveLineProductGraph ProjectiveLineProductChow
open ProjectiveLineProductChowFiberRealization QuadricRulingHomology
open QuadricSpecialization InvolutionSplitting

/-- The linear endomorphism given by the normalized finite fold. -/
def projector : Module.End ℚ (Divisors ℂ) where
  toFun := correction ℂ
  map_add' x y := by simp only [correction_is_sign, map_add]
  map_smul' r x := by simp only [correction_is_sign, map_smul, RingHom.id_apply]

theorem projector_apply (c : Divisors ℂ) :
    projector c = forward ℂ (signed ℂ) (retraction ℂ c) :=
  (forward_retraction ℂ c).symm

theorem projector_idempotent : IsIdempotentElem projector :=
  LinearMap.ext (correction_idem ℂ)

def realize : Divisors ℂ →ₗ[ℚ] SmoothH2 :=
  rulings.toLinearMap.comp ordinaryChowCycleClass

theorem realize_signed : realize signedRulings = vanishingCycle := rulings_delta

theorem commutes (c : Divisors ℂ) : realize (projector c) = sign T (realize c) := by
  change rulings (ordinaryChowCycleClass (correction ℂ c)) =
    sign T (rulings (ordinaryChowCycleClass c))
  rw [correction_square, InvolutionSplitting.sign_apply, InvolutionSplitting.sign_apply, map_smul, map_sub, T_rulings]

/-- Both inclusions. The chosen lift of a multiple of the vanishing
cycle is the same multiple of the signed ruling difference. -/
theorem kernel_eq_projected :
    LinearMap.ker sp = (LinearMap.range projector).map realize := by
  apply le_antisymm
  · rw [sp_kernel]
    apply Submodule.span_le.mpr
    rintro x (rfl : x = vanishingCycle)
    exact ⟨signedRulings, ⟨signedRulings, correction_signed ℂ⟩, realize_signed⟩
  · rintro x ⟨_, ⟨c, rfl⟩, rfl⟩
    rw [sp_sign, commutes]
    exact ⟨realize c, rfl⟩

theorem projected_images :
    LinearMap.ker sp = LinearMap.range (sign T) ∧
    LinearMap.range (sign T) = (LinearMap.range projector).map realize :=
  ⟨sp_sign, sp_sign.symm.trans kernel_eq_projected⟩

end HodgeConjecture.RulingDegree
