module

public import HodgeConjecture.Correspondence.FiniteProjectionDegree
public import HodgeConjecture.Correspondence.ProjectiveLineWeightedDegree
public import HodgeConjecture.Cycles.GenericFiberDimension
public import HodgeConjecture.Cycles.ProjectiveLineProductChowClasses
public import HodgeConjecture.Cycles.ProjectiveLineProductZeroBoundaryGenerators
public import HodgeConjecture.Geometry.ProductFiber
public import HodgeConjecture.Geometry.ProjectiveLineBaseChange
public import HodgeConjecture.Geometry.ProjectiveLineProper
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Projection degree of a divisor on the split quadric

The generic fiber of a horizontal relation carrier is a curve in the
projective line over the generic residue field. Its weighted degree
annihilates principal divisors, so the first projection degree descends.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.RulingDegree

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeCycles
open ProjectiveLineProductChow GenericFiberDegree GraphProjectionDegree

universe u

variable (k : Type u) [Field k]

private theorem dominant_curve {C : Scheme.{u}} [IsIntegral C]
    (i : C ⟶ projectiveLine k) [IsFinite i] (hc : topologicalKrullDim C = 1) :
    IsDominant i := by
  have he : i (genericPoint C) = genericPoint (projectiveLine k) := by
    by_contra h
    have hd := integral_topologicalKrullDim_eq_ofLocallyOfFiniteType k C
      (i ≫ (projectiveLine k ↘ Spec (.of k)))
    rw [hc, DimensionFunction.ofLocallyOfFiniteType_apply_of_isFinite] at hd
    have hz := ProjectiveLineCycles.dimensionFunction_eq_zero_of_ne_genericPoint k _ h
    unfold ProjectiveLineCycles.dimensionFunction at hz
    rw [hz] at hd
    norm_num at hd
  rw [isDominant_iff, denseRange_iff_closure_range]
  apply Set.eq_univ_of_forall
  intro y
  exact (genericPoint_specializes y).mem_closed isClosed_closure
    (subset_closure ⟨genericPoint C, he⟩)

local notation "L" => projectiveLine k
local notation "π" => projectiveLineProductFst k
local notation "η" => genericPoint (projectiveLine k)

private theorem fiber_dimension (W : IntegralClosedSubscheme (projectiveLineProduct k))
    (hW : supportDegree (dimensionFunction k) W = 1 + 1)
    [IsDominant (W.val.subschemeι ≫ π)] :
    topologicalKrullDim ((W.val.subschemeι ≫ π).fiber η) = 1 := by
  let := W.property
  have hw := (supportDegree_ofLocallyOfFiniteType_eq_iff k _
    (projectiveLineProductStructureMorphism k) W 2).mp (by norm_num; exact hW)
  have he := genericFiber_dimension k (projectiveLine k ↘ Spec (.of k)) (W.val.subschemeι ≫ π)
  rw [topologicalKrullDim_projectiveLine, hw, add_comm] at he
  apply (ENat.WithBot.add_one_cancel).mp
  norm_num at he ⊢
  exact he

/-- The first projection degree of divisors on P¹ × P¹ annihilates
principal relations over every field. -/
theorem killsPrincipal_fst :
    KillsPrincipal (projectiveLineProductFst k) (dimensionFunction k) 1 := by
  apply (killsPrincipal_iff_fiber π (dimensionFunction k) 1).mpr
  intro W hW hd
  let := W.property
  let b := (L).fromSpecResidueField η ≫ (projectiveLine k ↘ Spec (.of k))
  let φ := (Spec.preimage b).hom
  have hm := ProjectiveLineBaseChange.square φ
  have he : Spec.map (CommRingCat.ofHom φ) = b := Spec.map_preimage b
  rw [he] at hm
  obtain ⟨i, hi, hq⟩ := ProductFiber.closed_fiber W.val.subschemeι η hm
  have := dominant_curve ((L).residueField η) i (fiber_dimension k W hW)
  have hz := principal_of_finite ((L).residueField η) _ i
    (projectiveLine_principal_degree ((L).residueField η))
  rw [hq] at hz
  exact hz

end HodgeConjecture.RulingDegree

/-!
## Projection degrees of the two coordinate rulings

Each projection restricts to an isomorphism on one ruling and contracts
the other to the rational zero point. Read this on the integral supports
before passage to rational equivalence.
-/

namespace HodgeConjecture.RulingDegree

open AlgebraicGeometry CategoryTheory SchemeCycles
open ProjectiveLineProductChow GraphProjectionDegree

universe u

variable (k : Type u) [Field k]

private abbrev line := pointSupport (projectiveLine k) (genericPoint (projectiveLine k))

private theorem contracted :
    value ((projectiveLine k ↘ Spec (.of k)) ≫ projectiveLineZeroSection k) (line k) = 0 := by
  apply ite_eq_right
  intro h
  have hd : IsDominant ((projectiveLine k ↘ Spec (.of k)) ≫ projectiveLineZeroSection k) :=
    IsDominant.of_comp (line k).val.subschemeι _
  have : IsDominant (projectiveLineZeroSection k) :=
    IsDominant.of_comp (projectiveLine k ↘ Spec (.of k)) _
  have hs : Surjective (projectiveLineZeroSection k) :=
    surjective_of_isDominant_of_isClosed_range _ (Scheme.Hom.isClosedEmbedding _).isClosed_range
  obtain ⟨x, hx⟩ := (projectiveLineZeroSection k).surjective (projectiveLineInfinity k)
  rw [Subsingleton.elim x default, projectiveLineZeroSection_apply_unique] at hx
  exact projectiveLineZero_ne_projectiveLineInfinity k hx

private theorem uncontracted : value (𝟙 (projectiveLine k)) (line k) = 1 := by
  have : IsIso (line k).val.subschemeι :=
    (Scheme.isIso_subschemeι_iff_eq_bot _).mpr (projectiveLine_genericPointSupport_eq_bot k)
  exact iso_value _ _

private theorem reading_fiber (π : projectiveLineProduct k ⟶ projectiveLine k)
    (j : projectiveLine k ⟶ projectiveLineProduct k) [IsClosedImmersion j]
    (h : supportDegree (dimensionFunction k) (closedImageSubscheme j (line k)) = 1) :
    reading π (dimensionFunction k) 1 (cyclesOfDegreeRationalize (dimensionFunction k) 1
      ⟨Finsupp.single (closedImageSubscheme j (line k)) 1,
        single_mem_cyclesOfDegree ℤ _ _ _ 1 h⟩) = value (j ≫ π) (line k) := by
  rw [cyclesOfDegreeRationalize_single _ _ _ _ h]
  change Finsupp.linearCombination ℚ (value π)
    (Finsupp.single (closedImageSubscheme j (line k)) ((1 : ℤ) : ℚ)) = _
  rw [Finsupp.linearCombination_single, Int.cast_one, one_smul, value_image]

theorem fst_first :
    reading (projectiveLineProductFst k) (dimensionFunction k) 1
      (cyclesOfDegreeRationalize (dimensionFunction k) 1 (firstZeroCycle k)) = 0 := by
  refine (reading_fiber k _ (projectiveLineProductZeroFirst k)
    (firstCarrier_supportDegree_one k)).trans ?_
  rw [projectiveLineProductZeroFirst_fst, contracted]

theorem fst_second :
    reading (projectiveLineProductFst k) (dimensionFunction k) 1
      (cyclesOfDegreeRationalize (dimensionFunction k) 1 (secondZeroCycle k)) = 1 := by
  refine (reading_fiber k _ (projectiveLineProductZeroSecond k)
    (secondCarrier_supportDegree_one k)).trans ?_
  rw [projectiveLineProductZeroSecond_fst, uncontracted]

theorem snd_first :
    reading (projectiveLineProductSnd k) (dimensionFunction k) 1
      (cyclesOfDegreeRationalize (dimensionFunction k) 1 (firstZeroCycle k)) = 1 := by
  refine (reading_fiber k _ (projectiveLineProductZeroFirst k)
    (firstCarrier_supportDegree_one k)).trans ?_
  rw [projectiveLineProductZeroFirst_snd, uncontracted]

theorem snd_second :
    reading (projectiveLineProductSnd k) (dimensionFunction k) 1
      (cyclesOfDegreeRationalize (dimensionFunction k) 1 (secondZeroCycle k)) = 0 := by
  refine (reading_fiber k _ (projectiveLineProductZeroSecond k)
    (secondCarrier_supportDegree_one k)).trans ?_
  rw [projectiveLineProductZeroSecond_snd, contracted]

end HodgeConjecture.RulingDegree

/-!
## Intersection numbers on the split quadric from generic degrees

The two projection degrees descend on arbitrary representatives. They
recover the coefficients of the two actual zero fibers in reverse order.
The bilinear form is characterized by the two projection formulas.
-/

namespace HodgeConjecture.RulingDegree

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeCycles
open ProjectiveLineProductChow GraphProjectionDegree
open ProjectiveLineProductZeroBoundaryGenerators

universe u

variable (k : Type u) [Field k]

abbrev Divisors := RationalChowGroup (dimensionFunction k) 1

local notation "D₁" => firstZeroRationalChowClass k
local notation "D₂" => secondZeroRationalChowClass k
local notation "δ" => dimensionFunction k

theorem killsPrincipal_snd :
    KillsPrincipal (projectiveLineProductSnd k) δ 1 := by
  let p := (projectiveLine k ↘ Spec (.of k))
  let e := (pullbackSymmetry p p).hom
  have hf : e ≫ projectiveLineProductFst k = projectiveLineProductSnd k :=
    pullbackSymmetry_hom_comp_fst _ _
  have hs : e ≫ projectiveLineProductStructureMorphism k =
      projectiveLineProductStructureMorphism k := by
    rw [projectiveLineProductStructureMorphism, ← Category.assoc, hf]
    exact projectiveLineProductSnd_comp_structureMorphism k
  have hd (W : IntegralClosedSubscheme (projectiveLineProduct k)) :
      supportDegree δ (closedImageSubscheme e W) = supportDegree δ W := by
    rw [supportDegree_closedImageSubscheme, supportDegree]
    simpa only [hs, dimensionFunction] using
      (DimensionFunction.ofLocallyOfFiniteType_apply_of_isOpenImmersion k
        (projectiveLineProductStructureMorphism k) e (ambientGenericPoint W)).symm
  rw [← hf]
  exact killsPrincipal_comp _ _ _ e hd (killsPrincipal_fst k)

/-- The geometric degrees, evaluated on the original Chow quotient. -/
def d₁ : Divisors k →ₗ[ℚ] ℚ := ((descends_iff _ _ _).mpr (killsPrincipal_fst k)).choose
def d₂ : Divisors k →ₗ[ℚ] ℚ := ((descends_iff _ _ _).mpr (killsPrincipal_snd k)).choose

theorem d₁_class (c : cyclesOfDegree ℚ δ 1) :
    d₁ k (rationalClassMap δ 1 c) = reading (projectiveLineProductFst k) δ 1 c :=
  ((descends_iff _ _ _).mpr (killsPrincipal_fst k)).choose_spec c

theorem d₂_class (c : cyclesOfDegree ℚ δ 1) :
    d₂ k (rationalClassMap δ 1 c) = reading (projectiveLineProductSnd k) δ 1 c :=
  ((descends_iff _ _ _).mpr (killsPrincipal_snd k)).choose_spec c

@[simp] theorem d₁_first : d₁ k D₁ = 0 := by
  rw [firstZeroRationalChowClass, firstZeroChowClass, chowRationalize_classMap, d₁_class, fst_first]
@[simp] theorem d₁_second : d₁ k D₂ = 1 := by
  rw [secondZeroRationalChowClass, secondZeroChowClass, chowRationalize_classMap, d₁_class, fst_second]
@[simp] theorem d₂_first : d₂ k D₁ = 1 := by
  rw [firstZeroRationalChowClass, firstZeroChowClass, chowRationalize_classMap, d₂_class, snd_first]
@[simp] theorem d₂_second : d₂ k D₂ = 0 := by
  rw [secondZeroRationalChowClass, secondZeroChowClass, chowRationalize_classMap, d₂_class, snd_second]

theorem reconstruct (c : Divisors k) :
    d₂ k c • D₁ + d₁ k c • D₂ = c := by
  have hc : c ∈ Submodule.span ℚ ({D₁, D₂} : Set (Divisors k)) := by
    rw [rationalChowGroup_span_zero_fibers]
    trivial
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hc
  rw [← hab]
  simp

/-- Projection degrees are coordinates on the entire rational Chow group. -/
def degrees : Divisors k ≃ₗ[ℚ] ℚ × ℚ where
  toLinearMap := (d₁ k).prod (d₂ k)
  invFun v := v.2 • D₁ + v.1 • D₂
  left_inv := reconstruct k
  right_inv v := by ext <;> simp

def pairing : Divisors k →ₗ[ℚ] Divisors k →ₗ[ℚ] ℚ :=
  (d₂ k).smulRight (d₁ k) + (d₁ k).smulRight (d₂ k)

theorem pairing_eq (c d : Divisors k) :
    pairing k c d = d₂ k c * d₁ k d + d₁ k c * d₂ k d := rfl

theorem symmetry (c d : Divisors k) : pairing k c d = pairing k d c := by
  rw [pairing_eq, pairing_eq]
  ring

@[simp] theorem pairing_first (c : Divisors k) : pairing k D₁ c = d₁ k c := by
  simp [pairing_eq]

@[simp] theorem pairing_second (c : Divisors k) : pairing k D₂ c = d₂ k c := by
  simp [pairing_eq]

theorem pairing_unique (B : Divisors k →ₗ[ℚ] Divisors k →ₗ[ℚ] ℚ)
    (h₁ : ∀ c, B D₁ c = d₁ k c) (h₂ : ∀ c, B D₂ c = d₂ k c) :
    B = pairing k := by
  apply LinearMap.ext
  intro c
  rw [← reconstruct k c]
  ext d
  simp [h₁, h₂]

theorem pairing_nondegenerate (c : Divisors k) (h : ∀ d, pairing k c d = 0) : c = 0 := by
  have a := h D₁
  have b := h D₂
  rw [symmetry, pairing_first] at a
  rw [symmetry, pairing_second] at b
  rw [← reconstruct k c, a, b, zero_smul, zero_smul, zero_add]

theorem signed_square : pairing k (D₂ - D₁) (D₂ - D₁) = -2 := by
  norm_num

end HodgeConjecture.RulingDegree
