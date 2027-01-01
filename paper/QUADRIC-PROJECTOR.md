# The ruling projector on a smooth quadric surface

[Manuscript](main.tex) · [Two ruling restrictions](RULINGS.md) · [Quadric contraction](QUADRIC.md)

Let $Q=\mathbf P^1_{\mathbf C}\times\mathbf P^1_{\mathbf C}$ and let $\tau$
exchange its factors. Write $Z_a,Z_b$ for the first and second coordinate
zero fibers and $a,b$ for their Betti classes. We orient the difference by $v=b-a$ as in the
contraction calculation. Reversing this convention negates both the
coefficient of the correction and its generator, leaving the correction fixed.

## A cycle on the square

The [two closed graphs](https://github.com/what-social-construct/HodgeConjecture/blob/cd3501fdf1a100e59eb57b2bb77d32f954801288/HodgeConjecture/Realization/QuadricExchangeGraph.lean)
give an actual rational dimension-two cycle on $Q\times Q$. Its class is

$$
\pi=\tfrac12([\Delta_Q]-[\Gamma_\tau]).
$$

The [graph convolution algebra](https://github.com/what-social-construct/HodgeConjecture/blob/cd3501fdf1a100e59eb57b2bb77d32f954801288/HodgeConjecture/Correspondence/GraphChowAlgebra.lean)
uses the kernel of the graph-to-Chow map as its defining ideal.
Since the exchange has order two,
$\pi^2=\pi$ and $\Gamma_\tau\pi\Gamma_\tau=\pi$ hold under convolution of
graph classes modulo rational equivalence. The reflection $1-2\pi$ is the
exchange graph itself.

Both ordinary projections of the square have degree one on both graphs.
To distinguish them use the crossed projection
$((x_1,x_2),(y_1,y_2))\mapsto(x_1,y_1)$. It contracts the diagonal to the
diagonal curve in $Q$ and restricts to an isomorphism on the exchange graph. The middle
coordinate permutation transports the
[principal relation calculation](https://github.com/what-social-construct/HodgeConjecture/blob/cd3501fdf1a100e59eb57b2bb77d32f954801288/HodgeConjecture/Correspondence/QuadricGenericFiber.lean)
to this projection. Its degree therefore descends to Chow and takes
values $0,1$ on the two graphs. Together with the first projection it
recovers both coefficients of every class in their span. In particular
$\pi$ is nonzero.

## The two actions and the remaining cycle

Let $d_1$ denote the first projection degree and $d_\times$ the crossed
degree. For either the scheme exchange pushforward on divisor Chow or
the exchange pullback on rational singular $H^2$, write $S$ for the
resulting involution. The action of a graph combination $C$ is

$$
C\longmapsto (d_1(C)-d_\times(C))\,\mathrm{id}+d_\times(C)S.
$$

Lean verifies multiplication on the span of the two graphs. The
projector acts by $(1-S)/2$ on each side of the
[fiber-normalized realization](https://github.com/what-social-construct/HodgeConjecture/blob/cd3501fdf1a100e59eb57b2bb77d32f954801288/HodgeConjecture/Realization/Betti/ProjectiveLineProductChowFiberRealization.lean).
These operators commute with realization. The Betti action also equals
the sign projector of the [return around the quadric loop](https://github.com/what-social-construct/HodgeConjecture/blob/cd3501fdf1a100e59eb57b2bb77d32f954801288/HodgeConjecture/Realization/Betti/QuadricMonodromy.lean).
The chosen extension of these coefficients outside the span makes no
claim about the action of other correspondences.

Write $D=[Z_b]-[Z_a]$ in divisor Chow and let $R$ send each ruling class to
its homology class. The normalized tensor $-(D\otimes D)/2$ is invariant
under exchange. After applying the realization on both factors and
contracting against $R$, it gives the Betti sign projector
$z\mapsto -\tfrac12\langle z,Rv\rangle v$, with $\langle v,Rv\rangle=-2$.
Its image is the kernel of the cone contraction expressed in ruling
coordinates. If $t_\Delta$ and $t_\Gamma$ denote restriction to the
diagonal and conjugation graph, the resulting exact witness for $z$ is

$$
\tfrac12 t_\Delta(z)([Z_a]+[Z_b])-\tfrac12t_\Gamma(z)D .
$$

The first term comes from an explicit cycle fixed by exchange before
passing to Chow. The tensor calculation takes place in a tensor product
of vector spaces. The [family note](QUADRIC-FAMILY.md) identifies the exterior product
classically and extends the graph in a specific family. These geometric
steps remain outside this Lean check.

## Reproduce the separate check

Start in the presentation root with `research` set to the path of the
[pinned public checkout](https://github.com/what-social-construct/HodgeConjecture/tree/cd3501fdf1a100e59eb57b2bb77d32f954801288).
The external example uses only the research environment.

```bash
set -eu
work=$(mktemp -d)
awk '/^```lean$/ {show=1; next} /^```$/ {show=0} show' paper/QUADRIC-PROJECTOR.md > "$work/QuadricProjector.lean"
cd "$research"
test "$(git rev-parse HEAD)" = cd3501fdf1a100e59eb57b2bb77d32f954801288
lake build HodgeConjecture.Realization.QuadricExchangeGraph \
           HodgeConjecture.Realization.Betti.QuadricResidualTransport \
           HodgeConjecture.Correspondence.QuadricGenericFiber
lake env lean "$work/QuadricProjector.lean"
```

## Checked declarations

```lean
import HodgeConjecture.Realization.QuadricExchangeGraph
import HodgeConjecture.Realization.Betti.QuadricResidualTransport
import HodgeConjecture.Correspondence.QuadricGenericFiber
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.QuadricProjector

open CategoryTheory SchemeCycles SchemeCorrespondence QuadricExchangeGraph
open ProjectiveLineProductBetti ProjectiveLineProductGraph ProjectiveLineProductChow
open ProjectiveLineProductChowFiberRealization ProjectiveLineProductSpanning
open ProjectiveLineConjugation (pointMap)
open InvolutionSplitting QuadricRulingPush QuadricRulingHomology QuadricReflection
open SingularHomologyEvaluation (evaluation)
open scoped TensorProduct

/- The two graphs on the square of the quadric. -/

def τ := graphChowGenerator ℂ f (𝟙 _) exchange
def π := (1 / 2 : ℚ) • (1 - τ)

theorem graph_cycle :
    graphChowRealization ℂ f (𝟙 _) π =
      rationalClassMap (graphPairDimensionFunction ℂ f (𝟙 _)) (graphChowDimension ℂ f (𝟙 _))
        ((1 / 2 : ℚ) • (diagonalCycle - exchangeCycle)) := by
  rw [π, τ, map_smul, map_sub, graphChowRealization_one, generator_realizes,
    map_smul, map_sub, class_diagonalCycle, class_exchangeCycle]
  rfl

theorem graph_projector :
    IsIdempotentElem π ∧ τ * π * τ = π ∧ 1 - (2 : ℚ) • π = τ := by
  have ht : τ * τ = 1 := by rw [← pow_two]; exact generator_sq
  unfold π
  refine ⟨?_, ?_, ?_⟩
  · change _ * _ = _
    rw [smul_mul_assoc, mul_smul_comm, sub_mul, one_mul, mul_sub, mul_one, ht]
    module
  · rw [mul_smul_comm, smul_mul_assoc, mul_sub, mul_one, ht, sub_mul, ht, one_mul]
  · module

section Crossing

open AlgebraicGeometry CategoryTheory.Limits EndomorphismGraph GraphProjectionDegree

local notation "p₁" => pullback.fst f f
local notation "p₂" => pullback.snd f f
local notation "a₁" => projectiveLineProductFst ℂ
local notation "a₂" => projectiveLineProductSnd ℂ
local notation "D" => graphPairDimensionFunction ℂ f (𝟙 _)
local notation "m" => graphChowDimension ℂ f (𝟙 _)

def crossed : pullback f f ⟶ projectiveLineProduct ℂ :=
  pullback.lift (p₁ ≫ a₁) (p₂ ≫ a₁) (by
    rw [Category.assoc, Category.assoc]
    exact pullback.condition (f := f) (g := f))

def other : pullback f f ⟶ projectiveLineProduct ℂ :=
  pullback.lift (p₁ ≫ a₂) (p₂ ≫ a₂) (by
    rw [Category.assoc, Category.assoc, projectiveLineProductSnd_comp_structureMorphism]
    exact pullback.condition (f := f) (g := f))

theorem over₁ : crossed ≫ f = p₁ ≫ f := by
  unfold crossed f projectiveLineProductStructureMorphism projectiveLineProductFst
  rw [pullback.lift_fst_assoc, Category.assoc]

theorem over₂ : other ≫ f = p₁ ≫ f := by
  change other ≫ a₁ ≫ lineStructure = _
  rw [← Category.assoc, show other ≫ a₁ = p₁ ≫ a₂ from pullback.lift_fst _ _ _,
    Category.assoc]
  exact congrArg (fun g ↦ p₁ ≫ g) (projectiveLineProductSnd_comp_structureMorphism ℂ)

def shuffle : pullback f f ⟶ pullback f f :=
  pullback.lift crossed other (over₁.trans over₂.symm)

theorem shuffle_twice : shuffle ≫ shuffle = 𝟙 _ := by
  apply pullback.hom_ext <;> apply projectiveLineProduct_hom_ext ℂ <;>
    simp only [shuffle, crossed, other, projectiveLineProductFst, projectiveLineProductSnd,
      Category.assoc, Category.id_comp, pullback.lift_fst, pullback.lift_snd,
      pullback.lift_fst_assoc, pullback.lift_snd_assoc]

theorem crossed_descends : KillsPrincipal crossed D m := by
  let : IsIso shuffle := ⟨shuffle, shuffle_twice, shuffle_twice⟩
  have hf : shuffle ≫ p₁ = crossed := pullback.lift_fst _ _ _
  have hs : shuffle ≫ graphPairStructure ℂ f (𝟙 _) = graphPairStructure ℂ f (𝟙 _) := by
    rw [graphPairStructure, ← Category.assoc, hf, ← Category.assoc, over₁, Category.assoc]
  have hd (W : IntegralClosedSubscheme (pullback f f)) :
      supportDegree D (closedImageSubscheme shuffle W) = supportDegree D W := by
    rw [supportDegree_closedImageSubscheme, supportDegree]
    simpa only [hs, graphPairDimensionFunction] using
      (DimensionFunction.ofLocallyOfFiniteType_apply_of_isOpenImmersion ℂ
        (graphPairStructure ℂ f (𝟙 _)) shuffle (ambientGenericPoint W)).symm
  rw [← hf]
  exact killsPrincipal_comp _ _ _ shuffle hd (QuadricGenericFiber.killsPrincipal_fst ℂ)

theorem crossed_diagonal :
    value crossed (support f (𝟙 _) (Category.id_comp f)) = 0 := by
  let g := embedding f (𝟙 _) (Category.id_comp f)
  have hs : g ≫ crossed ≫ swapScheme.hom = g ≫ crossed := by
    have h₁ : crossed ≫ a₁ = p₁ ≫ a₁ := pullback.lift_fst _ _ _
    have h₂ : crossed ≫ a₂ = p₂ ≫ a₁ := pullback.lift_snd _ _ _
    have hg₁ : g ≫ p₁ = 𝟙 _ := EndomorphismGraph.fst _ _ _
    have hg₂ : g ≫ p₂ = 𝟙 _ := EndomorphismGraph.snd _ _ _
    apply projectiveLineProduct_hom_ext ℂ <;>
      simp only [Category.assoc, swapScheme_fst, swapScheme_snd, h₁, h₂] <;>
      rw [← Category.assoc, ← Category.assoc g, hg₁, hg₂]
  have hn : ¬ IsDominant ((support f (𝟙 _) (Category.id_comp f)).val.subschemeι ≫ crossed) := by
    intro h
    have hdom : IsDominant (g ≫ crossed) := by
      unfold g
      rw [← graph_leg]
      infer_instance
    have he := ext_of_isDominant_of_isSeparated f (swapScheme_over.trans (Category.id_comp f).symm)
      (g ≫ crossed) (by rw [Category.assoc, hs, Category.comp_id])
    apply exchange_ne_one
    apply CategoryTheory.Aut.hom_ext
    apply Over.OverMorphism.ext
    exact he
  exact ite_eq_right hn

theorem crossed_exchange :
    value crossed (support f swapScheme.hom swapScheme_over) = 1 := by
  have h : embedding f swapScheme.hom swapScheme_over ≫ crossed = 𝟙 _ := by
    apply projectiveLineProduct_hom_ext ℂ
    · rw [Category.assoc, show crossed ≫ a₁ = p₁ ≫ a₁ from pullback.lift_fst _ _ _,
        ← Category.assoc, EndomorphismGraph.fst, Category.id_comp]
    · rw [Category.assoc, show crossed ≫ a₂ = p₂ ≫ a₁ from pullback.lift_snd _ _ _,
        ← Category.assoc, EndomorphismGraph.snd, swapScheme_fst, Category.id_comp]
  have h' : IsIso ((sourceIso f swapScheme.hom swapScheme_over).hom ≫
      (support f swapScheme.hom swapScheme_over).val.subschemeι ≫ crossed) := by
    rw [graph_leg, h]
    infer_instance
  have : IsIso ((support f swapScheme.hom swapScheme_over).val.subschemeι ≫ crossed) :=
    IsIso.of_isIso_comp_left (sourceIso f swapScheme.hom swapScheme_over).hom _
  exact iso_value _ _

def degreeMap : PairChow f ℂ (𝟙 _) →ₗ[ℚ] ℚ :=
  ((descends_iff _ _ _).mpr crossed_descends).choose

theorem degreeMap_values : degreeMap diagonalClass = 0 ∧ degreeMap exchangeClass = 1 := by
  have h := ((descends_iff _ _ _).mpr crossed_descends).choose_spec
  change degreeMap (rationalClassMap D m (cycle f (𝟙 _) (Category.id_comp f) ℂ (𝟙 _))) = 0 ∧
    degreeMap (rationalClassMap D m (cycle f swapScheme.hom swapScheme_over ℂ (𝟙 _))) = 1
  rw [degreeMap, h, h, reading_cycle, reading_cycle, crossed_diagonal, crossed_exchange]
  exact ⟨rfl, rfl⟩

def firstDegree : PairChow f ℂ (𝟙 _) →ₗ[ℚ] ℚ :=
  ((descends_iff _ _ _).mpr (QuadricGenericFiber.killsPrincipal_fst ℂ)).choose

theorem firstDegree_values : firstDegree diagonalClass = 1 ∧ firstDegree exchangeClass = 1 := by
  have h := ((descends_iff _ _ _).mpr (QuadricGenericFiber.killsPrincipal_fst ℂ)).choose_spec
  change firstDegree (rationalClassMap D m (cycle f (𝟙 _) (Category.id_comp f) ℂ (𝟙 _))) = 1 ∧
    firstDegree (rationalClassMap D m (cycle f swapScheme.hom swapScheme_over ℂ (𝟙 _))) = 1
  rw [firstDegree, h, h, reading_cycle, reading_cycle, graph_fst, graph_fst]
  exact ⟨rfl, rfl⟩

theorem separated : Function.Injective (pair diagonalClass exchangeClass) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨a,b⟩ h
  have h₁ := congrArg degreeMap h
  have h₂ := congrArg firstDegree h
  simp only [pair_apply, map_add, map_smul, degreeMap_values.1, degreeMap_values.2,
    firstDegree_values.1, firstDegree_values.2, smul_eq_mul, mul_one, mul_zero, zero_add,
    map_zero] at h₁ h₂
  rw [h₁, add_zero] at h₂
  exact Prod.ext h₂ h₁

local notation "R" => graphChowRealization ℂ f (𝟙 _)

theorem nonzero : R π ≠ 0 := by
  intro h
  have he := congrArg degreeMap h
  rw [π, τ, map_smul, map_sub, graphChowRealization_one, generator_realizes] at he
  change degreeMap ((1 / 2 : ℚ) • (diagonalClass - exchangeClass)) = degreeMap 0 at he
  rw [map_smul, map_sub, degreeMap_values.1, degreeMap_values.2, map_zero, smul_eq_mul] at he
  norm_num at he

variable {V : Type} [AddCommGroup V] [Module ℚ V]

/-- The two projection readings give the prescribed action on the two-graph span. -/
def action (S : Module.End ℚ V) : PairChow f ℂ (𝟙 _) →ₗ[ℚ] Module.End ℚ V :=
  (firstDegree - degreeMap).smulRight 1 + degreeMap.smulRight S

theorem graph_action (S : Module.End ℚ V) :
    action S (R 1) = 1 ∧ action S (R τ) = S := by
  rw [τ, graphChowRealization_one, generator_realizes]
  change action S diagonalClass = 1 ∧ action S exchangeClass = S
  simp [action, firstDegree_values.1, firstDegree_values.2, degreeMap_values.1, degreeMap_values.2]

theorem sign_action (S : Module.End ℚ V) : action S (R π) = sign S := by
  rw [π, map_smul, map_sub, map_smul, map_sub, (graph_action S).1, (graph_action S).2, sign]

theorem action_mul (S : Module.End ℚ V) (hs : S * S = 1) (a b c d : ℚ) :
    action S (R ((a • 1 + b • τ) * (c • 1 + d • τ))) =
      action S (R (a • 1 + b • τ)) * action S (R (c • 1 + d • τ)) := by
  have ht : τ * τ = 1 := by rw [← pow_two]; exact generator_sq
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, ht, hs,
    map_add, map_smul, (graph_action S).1, (graph_action S).2]

theorem graphActions :
    action push (R π) = sign push ∧ action swap (R π) = sign swap :=
  ⟨sign_action _, sign_action _⟩

theorem loop_action : action swap (R π) = sign QuadricMonodromy.monodromy := by
  rw [QuadricMonodromy.monodromy_eq_swap, sign_action]

end Crossing

/- The normalized tensor of ruling classes. -/

def tensor : Chow ⊗[ℚ] Chow := (-1 / 2 : ℚ) • (signedRulings ⊗ₜ[ℚ] signedRulings)

theorem exchange_tensor :
    push signedRulings = -signedRulings ∧ TensorProduct.map push push tensor = tensor := by
  have h : push signedRulings = -signedRulings := by
    rw [signedRulings, map_sub, push_second, push_first, neg_sub]
  exact ⟨h, by rw [tensor, map_smul, TensorProduct.map_tmul, h,
    TensorProduct.neg_tmul, TensorProduct.tmul_neg, neg_neg]⟩

def contract : ProductH2 ⊗[ℚ] ProductH2 →ₗ[ℚ] Module.End ℚ ProductH2 :=
  TensorProduct.lift (LinearMap.smulRightₗ.comp
    ((evaluation ProductSpace 2).toLinearMap.flip.comp rulings.toLinearMap))

theorem normalized_tensor :
    contract (TensorProduct.map ordinaryChowCycleClass ordinaryChowCycleClass tensor) = sign swap := by
  rw [tensor, map_smul, TensorProduct.map_tmul, map_smul]
  apply LinearMap.ext
  intro z
  change (-1 / 2 : ℚ) • (evaluation ProductSpace 2 z (rulings delta) • delta) = _
  rw [rulings_delta, evaluation_vanishingCycle, sign_formula]
  module

theorem chow_projector (c : Chow) :
    sign push c = (-test pointMap (ordinaryChowCycleClass c) / 2) • signedRulings := by
  apply ordinaryChowCycleClass_injective
  rw [QuadricResidualTransport.square, QuadricResidualProbe.chow]

theorem projector_square :
    IsIdempotentElem (sign push) ∧ IsIdempotentElem (sign swap) ∧
    (∀ c, ordinaryChowCycleClass (sign push c) = sign swap (ordinaryChowCycleClass c)) ∧
    LinearMap.ker QuadricSpecialization.specialize = LinearMap.range (sign swap) :=
  ⟨QuadricResidualTransport.alg_idempotent, (projections swap_involutive).2.1,
    QuadricResidualTransport.square, QuadricResidualTransport.specialize_comparison.1⟩

/- Actual cycles for the fixed remainder. -/

def source (z : ProductH2) : RulingCycles :=
  cycleSection (test (𝟙 Line) z / 2, test (𝟙 Line) z / 2)

theorem fixed_source (z : ProductH2) : cyclePush (source z) = source z :=
  push_cycleSection _ _

theorem remainder (z : ProductH2) :
    ordinaryChowCycleClass (rationalClassMap (dimensionFunction ℂ) 1 (source z)) =
      z - sign swap z := by
  rw [source, class_cycleSection]
  obtain ⟨⟨a, b⟩, rfl⟩ := coordinateSection_surjective z
  change ordinaryChowCycleClass (fiberChowSection
    (test (𝟙 Line) (a • firstClass + b • secondClass) / 2,
     test (𝟙 Line) (a • firstClass + b • secondClass) / 2)) =
       a • firstClass + b • secondClass - sign swap (a • firstClass + b • secondClass)
  simp only [fiberChowSection, LinearMap.coe_mk, AddHom.coe_mk, InvolutionSplitting.sign_apply, map_add,
    map_smul, ordinaryChowCycleClass_first, ordinaryChowCycleClass_second,
    swap_first, swap_second, test_first, test_second, degree_id, smul_eq_mul, mul_one]
  module

theorem reconstruction (z : ProductH2) :
    ordinaryChowCycleClass (rationalClassMap (dimensionFunction ℂ) 1 (source z) +
      (-test pointMap z / 2) • signedRulings) = z := by
  rw [map_add, remainder, QuadricResidualProbe.chow, sub_add_cancel]

end HodgeConjecture.QuadricProjector
```
