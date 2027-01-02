module

public import HodgeConjecture.Correspondence.GenericSheets
public import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Convolution on the rational top Chow group of the double cover

To compute the coefficient of U followed by V at (x,y), the two middle
sheets are x and its transform. This formula is defined on the original
relative square. Splitting fields are only needed to verify the laws.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.Incidence.RulingCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeCycles Sheets

universe u

variable {S T : Scheme.{u}} [IsNoetherian S]
  {k : Type u} [Field k] {p : S ⟶ Spec (.of k)} [LocallyOfFiniteType p]
  {π : T ⟶ S} [IsFinite π] {m : ℤ} (D : RulingCover k p π m)

attribute [local instance] squareNoetherian

local notation "δ" => DimensionFunction.ofLocallyOfFiniteType k S p
local notation "γ" => grading k p π
local notation "W" => pullback π π
local notation "H" => Chow k p π m

/-- Evaluate at the image of a point under a morphism of the square over S. -/
def sample (e : W ⟶ W) (he : e ≫ squareMap π = squareMap π)
    (w : (W : Scheme)) (hw : γ w = m) : H →ₗ[ℚ] ℚ :=
  TopChow.atPoint γ m D.top (e w) (by
    have hew : squareMap π (e w) = squareMap π w := congrArg (fun f ↦ f w) he
    rw [degree, hew, ← degree (p := p), hw])

theorem sample_pair (e : W ⟶ W) (he : e ≫ squareMap π = squareMap π)
    (s : S) (h : δ s = m) (i j r t : Bool)
    (eq : (D.split s h).pair i j ≫ e = (D.split s h).pair r t) :
    D.sample e he ((D.split s h).pair i j default) (by rw [degree, pair_over, h]) =
      D.entry s h r t := by
  have hx : e ((D.split s h).pair i j default) = (D.split s h).pair r t default :=
    congrArg (fun f ↦ f default) eq
  simp only [sample, entry, hx]

/-- Keep the first leg and replace the second by its prescribed image. -/
def along (g : T ⟶ T) (hg : g ≫ π = π) : W ⟶ W :=
  pullback.fst π π ≫ GraphPoint.embedding π g hg

omit [AlgebraicGeometry.IsNoetherian S] [IsFinite π] in
theorem along_over (g : T ⟶ T) (hg : g ≫ π = π) :
    along g hg ≫ squareMap π = squareMap π := by
  simp [along, squareMap]

def changeFirst : W ⟶ W :=
  pullback.lift (pullback.fst π π ≫ D.swap) (pullback.snd π π)
    (by rw [Category.assoc, D.over, pullback.condition])

omit [AlgebraicGeometry.IsNoetherian S] [IsFinite π] in
theorem changeFirst_over : D.changeFirst ≫ squareMap π = squareMap π := by
  simp [changeFirst, squareMap, D.over]

/-- In diagram order U followed by V. No choice of splitting field enters. -/
def convolution (U V : H) : H :=
  D.assemble fun w hw ↦
    D.sample _ (along_over (𝟙 T) (Category.id_comp π)) w hw U *
      TopChow.atPoint γ m D.top w hw V +
    D.sample _ (along_over D.swap D.over) w hw U *
      D.sample _ D.changeFirst_over w hw V

theorem entry_convolution (s : S) (h : δ s = m) (i j : Bool) (U V : H) :
    D.entry s h i j (D.convolution U V) =
      ∑ r : Bool, D.entry s h i r U * D.entry s h r j V := by
  have ea : (D.split s h).pair i j ≫ along (𝟙 T) (Category.id_comp π) =
      (D.split s h).pair i i := by
    apply pullback.hom_ext <;> simp [Sheets.pair, along]
  have eb : (D.split s h).pair i j ≫ along D.swap D.over =
      (D.split s h).pair i (!i) := by
    apply pullback.hom_ext <;> simp [Sheets.pair, along, D.exchange]
  have ec : (D.split s h).pair i j ≫ D.changeFirst =
      (D.split s h).pair (!i) j := by
    apply pullback.hom_ext <;> simp [Sheets.pair, changeFirst, D.exchange]
  rw [convolution, entry_assemble,
    D.sample_pair _ (along_over _ _) s h i j i i ea,
    D.sample_pair _ (along_over _ _) s h i j i (!i) eb,
    D.sample_pair _ D.changeFirst_over s h i j (!i) j ec, Fintype.sum_bool]
  change D.entry s h i i U * D.entry s h i j V +
    D.entry s h i (!i) U * D.entry s h (!i) j V = _
  cases i <;> first | rfl | exact add_comm _ _

theorem entry_exchange_left (U : H) (s : S) (h : δ s = m) (i j : Bool) :
    D.entry s h i j (D.convolution D.exchangeGraph U) = D.entry s h (!i) j U := by
  rw [entry_convolution, Fintype.sum_bool]
  cases i <;> simp [entry_exchange]

theorem diagonal_left (U : H) : D.convolution D.diagonal U = U := by
  apply D.ext
  intro s h i j
  simp [entry_convolution, entry_diagonal]

theorem diagonal_right (U : H) : D.convolution U D.diagonal = U := by
  apply D.ext
  intro s h i j
  simp [entry_convolution, entry_diagonal]

theorem associative (U V Z : H) :
    D.convolution (D.convolution U V) Z = D.convolution U (D.convolution V Z) := by
  apply D.ext
  intro s h i j
  simp only [entry_convolution, Fintype.sum_bool]
  ring

/-- Rational bilinearity of the geometric coefficient formula. -/
def product : H →ₗ[ℚ] H →ₗ[ℚ] H := by
  refine LinearMap.mk₂ ℚ D.convolution ?_ ?_ ?_ ?_
  all_goals
    intros
    apply D.ext
    intro s h i j
    simp only [entry_convolution, Fintype.sum_bool, map_add, map_smul, smul_eq_mul]
    ring

theorem exchange_square : D.convolution D.exchangeGraph D.exchangeGraph = D.diagonal := by
  apply D.ext
  intro s h i j
  rw [entry_convolution, Fintype.sum_bool, entry_diagonal]
  cases i <;> cases j <;> simp [entry_exchange]

def negative : H := (1 / 2 : ℚ) • (D.diagonal - D.exchangeGraph)
def positive : H := (1 / 2 : ℚ) • (D.diagonal + D.exchangeGraph)

theorem complementary :
    D.convolution D.negative D.negative = D.negative ∧
    D.convolution D.positive D.positive = D.positive ∧
    D.convolution D.positive D.negative = 0 ∧
    D.convolution D.negative D.positive = 0 ∧
    D.positive + D.negative = D.diagonal := by
  have h₁ (U : H) : D.product D.diagonal U = U := D.diagonal_left U
  have h₂ (U : H) : D.product U D.diagonal = U := D.diagonal_right U
  have h₃ : D.product D.exchangeGraph D.exchangeGraph = D.diagonal := D.exchange_square
  change D.product D.negative D.negative = D.negative ∧
    D.product D.positive D.positive = D.positive ∧
    D.product D.positive D.negative = 0 ∧
    D.product D.negative D.positive = 0 ∧ _
  simp only [positive, negative, map_smul, map_add, map_sub, LinearMap.smul_apply,
    LinearMap.add_apply, LinearMap.sub_apply, h₁, h₂, h₃]
  exact ⟨by module, by module, by module, by module, by module⟩

/-- Independence of the chosen splitting fields and numbering of sheets.
Only the action of the deck morphism itself enters the operation. -/
theorem convolution_eq (E : RulingCover k p π m) (h : D.swap = E.swap) (U V : H) :
    D.convolution U V = E.convolution U V := by
  cases D
  cases E
  simp only at h
  subst_vars
  rfl

end HodgeConjecture.Incidence.RulingCover
