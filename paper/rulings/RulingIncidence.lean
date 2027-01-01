module

public import RulingPairing
public import HodgeConjecture.Correspondence.Examples.SplitProductGeometry
public import HodgeConjecture.Geometry.SplitDoubleCover
public import HodgeConjecture.Realization.Chow.Examples.SplitChowAction
public import HodgeConjecture.Realization.Chow.SplitDoubleCover
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Base change of the split two-point scheme

The two summands of X ⨿ X lie over the actual rational points of the
split cover, in the order false and true.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.RulingDegree

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SplitPointGeometry

variable (k : Type) [Field k] {X : Scheme} (p : X ⟶ Spec (.of k))

private def copies (X : Scheme) : Cofan (fun _ : Bool ↦ X) :=
  Cofan.mk (X ⨿ X) (fun i ↦ if i then coprod.inr else coprod.inl)

private def copiesColimit (X : Scheme) : IsColimit (copies X) := by
  refine Cofan.IsColimit.mk _ (fun s ↦ coprod.desc (s.inj false) (s.inj true)) ?_ ?_
  · rintro s (_ | _)
    · exact coprod.inl_desc _ _
    · exact coprod.inr_desc _ _
  · intro s m hm
    apply coprod.hom_ext
    · rw [coprod.inl_desc]
      exact hm false
    · rw [coprod.inr_desc]
      exact hm true

/-- The fold and the two labelled maps form a cartesian square. -/
theorem mixed_square :
    IsPullback (SplitDoubleCover.fold X)
      (coprod.desc (p ≫ pointInclusion k Bool false) (p ≫ pointInclusion k Bool true))
      p (toBase k Bool) := by
  let a : Cofan (fun _ : Bool ↦ Spec (.of k)) :=
    Cofan.mk (scheme k Bool) (pointInclusion k Bool)
  have ha : Nonempty (IsColimit a) := by
    apply (Cofan.nonempty_isColimit_iff_isIso_sigmaDesc _).mpr
    exact inferInstanceAs (IsIso (sigmaSpec (fun _ : Bool ↦ CommRingCat.of k)))
  have h := IsUniversalColimit.isPullback_of_isColimit_left
    (FinitaryPreExtensive.isUniversal_finiteCoproducts ha.some)
    (fun _ ↦ 𝟙 (Spec (.of k))) (toBase k Bool) p
    (fun _ ↦ 𝟙 X) (fun _ ↦ p) (fun _ ↦ IsPullback.id_horiz p)
    (copiesColimit X) (fun i ↦ pointInclusion_toBase k Bool i)
  exact h

/-- The two copies identify with the actual mixed fiber product. -/
def mixedIso : X ⨿ X ≅ pullback p (toBase k Bool) :=
  (mixed_square k p).isoPullback

end HodgeConjecture.RulingDegree

/-!
## The two-sheet incidence on a split quadric

Use the ordinary Chow group of the actual disjoint union for the mixed
space. On the square of the sheets, inverse Chow coordinates assemble
the component degrees. This is a construction for this pair of schemes.
-/

namespace HodgeConjecture.RulingDegree

open AlgebraicGeometry ProjectiveLineProductChow SplitDoubleCoverChow
open SplitChowCorrespondence

variable (k : Type) [Field k]

local notation "π" => projectiveLineProductStructureMorphism k
local notation "D₁" => firstZeroRationalChowClass k
local notation "D₂" => secondZeroRationalChowClass k
local notation "M" => matrixAlgEquiv k Bool

abbrev Mixed := CoverChow k π 1

/-- The two actual open restrictions recover the sheet classes. -/
def sheet (C : Mixed k) (i : Bool) : Divisors k :=
  if i then (chowEquiv k π 1 C).2 else (chowEquiv k π 1 C).1

/-- Sum on the two closed components. -/
def pack (x y : Divisors k) : Mixed k := (chowEquiv k π 1).symm (x,y)

theorem pack_eq (x y : Divisors k) :
    pack k x y = leftPush k π 1 x + rightPush k π 1 y := rfl

@[simp] theorem left (x y : Divisors k) : sheet k (pack k x y) false = x := by
  simp [sheet, pack]

@[simp] theorem right (x y : Divisors k) : sheet k (pack k x y) true = y := by
  simp [sheet, pack]

theorem trace (x y : Divisors k) : actualPush k π 1 (pack k x y) = x + y := by
  rw [actualPush_eq_sum, pack, LinearEquiv.apply_symm_apply]

def unsigned : Mixed k := pack k D₁ D₂

def signed : Mixed k := pack k (D₂ - D₁) (D₁ - D₂)

theorem signed_trace : actualPush k π 1 (signed k) = 0 := by
  rw [signed, trace]
  abel

/-- The composite Vᵗ U, defined on the actual Chow group of sheet pairs
by the degrees on the four disjoint middle quadrics. -/
def composite (U V : Mixed k) : EndAlgebra k Bool :=
  (M).symm (fun j i ↦ pairing k (sheet k U i) (sheet k V j))

theorem entry (U V : Mixed k) (i j : Bool) :
    M (composite k U V) j i = pairing k (sheet k U i) (sheet k V j) := by
  rw [composite, AlgEquiv.apply_symm_apply]

/-- The graph of exchange is forced by the four geometric readings. -/
theorem unsigned_gram :
    composite k (unsigned k) (unsigned k) = ofSplitSpan k Bool id Bool.not := by
  apply (M).injective
  ext j i
  rw [entry, matrixAlgEquiv_ofSplitSpan, FiniteSpanMatrix.matrix_apply]
  cases i <;> cases j <;> simp [unsigned]

/-- The signed incidence has Gram class -4 times the sign projector. -/
theorem signed_gram :
    composite k (signed k) (signed k) =
      (-4 : ℚ) • ((1 / 2 : ℚ) • (1 - ofSplitSpan k Bool id Bool.not)) := by
  apply (M).injective
  ext j i
  rw [entry, map_smul, map_smul, map_sub, map_one, Matrix.smul_apply,
    Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, matrixAlgEquiv_ofSplitSpan,
    FiniteSpanMatrix.matrix_apply]
  cases i <;> cases j <;> norm_num [signed]

/-- Contract a divisor against both sheets and push the weighted class
down the actual finite fold. -/
def contract (U : Mixed k) (c : Divisors k) : Divisors k :=
  actualPush k π 1 (pack k
    (pairing k (sheet k U false) c • sheet k U false)
    (pairing k (sheet k U true) c • sheet k U true))

def correction (c : Divisors k) : Divisors k :=
  (-1 / 4 : ℚ) • contract k (signed k) c

theorem correction_eq (c : Divisors k) :
    correction k c = (-1 / 2 : ℚ) • (pairing k (D₂ - D₁) c • (D₂ - D₁)) := by
  rw [correction, contract, trace, signed, left, right, ← neg_sub D₂ D₁,
    map_neg, LinearMap.neg_apply, neg_smul, smul_neg, neg_neg]
  module

theorem correction_signed : correction k (D₂ - D₁) = D₂ - D₁ := by
  rw [correction_eq, signed_square]
  module

theorem correction_hyperplane : correction k (D₁ + D₂) = 0 := by
  rw [correction_eq]
  simp

theorem correction_idem (c : Divisors k) :
    correction k (correction k c) = correction k c := by
  rw [correction_eq, correction_eq, map_smul, map_smul, signed_square]
  simp only [smul_eq_mul, smul_smul]
  congr 1
  ring

end HodgeConjecture.RulingDegree

/-!
## Action of the mixed classes and the normalized retraction

On the way to the quadric we use finite pushforward of the weighted
incidence. On the way back we take the two projection pairings.
-/

namespace HodgeConjecture.RulingDegree

open AlgebraicGeometry SplitDoubleCoverChow SplitChowCorrespondence
open SplitZeroCycles (chowCoordinates)

variable (k : Type) [Field k]

abbrev Sheets := SplitZeroCycles.Chow k Bool ℚ

local notation "coordinates" => chowCoordinates k Bool ℚ
local notation "π" => projectiveLineProductStructureMorphism k

def forward (U : Mixed k) (x : Sheets k) : Divisors k :=
  actualPush k π 1 (pack k
    (coordinates x false • sheet k U false) (coordinates x true • sheet k U true))

def backward (V : Mixed k) (c : Divisors k) : Sheets k :=
  (coordinates).symm (fun j ↦ pairing k (sheet k V j) c)

theorem coordinates_backward (V : Mixed k) (c : Divisors k) (j : Bool) :
    coordinates (backward k V c) j = pairing k (sheet k V j) c := by
  rw [backward, LinearEquiv.apply_symm_apply]

/-- The Chow composite on the sheet square acts by the two geometric maps. -/
theorem composite_action (U V : Mixed k) (x : Sheets k) :
    action k (composite k U V) x = backward k V (forward k U x) := by
  apply (coordinates).injective
  funext j
  rw [chowCoordinates_action, coordinates_backward, forward, trace]
  change (matrixAlgEquiv k Bool (composite k U V)).mulVec _ _ = _
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_bool, entry, map_add, map_smul, smul_eq_mul]
  rw [symmetry k (sheet k V j) (sheet k U false), symmetry k (sheet k V j) (sheet k U true)]
  ring

theorem unsigned_action (x : Sheets k) :
    backward k (unsigned k) (forward k (unsigned k) x) =
      action k (ofSplitSpan k Bool id Bool.not) x := by
  rw [← composite_action, unsigned_gram]

theorem contract_eq (U : Mixed k) (c : Divisors k) :
    contract k U c = forward k U (backward k U c) := by
  rw [forward, coordinates_backward, coordinates_backward, contract]

theorem forward_smul (U : Mixed k) (r : ℚ) (x : Sheets k) :
    forward k U (r • x) = r • forward k U x := by
  rw [forward, forward, trace, trace]
  simp only [map_smul, Pi.smul_apply, smul_eq_mul, smul_add, smul_smul]

theorem backward_smul (U : Mixed k) (r : ℚ) (c : Divisors k) :
    backward k U (r • c) = r • backward k U c := by
  apply (coordinates).injective
  funext j
  rw [map_smul, Pi.smul_apply, coordinates_backward, coordinates_backward, map_smul]

/-- No divisions in the coefficient field k. All scalars are rational. -/
def retraction (c : Divisors k) : Sheets k :=
  (-1 / 4 : ℚ) • backward k (signed k) c

def minus : EndAlgebra k Bool := (1 / 2 : ℚ) • (1 - ofSplitSpan k Bool id Bool.not)

theorem retraction_forward (x : Sheets k) :
    retraction k (forward k (signed k) x) = action k (minus k) x := by
  rw [retraction, ← composite_action, signed_gram]
  apply (coordinates).injective
  rw [map_smul, chowCoordinates_action, chowCoordinates_action]
  change (-1 / 4 : ℚ) • (matrixAlgEquiv k Bool ((-4 : ℚ) • minus k)).mulVec _ =
    (matrixAlgEquiv k Bool (minus k)).mulVec _
  rw [map_smul, Matrix.smul_mulVec]
  module

theorem forward_retraction (c : Divisors k) :
    forward k (signed k) (retraction k c) = correction k c := by
  rw [retraction, forward_smul, correction, contract_eq]

end HodgeConjecture.RulingDegree
