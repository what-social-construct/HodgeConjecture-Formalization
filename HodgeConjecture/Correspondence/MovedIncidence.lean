module

public import HodgeConjecture.Correspondence.RulingImage
public import HodgeConjecture.Correspondence.RulingIntersection
public import HodgeConjecture.Correspondence.GenericIncidence

/-!
# A moved pair of actual incidence cycles

Use the fundamental cycles of two closed incidences, with the second
chosen independently. The outer projection of their fiber product over
the family is computed on the original finite square. Comparing with a
relative composition law requires its proper-intersection rule.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeCycles

universe u v

namespace SchemeCycles.TopChow

variable {Z Y : Scheme.{u}} [IsNoetherian Z] [IsReduced Z] [IsNoetherian Y]
  (k : Type u) [Field k] (q : Y ⟶ Spec (.of k)) [LocallyOfFiniteType q]
  (e : Z ⟶ Y) [IsClosedImmersion e] (n : ℤ)

local notation "δ" => DimensionFunction.ofLocallyOfFiniteType k Y q
local notation "γ" => DimensionFunction.ofLocallyOfFiniteType k Z (e ≫ q)

/-- The push of a fundamental cycle into an ambient space which can
have higher dimension. -/
def closedClass (h : ∀ z, γ z ≤ n) : RationalChowGroup δ n := by
  let z := fundamental γ n h
  refine rationalClassMap δ n ⟨finitePushforward ℚ e z.val, ?_⟩
  rw [finitePushforward_eq_closedImmersionPushforward]
  apply closedImmersionPushforward_mem_cyclesOfDegree ℚ γ δ e n _ z.property
  intro V
  rw [supportDegree, ambientGenericPoint_closedImageSubscheme, supportDegree,
    DimensionFunction.ofLocallyOfFiniteType_apply_of_isFinite k q e]

theorem closedClass_top (h : ∀ y, δ y ≤ n) :
    closedClass k q e n (FiniteBoundary.degree_le k q e n h) =
      rationalClassMap δ n (pushReduced k q e n h) := by
  unfold closedClass
  apply congrArg (rationalClassMap δ n)
  apply Subtype.ext
  exact (pushReduced_val k q e n h).symm

end SchemeCycles.TopChow

namespace Incidence.PairOver

open Side

variable {S A B : Scheme.{u}} (P : PairOver S)
  (i : A ⟶ pullback (P.map cover) (P.map family))
  (j : B ⟶ pullback (P.map family) (P.map cover))

abbrev middleLeft := i ≫ pullback.snd (P.map cover) (P.map family)
abbrev middleRight := j ≫ pullback.fst (P.map family) (P.map cover)

abbrev meeting := pullback (P.middleLeft i) (P.middleRight j)

/-- Intersect over the middle variety, then remember the two outer
labels. There is no condition on these labels in this definition. -/
def endpoints : P.meeting i j ⟶ pullback (P.map cover) (P.map cover) :=
  pullback.lift
    (pullback.fst _ _ ≫ i ≫ pullback.fst _ _)
    (pullback.snd _ _ ≫ j ≫ pullback.snd _ _)
    (by
      have h := pullback.condition (f := P.middleLeft i) (g := P.middleRight j)
      simp only [middleLeft, middleRight] at h
      simp only [Category.assoc]
      rw [pullback.condition (f := P.map cover) (g := P.map family),
        ← pullback.condition (f := P.map family) (g := P.map cover)]
      simpa only [Category.assoc] using congrArg (fun l ↦ l ≫ P.map family) h)

variable [IsNoetherian S] [IsReduced (P.space cover)]
  (k : Type u) [Field k] (p : S ⟶ Spec (.of k)) [LocallyOfFiniteType p]
  (m : ℤ) (D : RulingCover k p (P.map cover) m)
  (𝒰 : (P.space cover).OpenCover.{v})
  (charts : MovedRuling.Charts (P.endpoints i j) D.swap 𝒰)

/-- Push the fundamental cycle of the scheme-theoretic meeting.
The closed immersion and reducedness follow from the charts. -/
def movedProduct : P.Global k p m 1 cover cover := by
  let e := P.endpoints i j
  letI := MovedRuling.closed e D.swap D.over 𝒰 charts
  letI := FiniteBoundary.noetherian_of_finite e
  letI := MovedRuling.reduced_of_cover e D.swap 𝒰 charts
  exact TopChow.closedClass k (Sheets.squareMap (P.map cover) ≫ p) e m
    (FiniteBoundary.degree_le _ _ _ _ D.top)

/-- The direct intersection calculation requires no supplied
composition law and no pairing matrix. -/
theorem movedProduct_eq :
    P.movedProduct i j k p m D 𝒰 charts = D.exchangeGraph := by
  let e := P.endpoints i j
  let := MovedRuling.closed e D.swap D.over 𝒰 charts
  let := FiniteBoundary.noetherian_of_finite e
  let := MovedRuling.reduced_of_cover e D.swap 𝒰 charts
  exact (TopChow.closedClass_top k (Sheets.squareMap (P.map cover) ≫ p) e m D.top).trans
    (MovedRuling.image_exchange e 𝒰 k p m D charts)

variable [IsNoetherian A] [IsNoetherian B] [IsReduced A] [IsReduced B]
  [IsClosedImmersion i] [IsClosedImmersion j]
  (hi : ∀ a, DimensionFunction.ofLocallyOfFiniteType k A
    (i ≫ P.projection cover family ≫ p) a ≤ m + 1)
  (hj : ∀ b, DimensionFunction.ofLocallyOfFiniteType k B
    (j ≫ P.projection family cover ≫ p) b ≤ m + 1)

def outgoing : P.Global k p m 1 cover family :=
  TopChow.closedClass k (P.projection cover family ≫ p) i (m + 1) hi

def returning : P.Global k p m 1 family cover :=
  TopChow.closedClass k (P.projection family cover ≫ p) j (m + 1) hj

/-- For a composition law satisfying the graph and proper-intersection
formulas for this pair, the projector cuts out the sign summand.
There is no assertion that the moved incidence equals the transpose. -/
theorem surface_of_moved
    (c : Composition (P.Global k p m 1))
    (action : P.ExchangeAction k p m D c)
    (proper : c.mul (P.outgoing i k p m hi) (P.returning j k p m hj) =
      P.movedProduct i j k p m D 𝒰 charts) :
    let I := P.outgoing i k p m hi
    let J := P.returning j k p m hj
    let e := -c.mul J (c.mul D.negative I)
    c.mul I J = D.exchangeGraph ∧ c.mul D.negative D.negative = D.negative ∧
      c.mul e e = e ∧
      (∃ v : Factor (⟨cover⟩ : c.Object) ⟨family⟩, v.p = D.negative ∧
        v.projector = e ∧ Nonempty (v.source ≅ v.target)) := by
  intro I J
  apply P.surface_of_generic k p m D c action I J
  intro s hs r t
  have h : c.mul I J = D.exchangeGraph :=
    proper.trans (P.movedProduct_eq i j k p m D 𝒰 charts)
  rw [h, D.entry_exchange]

end Incidence.PairOver
end HodgeConjecture
