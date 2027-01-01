module

public import HodgeConjecture.Correspondence.Composition
public import HodgeConjecture.Cycles.TopRestriction

/-!
# Incidence extension on the actual relative Chow groups

Fix two schemes over S and an open in S. Use dimension m on the cover
square, m + q on either incidence space and m + 2q on the family square.
Restriction is the existing map on rational Chow quotients. Composition
and its compatibility with restriction remain geometric inputs.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.Incidence

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeCycles

universe u

inductive Side
  | cover
  | family

open Side

/-- Finiteness is used on the cover alone. -/
structure PairOver (S : Scheme.{u}) where
  space : Side → Scheme.{u}
  map : ∀ i, space i ⟶ S
  ft : ∀ i, LocallyOfFiniteType (map i)
  qc : ∀ i, QuasiCompact (map i)
  finite : IsFinite (map cover)

attribute [instance] PairOver.ft PairOver.qc PairOver.finite

namespace PairOver

variable {S : Scheme.{u}} [IsNoetherian S] (k : Type u) [Field k]
  (p : S ⟶ Spec (.of k)) [LocallyOfFiniteType p] (P : PairOver S)
  (U : S.Opens) (m q : ℤ)

abbrev projection (i j : Side) :
    pullback (P.map i) (P.map j) ⟶ S :=
  pullback.fst (P.map i) (P.map j) ≫ P.map i

def degree : Side → Side → ℤ
  | cover, cover => m
  | family, family => m + 2 * q
  | _, _ => m + q

abbrev grading (i j : Side) :=
  DimensionFunction.ofLocallyOfFiniteType k _ (P.projection i j ≫ p)

abbrev inclusion (i j : Side) := (P.projection i j ⁻¹ᵁ U).ι

instance noetherian (i j : Side) : IsNoetherian (pullback (P.map i) (P.map j)) where
  toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian (P.projection i j)
  toCompactSpace := QuasiCompact.compactSpace_of_compactSpace (P.projection i j)

abbrev Global (i j : Side) := RationalChowGroup (P.grading k p i j) (degree m q i j)

abbrev OverOpen (i j : Side) :=
  letI := openImmersion_isNoetherian (P.inclusion U i j)
  RationalChowGroup ((P.grading k p i j).comapOpenImmersion (P.inclusion U i j))
    (degree m q i j)

def restrict (i j : Side) : P.Global k p m q i j →ₗ[ℚ] P.OverOpen k p U m q i j :=
  rationalChowOpenRestriction (P.grading k p i j) (P.inclusion U i j) (degree m q i j)

/-- There is no loss of information in the top parameter degree. -/
theorem cover_bijective
    (hS : ∀ s : S, DimensionFunction.ofLocallyOfFiniteType k S p s ≤ m)
    (hd : Dense (U : Set S)) :
    Function.Bijective (P.restrict k p U m q cover cover) :=
  FiniteBoundary.product_restriction_bijective k p (P.map cover) U m hS hd

/-- The mixed restriction maps need only be surjective. -/
theorem restrict_surjective (i j : Side) :
    Function.Surjective (P.restrict k p U m q i j) :=
  rationalChowOpenRestriction_surjective _ _ _

variable (c : Composition (P.Global k p m q))
  (d : Composition (P.OverOpen k p U m q))
  (h : c.Compatible d (P.restrict k p U m q))

include h in
/-- Extend the two incidence classes and normalize on the finite square.
The identities use no injectivity on the family square. -/
theorem extend_factor
    (hS : ∀ s : S, DimensionFunction.ofLocallyOfFiniteType k S p s ≤ m)
    (hd : Dense (U : Set S)) (w : Factor (⟨cover⟩ : d.Object) ⟨family⟩) :
    ∃ v : Factor (⟨cover⟩ : c.Object) ⟨family⟩,
      P.restrict k p U m q cover cover v.p = w.p ∧
      P.restrict k p U m q cover family v.A = w.A ∧
      P.restrict k p U m q family cover v.B = w.B ∧
      P.restrict k p U m q family family v.projector = w.projector ∧
      (∀ t, P.restrict k p U m q cover cover t = w.p → t = v.p) ∧
      Nonempty (v.source ≅ v.target) :=
  Incidence.extend (T := (⟨cover⟩ : c.Object)) (X := ⟨family⟩)
    (c.restrict d _ h) w (P.cover_bijective k p U m q hS hd)
    (P.restrict_surjective k p U m q cover family)
    (P.restrict_surjective k p U m q family cover)

/-- For a quadric surface bundle the incidence of a ruling on each
sheet has transpose composite equal to exchange. It suffices to know
this on the open. The formula uses the chosen global incidences. -/
theorem surface_extension
    (c : Composition (P.Global k p m 1))
    (d : Composition (P.OverOpen k p U m 1))
    (compatible : c.Compatible d (P.restrict k p U m 1))
    (hS : ∀ s : S, DimensionFunction.ofLocallyOfFiniteType k S p s ≤ m)
    (hd : Dense (U : Set S))
    (τ : P.Global k p m 1 cover cover) (I : P.Global k p m 1 cover family)
    (J : P.Global k p m 1 family cover)
    (inv : let t := P.restrict k p U m 1 cover cover τ
           d.mul t t = d.diag cover)
    (gram : d.mul (P.restrict k p U m 1 cover family I)
        (P.restrict k p U m 1 family cover J) = P.restrict k p U m 1 cover cover τ) :
    let pMinus := (1 / 2 : ℚ) • (c.diag cover - τ)
    let e := -c.mul J (c.mul pMinus I)
    c.mul I J = τ ∧ c.mul pMinus pMinus = pMinus ∧ c.mul e e = e ∧
      (∃ v : Factor (⟨cover⟩ : c.Object) ⟨family⟩, v.p = pMinus ∧ v.projector = e ∧
        Nonempty (v.source ≅ v.target)) ∧
      P.restrict k p U m 1 family family e =
        -d.mul (P.restrict k p U m 1 family cover J)
          (d.mul ((1 / 2 : ℚ) • (d.diag cover - P.restrict k p U m 1 cover cover τ))
            (P.restrict k p U m 1 cover family I)) := by
  intro pMinus e
  have inj := (P.cover_bijective k p U m 1 hS hd).injective
  have ht : c.mul τ τ = c.diag cover := by
    apply inj
    rw [compatible.mul, compatible.diag]
    exact inv
  have he : c.mul I J = τ := by
    apply inj
    rw [compatible.mul]
    exact gram
  let v := Incidence.surface (T := (⟨cover⟩ : c.Object)) (X := ⟨family⟩) τ ht I J he
  have hv : v.projector = e :=
    surface_projector (T := (⟨cover⟩ : c.Object)) (X := ⟨family⟩) τ ht I J he
  refine ⟨he, v.idem, ?_, ⟨v, rfl, hv, ⟨v.summandIso⟩⟩, ?_⟩
  · rw [← hv]
    exact v.projector_idem
  · dsimp only [e, pMinus]
    rw [map_neg, compatible.mul, compatible.mul, map_smul, map_sub, compatible.diag]

end PairOver

end HodgeConjecture.Incidence
