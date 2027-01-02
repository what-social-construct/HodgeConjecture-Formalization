module

public import HodgeConjecture.Correspondence.RulingDivisor
public import HodgeConjecture.Correspondence.PrimePush

/-!
# The moved return class is the transpose of the outgoing incidence

Use the actual symmetry of the pullback before taking the fundamental
class. Both prime divisors and all their charts live on the return product.
No composition law on relative Chow groups is required here.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.Incidence

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeCycles

universe u

namespace RulingMove

variable {Y A B : Scheme.{u}} [IsNoetherian Y] [IsIntegral Y]
  [IsNoetherian A] [IsIntegral A] [IsNoetherian B] [IsIntegral B]
  (k : Type u) [Field k] (q : Y ⟶ Spec (.of k)) [LocallyOfFiniteType q]
  (i : A ⟶ Y) (j : B ⟶ Y) [IsClosedImmersion i] [IsClosedImmersion j]
  (n : ℤ)

local notation "δ" => DimensionFunction.ofLocallyOfFiniteType k Y q

/-- The chart calculation compares the fundamental pushes in their given degree. -/
theorem closedClass_eq
    (hi : ∀ a, DimensionFunction.ofLocallyOfFiniteType k A (i ≫ q) a ≤ n)
    (hj : ∀ b, DimensionFunction.ofLocallyOfFiniteType k B (j ≫ q) b ≤ n)
    (hn : δ (genericPoint Y) = n + 1)
    (pi : supportCodimension (pointSupport Y (i (genericPoint A))) = 1)
    (pj : supportCodimension (pointSupport Y (j (genericPoint B))) = 1)
    (c : Chart (pointSupport Y (i (genericPoint A))) (pointSupport Y (j (genericPoint B))))
    (cover : Covers ⟨_, pi⟩ ⟨_, pj⟩ c) :
    TopChow.closedClass k q i n hi = TopChow.closedClass k q j n hj := by
  let I : PrimeDivisor Y := ⟨_, pi⟩
  let J : PrimeDivisor Y := ⟨_, pj⟩
  have hd : δ (genericPoint Y) - 1 = n := by rw [hn, add_sub_cancel_right]
  rw [TopChow.closedClass_eq_primeClass k q i n hi ((supportDegree_primeDivisor δ I).trans hd),
    TopChow.closedClass_eq_primeClass k q j n hj ((supportDegree_primeDivisor δ J).trans hd)]
  subst n
  exact chow δ I J c cover

end RulingMove

namespace PairOver

open Side RulingMove

variable {S A B : Scheme.{u}} (P : PairOver S)
  (i : A ⟶ pullback (P.map cover) (P.map family))
  (j : B ⟶ pullback (P.map family) (P.map cover))

/-- Transpose the actual closed incidence by exchanging the factors. -/
abbrev transposed := i ≫ (pullbackSymmetry (P.map cover) (P.map family)).hom

variable [IsClosedImmersion i] [IsClosedImmersion j]
  (k : Type u) [Field k] (p : S ⟶ Spec (.of k)) [LocallyOfFiniteType p] (m : ℤ)
  (hi : ∀ a, DimensionFunction.ofLocallyOfFiniteType k A
    (i ≫ P.projection cover family ≫ p) a ≤ m + 1)
  (hj : ∀ b, DimensionFunction.ofLocallyOfFiniteType k B
    (j ≫ P.projection family cover ≫ p) b ≤ m + 1)

include hi in
theorem transposed_bound : ∀ a, DimensionFunction.ofLocallyOfFiniteType k A
    (P.transposed i ≫ P.projection family cover ≫ p) a ≤ m + 1 := by
  have h : P.transposed i ≫ P.projection family cover ≫ p =
      i ≫ P.projection cover family ≫ p := by
    simp only [transposed, projection, Category.assoc, pullbackSymmetry_hom_comp_fst_assoc]
    rw [pullback.condition_assoc]
  simp only [h]
  exact hi

variable [IsNoetherian S] [IsNoetherian A] [IsNoetherian B] [IsIntegral A] [IsIntegral B]
  [IsIntegral (pullback (P.map family) (P.map cover))]

local notation "Y" => (pullback (P.map Side.family) (P.map Side.cover) : Scheme)

/-- On the return product, the moved representative and the geometric
transpose give equal Chow classes before any realization or composition. -/
theorem returning_eq_transpose
    (hn : P.grading k p family cover (genericPoint Y) = m + 1 + 1)
    (pi : supportCodimension (pointSupport Y (P.transposed i (genericPoint A))) = 1)
    (pj : supportCodimension (pointSupport Y (j (genericPoint B))) = 1)
    (c : Chart (pointSupport Y (P.transposed i (genericPoint A)))
      (pointSupport Y (j (genericPoint B))))
    (charts : Covers ⟨_, pi⟩ ⟨_, pj⟩ c) :
    P.returning j k p m hj =
      P.returning (P.transposed i) k p m (P.transposed_bound i k p m hi) :=
  (closedClass_eq k (P.projection family cover ≫ p) (P.transposed i) j (m + 1)
    (P.transposed_bound i k p m hi) hj hn pi pj c charts).symm

end PairOver
end HodgeConjecture.Incidence
