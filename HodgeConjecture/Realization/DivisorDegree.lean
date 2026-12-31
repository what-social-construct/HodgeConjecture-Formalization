module

public import HodgeConjecture.Realization.DivisorComponent

/-!
# Coefficient sums on the original carrier of a principal relation

Closed pushforward preserves the sum of integral coefficients. Passing to
rational coefficients and indexing by homogeneous supports casts that sum
to the rationals. For zero-cycles over ℂ this reduces the degree condition
to the integral principal divisor on the curve itself.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.GeometricHodge

open AlgebraicGeometry CategoryTheory SchemeCycles AmbientCycleClass

variable {X : Scheme.{0}}

private theorem sum_pushforward {Y : Scheme.{0}} (f : X ⟶ Y) [IsClosedImmersion f]
    (c : Cycles X ℤ) :
    (closedImmersionPushforward ℤ f c).sum (fun _ m ↦ m) = c.sum (fun _ m ↦ m) := by
  rw [closedImmersionPushforward, Finsupp.linearCombination_apply,
    Finsupp.sum_sum_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
  apply Finsupp.sum_congr
  intro Z _
  simp [closedImageCycle, fundamentalCycle, Finsupp.smul_single]

private theorem sum_rationalize {δ : DimensionFunction X} {n : ℤ}
    (c : cyclesOfDegree ℤ δ n) :
    (coefficients δ n (cyclesOfDegreeRationalize δ n c)).sum (fun _ q ↦ q) =
      ((c.val.sum (fun _ m ↦ m) : ℤ) : ℚ) := by
  let z := cyclesOfDegreeRationalize δ n c
  have he : (coefficients δ n z).sum (fun _ q ↦ q) = z.val.sum (fun _ q ↦ q) :=
    Finsupp.sum_subtypeDomain_index (p := fun W ↦ supportDegree δ W = n)
      (v := z.val) (h := fun _ q ↦ q) (fun _ hi ↦ z.property hi)
  rw [he]
  change (Finsupp.mapRange (fun m : ℤ ↦ (m : ℚ)) Int.cast_zero c.val).sum (fun _ q ↦ q) = _
  rw [Finsupp.sum_mapRange_index (fun _ ↦ rfl)]
  simp only [Finsupp.sum, Int.cast_sum]

/-- Summing the rational coefficients of the ambient relation is the
same as summing the integral coefficients on the carrier and then casting. -/
theorem divisor_degree_eq [IsNoetherian X] {δ : DimensionFunction X} {n : ℤ}
    (b : PrincipalRelationData δ n) :
    letI := b.1.val.property
    let c := coefficients _ _ (divisor _ _ b)
    let q := principalDivisor b.1.val.val.subscheme b.2
    ∑ i ∈ c.support, c i = ((∑ j ∈ q.support, q j : ℤ) : ℚ) := by
  let := b.1.val.property
  exact (sum_rationalize (principalRelation δ n b)).trans
    (congrArg (fun m : ℤ ↦ (m : ℚ)) (sum_pushforward b.1.val.val.subschemeι
      (principalDivisor b.1.val.val.subscheme b.2)))

end HodgeConjecture.GeometricHodge
