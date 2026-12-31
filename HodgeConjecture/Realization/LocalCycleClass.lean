module

public import HodgeConjecture.Realization.CycleResidues
public import HodgeConjecture.Realization.CycleIntersections
public import HodgeConjecture.Realization.Betti.ComponentRestriction

@[expose] public section

/-!
# Componentwise construction of an ambient cycle class

The pairwise intersections of distinct components have lower dimension.
After removing them, a single complement class must match the prescribed
multiplicity on each separated piece. For descent, only the absolute
images of classes supported on the crossings need to vanish.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace HodgeConjecture.AmbientCycleClass

open AlgebraicGeometry CategoryTheory SchemeCycles OpenCycleClass SingularSupports

variable {Y : Scheme.{0}} (p : Y ⟶ Spec (.of ℂ)) (δ : DimensionFunction Y) (n : ℤ)

/-- The lower-support vanishing needed in a single Betti degree. -/
def LowerVanishing (m : ℕ) : Prop :=
  ∀ D : Set Y, IsClosed D → (∀ y ∈ D, δ y < n) →
    Subsingleton (Supported _ (pointsOver p D) m)

/-- In the bottom degree (in particular, zero for the structural grading)
there are no lower supports to check, in any cohomological degree. -/
theorem lowerVanishing_of_bound (hb : ∀ y, n ≤ δ y) (m : ℕ) :
    LowerVanishing p δ n m := by
  intro D _ hD
  have he : pointsOver p D = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro x ⟨t, ht⟩
    exact (hb _).not_gt (hD _ ht)
  rw [he]
  exact ModuleCat.isZero_iff_subsingleton.mp (empty_isZero _ _)

theorem pointsOver_subset (W : IntegralClosedSubscheme Y) (D : Set Y)
    (h : D ⊆ W.val.support) : pointsOver p D ⊆ complexSupport p W :=
  fun _ ⟨t, ht⟩ ↦ ⟨t, h ht⟩

section Components

variable (c : cyclesOfDegree ℚ δ n)

/-- Index only the nonzero coefficients of this representative. -/
abbrev Term := ↥(coefficients δ n c).support

abbrev carrier (i : Term δ n c) := complexSupport p i.val.val

def crossings : Set Y :=
  intersections (fun i : Term δ n c ↦ i.val.val)

theorem crossings_lt : ∀ y ∈ crossings δ n c, δ y < n :=
  intersections_lt δ n (fun i : Term δ n c ↦ i.val.val)
    (fun _ _ he ↦ Subtype.ext (Subtype.ext he)) (fun i ↦ i.val.property)

/-- Compare a proposed class separately with each generator, with its actual
coefficient. All other components have been removed in each equation. -/
def MatchesComponents (m : ℕ) (τ : Representatives p δ n m)
    (z : Supported _ (cycleSupport p δ n c) m) : Prop :=
  ∀ i : Term δ n c,
    piece _ (carrier p δ n c) (pointsOver p (crossings δ n c)) m i z =
      coefficients δ n c i.val •
        piece _ (carrier p δ n c) (pointsOver p (crossings δ n c)) m i
          (extension _ (Set.subset_iUnion (carrier p δ n c) i) m (τ i.val.val i.val.property))

theorem weightedClass_matches (m : ℕ) (τ : Representatives p δ n m) :
    MatchesComponents p δ n c m τ (weightedClass p δ n m τ c) := by
  classical
  intro i
  rw [weightedClass, map_sum, Finset.sum_eq_single i]
  · rw [map_smul]
  · intro j _ hne
    rw [map_smul]
    exact (congrArg (fun z ↦ coefficients δ n c j.val • z)
      (piece_extension_ne _ (carrier p δ n c) (pointsOver p (crossings δ n c)) m i j hne
        (τ j.val.val j.val.property))).trans (smul_zero _)
  · simp

end Components

variable [IsNoetherian Y]

/-- Only crossings of the actual principal divisors are tested. -/
def CrossingsVanish (m : ℕ) : Prop :=
  ∀ d : PrincipalRelationData δ n,
    forget _ (pointsOver p (crossings δ n (divisor δ n d))) m = 0

/-- Equivalently, restriction to the complement of each crossing locus
detects every absolute class in this degree. -/
theorem crossingsVanish_iff_injective (m : ℕ) :
    CrossingsVanish p δ n m ↔ ∀ d : PrincipalRelationData δ n,
      Function.Injective (RelativeCochains.restrictCohomology
        (boundary _ (pointsOver p (crossings δ n (divisor δ n d)))) m).hom := by
  unfold CrossingsVanish
  apply forall_congr'
  intro d
  let F := pointsOver p (crossings δ n (divisor δ n d))
  have hex : LinearMap.range (forget _ F m) = LinearMap.ker
      (RelativeCochains.restrictCohomology (boundary _ F) m).hom :=
    (RelativeCochains.pairSequence_exact (boundary _ F) m).moduleCat_range_eq_ker
  rw [← LinearMap.ker_eq_bot, ← hex, LinearMap.range_eq_bot]

theorem crossingsVanish_of_lower (m : ℕ) (h : LowerVanishing p δ n m) :
    CrossingsVanish p δ n m := by
  intro d
  let c := divisor δ n d
  let W := fun i : Term δ n c ↦ i.val.val
  have hs := h _ (isClosed_intersections W) (crossings_lt δ n c)
  apply LinearMap.ext
  intro x
  exact (congrArg (forget _ _ m) (hs.elim x 0)).trans (map_zero _)

variable (k : ℕ) (τ : Representatives p δ n (k + 1))

/-- For each principal divisor one and the same complement class must supply
the prescribed residues on *all* its components. -/
def HasComponentResidues : Prop :=
  ∀ d : PrincipalRelationData δ n, ∃ b,
    MatchesComponents p δ n (divisor δ n d) (k + 1) τ
      (residue _ (cycleSupport p δ n (divisor δ n d)) k b)

/-- Component residues suffice even if their weighted sum differs from
the proposed boundary on the intersections. Exactness can supply a new
complement class after passing to absolute cohomology. -/
theorem hasComponentResidues_iff (hm : CrossingsVanish p δ n (k + 1)) :
    HasComponentResidues p δ n k τ ↔ HasResidues p δ n k τ := by
  constructor
  · intro h d
    obtain ⟨b, hb⟩ := h d
    let c := divisor δ n d
    let W := fun i : Term δ n c ↦ i.val.val
    let z := residue _ (cycleSupport p δ n c) k b
    have he := forget_eq_of_piece_eq _ (carrier p δ n c) (pointsOver p (crossings δ n c))
      (fun i ↦ isClosed_complexSupport p (W i)) (pointsOver_intersections_subset p W)
      (disjoint_off_intersections p W) (k + 1) (hm d) z (weightedClass p δ n (k + 1) τ c)
      (fun i ↦ (hb i).trans (weightedClass_matches p δ n c (k + 1) τ i).symm)
    apply (exists_residue_iff _ _ _ _).mpr
    exact he.symm.trans ((exists_residue_iff _ _ _ z).mp ⟨b, rfl⟩)
  · intro h d
    obtain ⟨b, hb⟩ := h d
    refine ⟨b, ?_⟩
    rw [hb]
    exact weightedClass_matches p δ n _ _ τ

/-- No linear map on Chow groups or global principal-divisor identity is an input. -/
def ofComponentResidues (hm : CrossingsVanish p δ n (k + 1))
    (h : HasComponentResidues p δ n k τ) :
    RationalChowGroup δ n →ₗ[ℚ] SchemeBetti.Cohomology p (k + 1) :=
  ofResidues p δ n k τ ((hasComponentResidues_iff p δ n k τ hm).mp h)

theorem ofComponentResidues_respectsSupports (hm : CrossingsVanish p δ n (k + 1))
    (h : HasComponentResidues p δ n k τ) :
    RespectsSupports p δ n (k + 1) (ofComponentResidues p δ n k τ hm h) :=
  ofResidues_respectsSupports p δ n k τ _

end HodgeConjecture.AmbientCycleClass

end
