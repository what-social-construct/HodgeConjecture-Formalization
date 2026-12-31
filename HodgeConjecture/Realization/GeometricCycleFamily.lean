module

public import HodgeConjecture.LinearAlgebra.VanishingReflection
public import HodgeConjecture.Realization.GeometricPeriodTests
public import HodgeConjecture.Realization.PointOrientations

/-!
# Vanishing on the complement of an integral support

Given traces, crossing vanishing and residues at codimension p + 1,
the restriction kernel is the image of a single
Chow generator and its rational multiples. A linear involution realizes
this subspace as signed differences. No period test enters the lifting
argument, and the absolute orientation may be zero.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.GeometricHodge

open AlgebraicGeometry CategoryTheory SchemeCycles AmbientCycleClass OpenCycleClass
open LinearMap Specialization

variable {X : Scheme.{0}} (f : X ⟶ Spec (.of ℂ)) [LocallyOfFiniteType f] [IsNoetherian X]

/-- Local inputs at codimension p+1. A classical construction must normalize
the traces by the complex orientations of the smooth strata. -/
structure LocalData (d p : ℕ) where
  traces : PositiveTraces f d p
  crossings : p + 1 < d → CrossingsVanish f (grading f) ((d : ℤ) - (p + 1 : ℕ)) (2 * (p + 1))
  residues : HasComponentResidues f (grading f) ((d : ℤ) - (p + 1 : ℕ)) (2 * p + 1)
    (units f _ _ _ traces)

section Points

variable (p : ℕ) (e : PointTraces f (2 * (p + 1)))

/-- At the top, it suffices that each principal divisor has degree zero
and that the absolute point classes on that divisor agree. Different
divisors can use different classes, including on disconnected schemes. -/
theorem pointResidues_of_degree
    (degree : ∀ b : PrincipalRelationData (grading f) 0,
      let c := coefficients _ _ (divisor _ _ b)
      ∑ i ∈ c.support, c i = 0)
    (same : ∀ b : PrincipalRelationData (grading f) 0, ∃ u : Betti f (p + 1),
      ∀ i ∈ (coefficients _ _ (divisor _ _ b)).support,
        absolute f (grading f) 0 _ (units f _ _ _ (tracesOfPoints f _ e)) i.val i.property = u) :
    HasComponentResidues f (grading f) 0 (2 * p + 1)
      (units f _ _ _ (tracesOfPoints f _ e)) := by
  apply (hasComponentResidues_iff f _ _ _ _ (crossingsVanish_zero f _)).mpr
  apply (hasResidues_iff_killsPrincipal f _ _ _ _).mpr
  intro b
  obtain ⟨u, hu⟩ := same b
  let c := coefficients _ _ (divisor _ _ b)
  rw [onCycles, LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.linearCombination_apply,
    Finsupp.sum]
  calc
    _ = ∑ i ∈ c.support, c i • u :=
      Finset.sum_congr rfl fun i hi ↦ congrArg (fun x ↦ c i • x) (hu i hi)
    _ = 0 := by
      rw [← Finset.sum_smul, show ∑ i ∈ c.support, c i = 0 from degree b, zero_smul]

/-- Transport the point traces and their residues to codimension d. -/
def LocalData.ofPoints
    (hr : HasComponentResidues f (grading f) 0 (2 * p + 1)
      (units f _ _ _ (tracesOfPoints f _ e))) : LocalData f (p + 1) p := by
  let D := fun n : ℤ ↦ { t : Traces f (grading f) n (2 * (p + 1)) //
    HasComponentResidues f (grading f) n (2 * p + 1) (units f _ _ _ t) }
  let h : D (((p + 1 : ℕ) : ℤ) - (p + 1 : ℕ)) :=
    by rw [sub_self]; exact ⟨tracesOfPoints f _ e, hr⟩
  exact ⟨h.val, fun hl ↦ (lt_irrefl _ hl).elim, h.property⟩

end Points

namespace LocalData

variable {f} {d p : ℕ} (a : LocalData f d p) (hp : p < d)

theorem vanishing (a : LocalData f d p) (hp : p < d) :
    CrossingsVanish f (grading f) ((d : ℤ) - (p + 1 : ℕ)) (2 * (p + 1)) := by
  rcases (Nat.succ_le_of_lt hp).eq_or_lt with h | h
  · rw [show p + 1 = d from h, sub_self]
    exact crossingsVanish_zero f _
  · exact a.crossings h

/-- A map on the actual rational Chow quotient. -/
def cycleMap (a : LocalData f d p) (hp : p < d) : Chow f d (p + 1) →ₗ[ℚ] Betti f (p + 1) :=
  orientedCycle f d p a.traces (a.vanishing hp) a.residues

theorem respectsSupports :
    RespectsSupports f (grading f) ((d : ℤ) - (p + 1 : ℕ)) (2 * (p + 1)) (a.cycleMap hp) :=
  orientedCycle_support f d p a.traces (a.vanishing hp) a.residues

variable (W : IntegralClosedSubscheme X)
  (hw : supportDegree (grading f) W = (d : ℤ) - (p + 1 : ℕ))

/-- This comparison uses the whole restriction kernel, including the
case where the orientation dies upon forgetting support. -/
theorem vanishingCycle :
    ∃ T : Module.End ℚ (Betti f (p + 1)),
      T (orientation f d p a.traces W hw) = -orientation f d p a.traces W hw ∧
      Function.Involutive T ∧
      (∀ x, away f (2 * (p + 1)) W (T x) = away f (2 * (p + 1)) W x) ∧
      range (aVanishingCycle LinearMap.id T) = ker (away f (2 * (p + 1)) W) ∧
      ker (away f (2 * (p + 1)) W) =
        (Submodule.span ℚ {fundamentalClass _ _ W hw}).map (a.cycleMap hp) := by
  obtain ⟨T, ht, hi, hs, hk⟩ := exists_vanishingReflection (away f (2 * (p + 1)) W)
    (orientation f d p a.traces W hw) (ker_away f _ _ _ a.traces W hw)
  exact ⟨T, ht, hi, hs, hk, ker_away_eq_map f _ _ (2 * p + 1) a.traces
    (a.vanishing hp) a.residues W hw⟩

end LocalData

end HodgeConjecture.GeometricHodge
