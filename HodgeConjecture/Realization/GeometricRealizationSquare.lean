module

public import HodgeConjecture.LinearAlgebra.RealizationSquare
public import HodgeConjecture.LinearAlgebra.ResidualDetection
public import HodgeConjecture.LinearAlgebra.ProjectedLift
public import HodgeConjecture.LinearAlgebra.ReflectionProjector
public import HodgeConjecture.Realization.GeometricCycleFamily

/-!
# The Chow–Betti square for an integral support

The pair sequence and the supported unit supply the lift before any period
test. We choose a compatible linear projector inside the span of the Chow
generator. Neither the linear section nor the reflection requires a choice
of algebraic correspondence. No geometric monodromy is asserted.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.GeometricHodge

open AlgebraicGeometry CategoryTheory SchemeCycles AmbientCycleClass OpenCycleClass
open LinearMap Specialization

variable {X : Scheme.{0}} {f : X ⟶ Spec (.of ℂ)} [LocallyOfFiniteType f] [IsNoetherian X]
  {d p : ℕ}

/-- Both projected obstructions vanish exactly when every tested class lifts,
provided the Betti projector preserves the prescribed filtration test. -/
theorem at_iff_obstructions [SmoothOfRelativeDimension d f]
    {cl : Chow f d p →ₗ[ℚ] Betti f p} (s : RealizationSquare cl)
    (stable : ∀ v ∈ hodgeClasses f d p, s.coh v ∈ hodgeClasses f d p) :
    At f d p cl ↔ Subsingleton (s.Obstruction (hodgeClasses f d p)) ∧
      Subsingleton (s.compl.Obstruction (hodgeClasses f d p)) := by
  rw [← s.coverage_iff _ stable]
  exact ⟨fun h _ hv ↦ h _ hv, fun h _ hv ↦ h hv⟩

namespace LocalData

variable (a : LocalData f d p) (hp : p < d) (W : IntegralClosedSubscheme X)
  (hw : supportDegree (grading f) W = (d : ℤ) - (p + 1 : ℕ))

/-- A square on the cycle map with a reflection adapted to the complement
of W. The Chow image is allowed to be zero when the absolute class dies. -/
structure SupportSquare where
  T : Module.End ℚ (Betti f (p + 1))
  neg : T (orientation f d p a.traces W hw) = -orientation f d p a.traces W hw
  involutive : Function.Involutive T
  invariant : ∀ x, away f (2 * (p + 1)) W (T x) = away f (2 * (p + 1)) W x
  diagram : RealizationSquare (a.cycleMap hp)
  sign : diagram.coh = signProjector T
  kernel : ker (away f (2 * (p + 1)) W) = range diagram.coh
  supported : range diagram.alg ≤ Submodule.span ℚ {fundamentalClass _ _ W hw}
  faithful : Disjoint (range diagram.alg) (ker (a.cycleMap hp))

/-- Construct the square using only local cycle data. The section of the
class map is chosen after identifying its image on the generator. -/
theorem exists_supportSquare : Nonempty (a.SupportSquare hp W hw) := by
  obtain ⟨T,hn,hi,hs,hk,hl⟩ := a.vanishingCycle hp W hw
  have hQ := signProjector_idempotent T hi
  have he := (range_signProjector T).trans hk
  obtain ⟨P,hP,hc,hL,hf⟩ := RealizationSquare.exists_projected_lift
    (a.cycleMap hp) (signProjector T) _ hQ (he.trans hl).le
  exact ⟨T, hn, hi, hs, ⟨P, signProjector T, hP, hQ, hc⟩, rfl, he.symm, hL, hf⟩

def supportSquare : a.SupportSquare hp W hw :=
  Classical.choice (a.exists_supportSquare hp W hw)

namespace SupportSquare

variable {a hp W hw} (s : a.SupportSquare hp W hw)

/-- Support supplies the extra coverage inclusion for this particular square. -/
theorem coverage :
    range s.diagram.coh = (range s.diagram.alg).map (a.cycleMap hp) := by
  apply s.diagram.range_eq_map_iff.mpr
  rw [← s.kernel]
  exact (ker_away_eq_map f _ _ (2 * p + 1) a.traces (a.vanishing hp)
    a.residues W hw).le.trans LinearMap.map_le_range

/-- The two equalities compare the very same complement kernel and Chow map. -/
theorem ker_eq_map :
    ker (away f (2 * (p + 1)) W) = (range s.diagram.alg).map (a.cycleMap hp) :=
  s.kernel.trans s.coverage

/-- Coverage of this summand works for every target subspace. -/
theorem obstruction_vanishes (E : Submodule ℚ (Betti f (p + 1))) :
    Subsingleton (s.diagram.Obstruction E) :=
  (s.diagram.obstruction_iff_lift E).mpr (inf_le_left.trans s.coverage.le)

end SupportSquare

/-- The period test supplies exactly the remaining spanning step. -/
theorem hodgeClasses_eq_iSup_projected [SmoothOfRelativeDimension d f]
    (t : PeriodTest f d p a.traces) :
    hodgeClasses f d (p + 1) =
      ⨆ i, (range (a.supportSquare hp (t.support i) (t.degree i)).diagram.alg).map
        (a.cycleMap hp) := by
  rw [t.hodgeClasses_eq_iSup_ker_away]
  exact iSup_congr fun i ↦ (a.supportSquare hp (t.support i) (t.degree i)).ker_eq_map

/-- A functional detecting a tested class detects a witnessed signed difference
on one selected support. If the functional kills a known subspace, the
resulting class lies outside it. Here the period test supplies detection. -/
theorem exists_witnessed_difference [SmoothOfRelativeDimension d f]
    (t : PeriodTest f d p a.traces) (φ : Module.Dual ℚ (Betti f (p + 1)))
    (α : Betti f (p + 1)) (hα : α ∈ hodgeClasses f d (p + 1)) (hne : φ α ≠ 0) :
    ∃ (i : Fin t.r) (x : Betti f (p + 1)) (z : Chow f d (p + 1)),
      let s := a.supportSquare hp (t.support i) (t.degree i)
      z ∈ range s.diagram.alg ∧
      a.cycleMap hp z = aVanishingCycle LinearMap.id s.T x ∧
      a.cycleMap hp z ∈ hodgeClasses f d (p + 1) ∧ φ (a.cycleMap hp z) ≠ 0 := by
  have he := a.hodgeClasses_eq_iSup_projected hp t
  by_contra hn
  apply hne
  have hle : hodgeClasses f d (p + 1) ≤ ker φ := by
    rw [he]
    apply iSup_le
    intro i
    let s := a.supportSquare hp (t.support i) (t.degree i)
    rintro _ ⟨z,hz,rfl⟩
    have hm : a.cycleMap hp z ∈ (range s.diagram.alg).map (a.cycleMap hp) := ⟨z,hz,rfl⟩
    have hE : a.cycleMap hp z ∈ hodgeClasses f d (p + 1) := by
      rw [he]
      exact (le_iSup (fun j ↦
        (range (a.supportSquare hp (t.support j) (t.degree j)).diagram.alg).map
          (a.cycleMap hp)) i) hm
    rw [← s.coverage, s.sign, range_signProjector] at hm
    obtain ⟨x,hx⟩ := hm
    exact mem_ker.mpr (by
      by_contra h
      exact hn ⟨i,x,z,hz,hx.symm,hE,h⟩)
  exact mem_ker.mp (hle hα)

end LocalData

namespace LocalData

variable (a : LocalData f d p) (hp : p < d) {ι : Type*}
  (W : ι → IntegralClosedSubscheme X)
  (hw : ∀ i, supportDegree (grading f) (W i) = (d : ℤ) - (p + 1 : ℕ))

/-- Fix the supports before testing a chosen class. Recovering its coset
by projected Chow lifts of Hodge type is equivalent to detecting every
separator by a signed difference of Hodge type on one of these supports.
The support can depend on the separator. No period test is assumed. -/
theorem lift_mod_iff_detected [SmoothOfRelativeDimension d f]
    (B : Submodule ℚ (Betti f (p + 1))) (α : Betti f (p + 1)) :
    let E := hodgeClasses f d (p + 1)
    let s := fun i ↦ a.supportSquare hp (W i) (hw i)
    (∃ z ∈ ⨆ i, range (s i).diagram.alg ⊓ E.comap (a.cycleMap hp),
      a.cycleMap hp z - α ∈ B) ↔
      ∀ φ : Module.Dual ℚ (Betti f (p + 1)), (∀ b ∈ B, φ b = 0) → φ α ≠ 0 →
        ∃ i x, aVanishingCycle LinearMap.id (s i).T x ∈ E ∧
          φ (aVanishingCycle LinearMap.id (s i).T x) ≠ 0 := by
  intro E s
  let D := fun i ↦ range (aVanishingCycle LinearMap.id (s i).T) ⊓ E
  have compat (i) :
      (range (s i).diagram.alg ⊓ E.comap (a.cycleMap hp)).map (a.cycleMap hp) = D i := by
    rw [← Submodule.map_inf_eq_map_inf_comap, ← (s i).coverage, (s i).sign, range_signProjector]
  rw [← Residual.mem_iff_lift_mod B D α (a.cycleMap hp) _ compat,
    Residual.mem_iff_detected]
  constructor
  · intro detect φ hB hα
    obtain ⟨i, _, ⟨⟨x, rfl⟩, hx⟩, hne⟩ := detect φ hB hα
    exact ⟨i, x, hx, hne⟩
  · intro detect φ hB hα
    obtain ⟨i, x, hx, hne⟩ := detect φ hB hα
    exact ⟨i, _, ⟨⟨x, rfl⟩, hx⟩, hne⟩

/-- A known representative of the error term corrects the projected
sum to an exact representative of the chosen class. -/
theorem lift_of_detection [SmoothOfRelativeDimension d f]
    (B : Submodule ℚ (Betti f (p + 1))) (known : B ≤ range (a.cycleMap hp))
    (α : Betti f (p + 1))
    (detect : ∀ φ : Module.Dual ℚ (Betti f (p + 1)), (∀ b ∈ B, φ b = 0) → φ α ≠ 0 →
      ∃ i x, let s := a.supportSquare hp (W i) (hw i)
        aVanishingCycle LinearMap.id s.T x ∈ hodgeClasses f d (p + 1) ∧
          φ (aVanishingCycle LinearMap.id s.T x) ≠ 0) :
    ∃ z, a.cycleMap hp z = α := by
  obtain ⟨z, _, hz⟩ := (a.lift_mod_iff_detected hp W hw B α).mpr detect
  obtain ⟨b, hb⟩ := known hz
  exact ⟨z - b, by rw [map_sub, hb, sub_sub_cancel]⟩

end LocalData

end HodgeConjecture.GeometricHodge
