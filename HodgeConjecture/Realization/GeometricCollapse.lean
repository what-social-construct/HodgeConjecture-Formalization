module

public import HodgeConjecture.Realization.GeometricRealizationSquare
public import HodgeConjecture.Realization.Betti.Collapse
public import HodgeConjecture.Realization.Betti.SingularMayerVietorisMaps

/-!
# Recovering a chosen class across a collapse

The degeneration input is a continuous map on the actual complex point
space. A geometric application must supply the map and compute its kernel.
Only the last theorem requires a finite Betti number.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.GeometricHodge

open AlgebraicGeometry CategoryTheory SchemeCycles AmbientCycleClass OpenCycleClass
open LinearMap SingularCochains SingularHomologyEvaluation Specialization

variable {X : Scheme.{0}} {f : X ⟶ Spec (.of ℂ)} [IsNoetherian X] [LocallyOfFiniteType f]
  {d p : ℕ} [SmoothOfRelativeDimension d f] {Y : TopCat.{0}}

/-- A cyclic vanishing kernel leaves two obligations. Lift the Hodge
classes pulled back from Y. If any Hodge class detects the generator,
find one Chow class of Hodge type detecting it. A zero kernel is allowed. -/
theorem at_iff_cyclic_collapse (cl : Chow f d p →ₗ[ℚ] Betti f p)
    (q : SchemeBetti.space f ⟶ Y) (γ : Homology (SchemeBetti.space f) (2 * p))
    (hk : ker (push q (2 * p)) = Submodule.span ℚ {γ}) :
    let E := hodgeClasses f d p
    let ev := evaluation (SchemeBetti.space f) (2 * p)
    At f d p cl ↔
      (E ⊓ range (cohomologyPullback q (2 * p)).hom ≤ range cl) ∧
      ((∃ α ∈ E, ev α γ ≠ 0) → ∃ z, cl z ∈ E ∧ ev (cl z) γ ≠ 0) := by
  intro E ev
  constructor
  · intro h
    refine ⟨fun α hα ↦ h α hα.1, ?_⟩
    rintro ⟨α, hα, hn⟩
    obtain ⟨z, rfl⟩ := h α hα
    exact ⟨z, hα, hn⟩
  · rintro ⟨known, witness⟩ α hα
    by_cases ha : ev α γ = 0
    · apply known
      refine ⟨hα, (Collapse.descends_iff q α).mpr ?_⟩
      rw [hk]
      intro v hv
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv
      exact (map_smul (ev α) a γ).trans (by rw [ha, smul_zero])
    · obtain ⟨z, hz, hn⟩ := witness ⟨α, hα, ha⟩
      let c := ev α γ / ev (cl z) γ
      have hdesc := (Collapse.correction_iff q γ hk (cl z) hn α c).mpr rfl
      obtain ⟨b, hb⟩ := known (show α - c • cl z ∈ _ from
        ⟨E.sub_mem hα (E.smul_mem c hz), hdesc⟩)
      exact ⟨b + c • z, by rw [map_add, map_smul, hb, sub_add_cancel]⟩

namespace LocalData

open SingularSubcomplexes SingularMayerVietoris HomologicalComplex

omit [AlgebraicGeometry.IsNoetherian X] [LocallyOfFiniteType f] in
/-- Two maps that become homotopic off W have cohomological difference
supported on W. The homotopy need only be defined on the complement. -/
theorem difference_mem_ker_away (W : IntegralClosedSubscheme X) (m : ℕ)
    (g h : SchemeBetti.space f ⟶ Y)
    (H : let j := subsetInclusion (SchemeBetti.space f) (complexSupport f W)ᶜ
         TopCat.Homotopy (j ≫ g) (j ≫ h))
    (u : Cohomology Y m) :
    cohomologyPullback h m u - cohomologyPullback g m u ∈ ker (away f m W) := by
  let U := (complexSupport f W)ᶜ
  let j := subsetInclusion (SchemeBetti.space f) U
  let r := RelativeCochains.restrictCohomology (SingularSupports.boundary _ (complexSupport f W)) m
  let e := chartCohomologyIso (SchemeBetti.space f) U m
  have hr : r ≫ e.hom = cohomologyPullback j m := by
    unfold r e
    rw [RelativeCochains.restrictCohomology, chartCohomologyIso_hom,
      ← homologyMap_comp, RelativeCochains.restriction, ← SubcomplexCochains.pullback_comp]
    rfl
  have hh : cohomologyPullback (j ≫ g) m = cohomologyPullback (j ≫ h) m :=
    SingularHomotopy.cohomologyPullback_eq_of_homotopy H m
  rw [cohomologyPullback_comp, cohomologyPullback_comp, ← hr] at hh
  apply mem_ker.mpr
  refine (map_sub (away f m W) _ _).trans (sub_eq_zero.mpr ?_)
  apply e.toLinearEquiv.injective
  exact congrArg (fun k : Cohomology Y m ⟶ Cohomology (TopCat.of U) m ↦ k u) hh.symm

omit [SmoothOfRelativeDimension d f] in
/-- A topological test for nonzero pairing with a specified Chow generator.
Compare two pushforwards of the cycle, using maps homotopic off W. -/
theorem pairing_ne_zero_of_homotopy (a : LocalData f d p) (hp : p < d)
    (W : IntegralClosedSubscheme X)
    (hw : supportDegree (grading f) W = (d : ℤ) - (p + 1 : ℕ))
    (γ : Homology (SchemeBetti.space f) (2 * (p + 1))) (g h : SchemeBetti.space f ⟶ Y)
    (H : let j := subsetInclusion (SchemeBetti.space f) (complexSupport f W)ᶜ
         TopCat.Homotopy (j ≫ g) (j ≫ h))
    (hne : push g (2 * (p + 1)) γ ≠ push h (2 * (p + 1)) γ) :
    evaluation (SchemeBetti.space f) (2 * (p + 1))
      (a.cycleMap hp (fundamentalClass _ _ W hw)) γ ≠ 0 := by
  intro hz
  apply hne
  apply SingularHomologyEvaluation.ext
  intro u
  let m := 2 * (p + 1)
  have hv := difference_mem_ker_away W m g h H u
  have hl := (a.supportSquare hp W hw).ker_eq_map
  rw [hl] at hv
  obtain ⟨z, hz', he⟩ := hv
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp ((a.supportSquare hp W hw).supported hz')
  have eq := congrArg (fun v ↦ evaluation (SchemeBetti.space f) m v γ) he
  simp only [m, map_smul, LinearMap.smul_apply, hz, smul_zero, map_sub, LinearMap.sub_apply,
    natural] at eq
  exact (sub_eq_zero.mp eq.symm).symm

/-- A geometric sufficient condition for the chosen cycle map. In addition
to the descended part one needs a support of Hodge type and two maps
distinguishing the shrinking generator while homotopic off that support. -/
theorem at_of_collapse_and_homotopy (a : LocalData f d p) (hp : p < d)
    (q : SchemeBetti.space f ⟶ Y) (γ : Homology (SchemeBetti.space f) (2 * (p + 1)))
    (hk : ker (push q (2 * (p + 1))) = Submodule.span ℚ {γ})
    (known : hodgeClasses f d (p + 1) ⊓ range (cohomologyPullback q (2 * (p + 1))).hom ≤
      range (a.cycleMap hp))
    (W : IntegralClosedSubscheme X)
    (hw : supportDegree (grading f) W = (d : ℤ) - (p + 1 : ℕ))
    (ht : a.cycleMap hp (fundamentalClass _ _ W hw) ∈ hodgeClasses f d (p + 1))
    {Z : TopCat.{0}} (g h : SchemeBetti.space f ⟶ Z)
    (H : let j := subsetInclusion (SchemeBetti.space f) (complexSupport f W)ᶜ
         TopCat.Homotopy (j ≫ g) (j ≫ h))
    (hne : push g (2 * (p + 1)) γ ≠ push h (2 * (p + 1)) γ) :
    At f d (p + 1) (a.cycleMap hp) :=
  (at_iff_cyclic_collapse (a.cycleMap hp) q γ hk).mpr
    ⟨known, fun _ ↦ ⟨_, ht, a.pairing_ne_zero_of_homotopy hp W hw γ g h H hne⟩⟩

/-- Test the chosen class modulo pullbacks from Y by actual vanishing
homology classes. The local Chow witnesses can use different supports
for different tests. No cyclicity or period test is required. -/
theorem lift_mod_iff_vanishing (a : LocalData f d p) (hp : p < d)
    [FiniteDimensional ℚ (Betti f (p + 1))]
    (q : SchemeBetti.space f ⟶ Y) {ι : Type*} (W : ι → IntegralClosedSubscheme X)
    (hw : ∀ i, supportDegree (grading f) (W i) = (d : ℤ) - (p + 1 : ℕ))
    (α : Betti f (p + 1)) :
    let E := hodgeClasses f d (p + 1)
    let s := fun i ↦ a.supportSquare hp (W i) (hw i)
    let n := 2 * (p + 1)
    let ev := evaluation (SchemeBetti.space f) n
    (∃ z ∈ ⨆ i, range (s i).diagram.alg ⊓ E.comap (a.cycleMap hp),
      a.cycleMap hp z - α ∈ range (cohomologyPullback q n).hom) ↔
      ∀ γ ∈ ker (push q n), ev α γ ≠ 0 →
        ∃ i x, aVanishingCycle LinearMap.id (s i).T x ∈ E ∧
          ev (aVanishingCycle LinearMap.id (s i).T x) γ ≠ 0 := by
  intro E s n ev
  exact (a.lift_mod_iff_detected hp W hw _ α).trans
    (Collapse.separator_iff q α (fun φ ↦ ∃ i x,
      aVanishingCycle LinearMap.id (s i).T x ∈ E ∧
        φ (aVanishingCycle LinearMap.id (s i).T x) ≠ 0))

end LocalData
end HodgeConjecture.GeometricHodge
