module

public import HodgeConjecture.Realization.AmbientCycleClass
public import HodgeConjecture.Realization.Betti.SingularPathConnected

@[expose] public section

/-!
# The top-dimensional Betti cycle class

In generic degree the normalized class of an integral component is the
indicator of its complex points. This gives a singular zero-cocycle exactly
when membership is constant along paths. Openness of the components suffices. At a bound
for the dimension function there are no principal relation carriers.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace HodgeConjecture.TopDimensionalCycleClass

open AlgebraicGeometry CategoryTheory SchemeCycles OpenCycleClass

variable {Y : Scheme.{0}} (p : Y ⟶ Spec (.of ℂ))

/-- The exact topological condition for the indicator to be a singular
zero-cocycle. No connectedness of the complex points is presumed. -/
def PathStable (δ : DimensionFunction Y) (n : ℤ) : Prop :=
  ∀ W : IntegralClosedSubscheme Y, supportDegree δ W = n →
    ∀ {x y : Scheme.ComplexPoints p}, Joined x y →
      (x ∈ complexSupport p W ↔ y ∈ complexSupport p W)

variable (δ : DimensionFunction Y) (n : ℤ)

/-- Openness of the degree-`n` supports is a sufficient algebraic test. -/
theorem pathStable_of_open (ho : ∀ W : IntegralClosedSubscheme Y, supportDegree δ W = n →
    IsOpen (W.val.support : Set Y)) : PathStable p δ n := by
  intro W hW x y hxy
  let O : Y.Opens := ⟨_, ho W hW⟩
  have he : complexSupport p W = {x : Scheme.ComplexPoints p | x.Mem O} := by
    ext z
    constructor
    · rintro ⟨t, ht⟩
      exact (Scheme.ComplexPoints.mem_iff t).mpr ht
    · intro hz
      obtain ⟨t⟩ : Nonempty (Spec (.of ℂ)) := inferInstance
      exact ⟨t, (Scheme.ComplexPoints.mem_iff t).mp hz⟩
  have hc : IsClopen (complexSupport p W) := ⟨AmbientCycleClass.isClosed_complexSupport p W,
    he.symm ▸ Scheme.ComplexPoints.isOpen_setOf_mem O⟩
  let γ := hxy.somePath
  have key : γ 0 ∈ complexSupport p W ↔ γ 1 ∈ complexSupport p W := by
    change (0 : unitInterval) ∈ γ ⁻¹' complexSupport p W ↔
      (1 : unitInterval) ∈ γ ⁻¹' complexSupport p W
    rcases isClopen_iff.mp (hc.preimage γ.continuous) with h | h <;> simp [h]
  simpa using key

/-- The characteristic function on singular zero-simplices, viewed as a zero-cocycle. -/
def indicatorCocycle (W : IntegralClosedSubscheme Y)
    (h : ∀ {x y : Scheme.ComplexPoints p}, Joined x y →
      (x ∈ complexSupport p W ↔ y ∈ complexSupport p W)) :
    SingularDegreeZero.H0 (Scheme.ComplexPoints p) := by
  let φ := (complexSupport p W).indicator (fun _ ↦ (1 : ℚ))
  refine ⟨fun σ ↦ φ (σ default), (SingularDegreeZero.mem_kernel_iff _ _).mpr ?_⟩
  intro γ
  have he (x y : Scheme.ComplexPoints p) (hj : Joined x y) : φ x = φ y := by
    unfold φ
    by_cases hx : x ∈ complexSupport p W
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem ((h hj).mp hx)]
    · rw [Set.indicator_of_notMem hx,
        Set.indicator_of_notMem (mt (h hj).mpr hx)]
  exact he _ _ ((PathConnectedSpace.joined _ _).map γ.continuous)

variable [IsNoetherian Y]

/-- A normalized class takes value one on the given component and zero
at every complex point outside it. -/
def Normalized (L : RationalChowGroup δ n →ₗ[ℚ] SchemeBetti.Cohomology p 0) : Prop :=
  ∀ W hW, SingularDegreeZero.eval _ ((SingularCochains.cohomologyZeroIso _).hom
    (L (fundamentalClass δ n W hW))) =
    (complexSupport p W).indicator (fun _ ↦ (1 : ℚ))

omit [AlgebraicGeometry.IsNoetherian Y] in
theorem isEmpty_principalRelationData (hb : ∀ y, δ y ≤ n) :
    IsEmpty (PrincipalRelationData δ n) := by
  refine ⟨fun d ↦ ?_⟩
  have h : supportDegree δ d.1.val ≤ n := hb _
  rw [d.1.property] at h
  omega

/-- The component indicators give the actual degree-zero Betti map.
The upper bound rules out every degree-one-higher relation carrier. -/
def cycleClass (hb : ∀ y, δ y ≤ n) (hs : PathStable p δ n) :
    RationalChowGroup δ n →ₗ[ℚ] SchemeBetti.Cohomology p 0 :=
  AmbientCycleClass.ofGenerators p δ n 0 (fun W hW ↦
    (SingularCochains.cohomologyZeroIso _).inv (indicatorCocycle p W (hs W hW)))
    (fun d ↦ ((isEmpty_principalRelationData δ n hb).false d).elim)

theorem normalized (hb : ∀ y, δ y ≤ n) (hs : PathStable p δ n) :
    Normalized p δ n (cycleClass p δ n hb hs) := by
  intro W hW
  rw [cycleClass, AmbientCycleClass.ofGenerators_fundamentalClass]
  rw [Iso.inv_hom_id_apply]
  rfl

end HodgeConjecture.TopDimensionalCycleClass
