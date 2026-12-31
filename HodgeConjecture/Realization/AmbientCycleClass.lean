module

public import HodgeConjecture.Realization.GeometricHodgeStatement
public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# From integral supports to rational Chow classes

Extend classes on integral supports linearly. To descend to the rational
Chow quotient it suffices to kill the generating principal divisors.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.OpenCycleClass

open AlgebraicGeometry CategoryTheory SchemeCycles

section Generators

universe u

variable {X : Scheme.{u}} [IsNoetherian X] (δ : DimensionFunction X) (n : ℤ)

/-- The ordinary rational class of an integral support of the specified degree. -/
abbrev fundamentalClass (W : IntegralClosedSubscheme X) (hW : supportDegree δ W = n) :
    RationalChowGroup δ n :=
  rationalClassMap δ n
    ⟨fundamentalCycle ℚ W, fundamentalCycle_mem_cyclesOfDegree ℚ δ n W hW⟩

/-- A comparison on integral generators suffices on the rational Chow quotient. -/
theorem ext {A : Type*} [AddCommGroup A] [Module ℚ A]
    {f g : RationalChowGroup δ n →ₗ[ℚ] A}
    (h : ∀ W hW, f (fundamentalClass δ n W hW) = g (fundamentalClass δ n W hW)) : f = g := by
  let s := {W : IntegralClosedSubscheme X | supportDegree δ W = n}
  let e := (Finsupp.supportedEquivFinsupp (M := ℚ) (R := ℚ) s).symm
  let q := (rationalClassMap δ n).comp e.toLinearMap
  have he : f.comp q = g.comp q := by
    apply Finsupp.lhom_ext'
    intro W
    apply LinearMap.ext_ring
    have hw : q (Finsupp.single W 1) = fundamentalClass δ n W.val W.property :=
      congrArg (rationalClassMap δ n)
        (Subtype.ext (Finsupp.supportedEquivFinsupp_symm_single s W 1))
    change f (q (Finsupp.single W 1)) = g (q (Finsupp.single W 1))
    rw [hw, h]
  apply LinearMap.ext
  intro z
  obtain ⟨v, rfl⟩ := ((rationalClassMap_surjective δ n).comp e.surjective) z
  exact LinearMap.congr_fun he v

end Generators

variable {Y : Scheme.{0}} (p : Y ⟶ Spec (.of ℂ))

/-- Complex points lying in the underlying closed support. -/
def complexSupport (W : IntegralClosedSubscheme Y) : Set (Scheme.ComplexPoints p) :=
  {x | ∃ t : Spec (.of ℂ), x.hom.base t ∈ W.val.support}

end HodgeConjecture.OpenCycleClass

namespace HodgeConjecture.AmbientCycleClass

open AlgebraicGeometry CategoryTheory SchemeCycles OpenCycleClass

variable {Y : Scheme.{0}} (p : Y ⟶ Spec (.of ℂ)) (δ : DimensionFunction Y) (n : ℤ) (m : ℕ)

theorem isClosed_complexSupport (W : IntegralClosedSubscheme Y) :
    IsClosed (complexSupport p W) := by
  let O : Y.Opens := ⟨(W.val.support : Set Y)ᶜ, W.val.support.isClosed.isOpen_compl⟩
  have he : (complexSupport p W)ᶜ = {x : Scheme.ComplexPoints p | x.Mem O} := by
    ext x
    constructor
    · intro hx
      obtain ⟨t⟩ : Nonempty (Spec (.of ℂ)) := inferInstance
      exact (Scheme.ComplexPoints.mem_iff t).mpr (fun ht ↦ hx ⟨t, ht⟩)
    · rintro hx ⟨t, ht⟩
      exact ((Scheme.ComplexPoints.mem_iff t).mp hx : x.hom.base t ∉ W.val.support) ht
  rw [← isOpen_compl_iff, he]
  exact Scheme.ComplexPoints.isOpen_setOf_mem O

/-- The coefficient of a homogeneous cycle at each allowed support. -/
def coefficients : cyclesOfDegree ℚ δ n ≃ₗ[ℚ]
    ({W : IntegralClosedSubscheme Y // supportDegree δ W = n} →₀ ℚ) :=
  Finsupp.supportedEquivFinsupp {W | supportDegree δ W = n}

variable (a : ∀ W : IntegralClosedSubscheme Y, supportDegree δ W = n → SchemeBetti.Cohomology p m)

/-- The linear combination with the coefficients of the given cycle. -/
def onCycles : cyclesOfDegree ℚ δ n →ₗ[ℚ] SchemeBetti.Cohomology p m :=
  (Finsupp.linearCombination ℚ (fun W : {W // supportDegree δ W = n} ↦ a W.val W.property)).comp
    (coefficients δ n).toLinearMap

theorem onCycles_fundamentalCycle (W : IntegralClosedSubscheme Y) (hW : supportDegree δ W = n) :
    onCycles p δ n m a
      ⟨fundamentalCycle ℚ W, fundamentalCycle_mem_cyclesOfDegree ℚ δ n W hW⟩ = a W hW := by
  have h : coefficients δ n
      ⟨fundamentalCycle ℚ W, fundamentalCycle_mem_cyclesOfDegree ℚ δ n W hW⟩ =
        Finsupp.single ⟨W, hW⟩ 1 := by
    apply (coefficients δ n).eq_symm_apply.mp
    exact Subtype.ext (Finsupp.supportedEquivFinsupp_symm_single
      {Z | supportDegree δ Z = n} ⟨W, hW⟩ (1 : ℚ)).symm
  rw [onCycles, LinearMap.comp_apply, LinearEquiv.coe_coe, h,
    Finsupp.linearCombination_single, one_smul]

variable [IsNoetherian Y]

/-- Test only the principal divisors used in the existing definition of Chow. -/
def KillsPrincipal : Prop :=
  ∀ d : PrincipalRelationData δ n,
    onCycles p δ n m a (cyclesOfDegreeRationalize δ n (principalRelation δ n d)) = 0

def ofGenerators (h : KillsPrincipal p δ n m a) :
    RationalChowGroup δ n →ₗ[ℚ] SchemeBetti.Cohomology p m :=
  (rationalPrincipalRelations δ n).liftQ (onCycles p δ n m a) (by
    apply Submodule.span_le.mpr
    rintro _ ⟨d, rfl⟩
    exact h d)

theorem ofGenerators_fundamentalClass (h : KillsPrincipal p δ n m a)
    (W : IntegralClosedSubscheme Y) (hW : supportDegree δ W = n) :
    ofGenerators p δ n m a h (fundamentalClass δ n W hW) = a W hW :=
  onCycles_fundamentalCycle p δ n m a W hW

theorem onCycles_eq_comp (L : RationalChowGroup δ n →ₗ[ℚ] SchemeBetti.Cohomology p m)
    (hL : ∀ W hW, L (fundamentalClass δ n W hW) = a W hW) :
    onCycles p δ n m a = L.comp (rationalClassMap δ n) := by
  let e := (coefficients δ n).symm
  have he : (onCycles p δ n m a).comp e.toLinearMap =
      (L.comp (rationalClassMap δ n)).comp e.toLinearMap := by
    apply Finsupp.lhom_ext'
    intro W
    apply LinearMap.ext_ring
    have hw : e (Finsupp.single W 1) =
        ⟨fundamentalCycle ℚ W.val, fundamentalCycle_mem_cyclesOfDegree ℚ δ n W.val W.property⟩ :=
      Subtype.ext (Finsupp.supportedEquivFinsupp_symm_single {Z | supportDegree δ Z = n} W 1)
    change onCycles p δ n m a (e (Finsupp.single W 1)) =
      L (rationalClassMap δ n (e (Finsupp.single W 1)))
    rw [hw, onCycles_fundamentalCycle p δ n m a W.val W.property]
    exact (hL _ _).symm
  exact LinearMap.ext fun c ↦ by
    obtain ⟨v, rfl⟩ := e.surjective c
    exact LinearMap.congr_fun he v

theorem killsPrincipal_iff :
    KillsPrincipal p δ n m a ↔
      ∃! L : RationalChowGroup δ n →ₗ[ℚ] SchemeBetti.Cohomology p m,
        ∀ W hW, L (fundamentalClass δ n W hW) = a W hW := by
  constructor
  · intro h
    refine ⟨ofGenerators p δ n m a h, ofGenerators_fundamentalClass p δ n m a h, ?_⟩
    intro L hL
    exact OpenCycleClass.ext δ n fun W hW ↦
      (hL W hW).trans (ofGenerators_fundamentalClass p δ n m a h W hW).symm
  · rintro ⟨L, hL, _⟩ d
    rw [onCycles_eq_comp p δ n m a L hL, LinearMap.comp_apply,
      rationalClassMap_principalRelation, map_zero]

end HodgeConjecture.AmbientCycleClass
