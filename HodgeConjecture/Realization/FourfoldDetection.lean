module

public import HodgeConjecture.LinearAlgebra.RelationDetection
public import HodgeConjecture.LinearAlgebra.SeparatorReflection
public import HodgeConjecture.Realization.GeometricRealizationSquare
public import HodgeConjecture.Cycles.FinitePushforward
public import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-!
# Separator detection on resolved sections of a fourfold

Restriction uses the given morphism on complex points. The comparison
data below are hypotheses. In particular we do not construct resolutions,
proper Chow pushforward, or Hodge duality. The projection formula is
required only on integral divisors. Both Chow groups have dimension grade 2.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.GeometricHodge.Fourfold

open AlgebraicGeometry CategoryTheory SchemeCycles AmbientCycleClass OpenCycleClass
open LinearMap Specialization

abbrev E (X : Variety) := hodgeClasses X.map X.dim 2

/-- Index component resolutions separately, including for reducible members. -/
structure Section (X : Variety) where
  Y : Variety
  dim : Y.dim = 3
  g : Y.scheme ⟶ X.scheme
  over : g ≫ X.map = Y.map
  proper : IsProper g

variable {X : Variety}

def Section.restrict (s : Section X) : E X →ₗ[ℚ] Betti s.Y.map 2 :=
  (SchemeBetti.pullback s.g s.over 4).hom.comp (E X).subtype

/-- The classical interpretation requires the symmetric cup pairing
on rational Hodge classes and Hodge type of the chosen cycle map. -/
structure Ambient (X : Variety) where
  dim : X.dim = 4
  data : LocalData X.map X.dim 1
  typed : ∀ z, data.cycleMap (by omega) z ∈ E X
  pair : E X ≃ₗ[ℚ] Module.Dual ℚ (E X)
  symm : ∀ u v, pair u v = pair v u

variable (A : Ambient X) (s : Section X)

abbrev Ambient.cl : Chow X.map X.dim 2 →ₗ[ℚ] Betti X.map 2 :=
  A.data.cycleMap (by rw [A.dim]; decide)

def Ambient.clH : Chow X.map X.dim 2 →ₗ[ℚ] E X := A.cl.codRestrict (E X) A.typed

abbrev Section.H := hodgeClasses s.Y.map s.Y.dim 1

abbrev Section.Divisor (D : IntegralClosedSubscheme s.Y.scheme) :=
  supportDegree (grading s.Y.map) D = (s.Y.dim : ℤ) - (1 : ℕ)

abbrev Surface (W : IntegralClosedSubscheme X.scheme) :=
  supportDegree (grading X.map) W = (X.dim : ℤ) - (2 : ℕ)

/-- The proposed pushforward need only satisfy the indicated image rule.
In particular a contracted divisor contributes zero. Lefschetz (1,1) is
a separate hypothesis about the actual upstairs cycle map. -/
structure Comparison where
  data : LocalData s.Y.map s.Y.dim 0
  typed : ∀ z, data.cycleMap (by rw [s.dim]; decide) z ∈ s.H
  lefschetz : At s.Y.map s.Y.dim 1 (data.cycleMap (by rw [s.dim]; decide))
  push : Chow s.Y.map s.Y.dim 1 →ₗ[ℚ] Chow X.map X.dim 2
  image : ∀ D (hD : s.Divisor D),
    push (fundamentalClass _ _ D hD) = 0 ∨
      ∃ (hw : Surface (X := X) (imageSubscheme s.g D)) (k : ℚ),
        push (fundamentalClass _ _ D hD) = k • fundamentalClass _ _ (imageSubscheme s.g D) hw
  pairing : Betti s.Y.map 2 →ₗ[ℚ] Module.Dual ℚ s.H
  faithful : ∀ β, pairing (s.restrict β) = 0 → s.restrict β = 0
  projection : ∀ β D (hD : s.Divisor D),
    A.pair β (A.clH (push (fundamentalClass _ _ D hD))) =
      pairing (s.restrict β) ⟨data.cycleMap (by rw [s.dim]; decide)
        (fundamentalClass _ _ D hD), typed _⟩

namespace Comparison

variable {A s} (c : Comparison A s)

def clH : Chow s.Y.map s.Y.dim 1 →ₗ[ℚ] s.H :=
  (c.data.cycleMap (by rw [s.dim]; decide)).codRestrict s.H c.typed

/-- The adjoint on Hodge classes is determined by its pairings.
Identifying this map with a topological Gysin map requires comparison. -/
def adjoint : s.H →ₗ[ℚ] E X :=
  A.pair.symm.toLinearMap.comp (c.pairing.comp s.restrict).flip

theorem adjoint_apply (β : E X) (η : s.H) :
    A.pair β (c.adjoint η) = c.pairing (s.restrict β) η := by
  rw [A.symm]
  exact LinearMap.congr_fun (A.pair.apply_symm_apply
    ((c.pairing.comp s.restrict).flip η)) β

theorem formula (β : E X) (z : Chow s.Y.map s.Y.dim 1) :
    A.pair β (A.clH (c.push z)) = c.pairing (s.restrict β) (c.clH z) := by
  have h : (A.pair β).comp (A.clH.comp c.push) =
      (c.pairing (s.restrict β)).comp c.clH :=
    OpenCycleClass.ext _ _ (c.projection β)
  exact LinearMap.congr_fun h z

theorem square : A.clH.comp c.push = c.adjoint.comp c.clH := by
  apply LinearMap.ext
  intro z
  apply A.pair.injective
  apply LinearMap.ext
  intro β
  rw [A.symm _ β, A.symm _ β, LinearMap.comp_apply, LinearMap.comp_apply, c.formula, c.adjoint_apply]

theorem annihilator (β : E X) :
    s.restrict β = 0 ↔ ∀ v ∈ (range c.push).map A.clH, A.pair β v = 0 := by
  constructor
  · rintro h _ ⟨_, ⟨z, rfl⟩, rfl⟩
    rw [c.formula, h, map_zero, LinearMap.zero_apply]
  · intro h
    apply c.faithful
    apply LinearMap.ext
    intro η
    obtain ⟨z, hz⟩ := c.lefschetz η η.property
    have he : c.clH z = η := Subtype.ext hz
    rw [← he, ← c.formula]
    exact h _ ⟨_, ⟨z, rfl⟩, rfl⟩

/-- A detected restriction selects an actual surface image, even when
some divisors are contracted. The nonzero scalar witnesses that its
fundamental class belongs to the chosen pushforward range. -/
theorem extract (β : E X) (h : s.restrict β ≠ 0) :
    ∃ (D : IntegralClosedSubscheme s.Y.scheme) (_ : s.Divisor D)
      (hw : Surface (X := X) (imageSubscheme s.g D)),
      let z := fundamentalClass _ _ (imageSubscheme s.g D) hw
      z ∈ range c.push ∧ A.pair β (A.clH z) ≠ 0 := by
  let l := (A.pair β).comp (A.clH.comp c.push)
  have hgen : ∃ (D : IntegralClosedSubscheme s.Y.scheme) (hD : s.Divisor D), l (fundamentalClass _ _ D hD) ≠ 0 := by
    by_contra hn
    have hl : l = 0 := OpenCycleClass.ext _ _ (fun D hd ↦ by
      change l _ = 0
      by_contra h'
      exact hn ⟨D, hd, h'⟩)
    apply h
    apply (c.annihilator β).mpr
    rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
    exact LinearMap.congr_fun hl z
  obtain ⟨D, hd, hn⟩ := hgen
  change A.pair β (A.clH (c.push (fundamentalClass _ _ D hd))) ≠ 0 at hn
  rcases c.image D hd with he | ⟨hw, k, he⟩
  · exact (hn (by rw [he, map_zero, map_zero])).elim
  rw [he, map_smul, map_smul, smul_eq_mul] at hn
  have hk := left_ne_zero_of_mul hn
  refine ⟨D, hd, hw, ⟨k⁻¹ • fundamentalClass _ _ D hd, ?_⟩, right_ne_zero_of_mul hn⟩
  rw [map_smul, he, inv_smul_smul₀ hk]

end Comparison

variable {A s} {ι : Type*} (sections : ι → Section X)
  (C : ∀ i, Comparison A (sections i)) (B : Submodule ℚ (E X)) (α : E X)

/-- Geometric detection for the given class is exactly recovery from
the indicated Chow images modulo the known space. -/
theorem lift_mod_iff :
    (∃ z ∈ ⨆ i, range (C i).push, A.clH z - α ∈ B) ↔
      Separator.Detects A.pair B (fun i ↦ (sections i).restrict) α := by
  let M := fun i ↦ (range (C i).push).map A.clH
  exact (Residual.mem_iff_lift_mod B M α A.clH (fun i ↦ range (C i).push)
    (fun _ ↦ rfl)).symm.trans
    (Separator.recovery_iff _ _ _ M (fun i ↦ (C i).annihilator) α)

include C in
theorem lift (known : B ≤ range A.clH)
    (detect : Separator.Detects A.pair B (fun i ↦ (sections i).restrict) α) :
    ∃ z, A.cl z = α.val := by
  obtain ⟨z, _, hz⟩ := (lift_mod_iff sections C B α).mpr detect
  obtain ⟨b, hb⟩ := known hz
  have he : A.clH (z - b) = α := by rw [map_sub, hb, sub_sub_cancel]
  exact ⟨z - b, congrArg Subtype.val he⟩

end HodgeConjecture.GeometricHodge.Fourfold
