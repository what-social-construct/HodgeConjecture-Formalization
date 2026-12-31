module

public import HodgeConjecture.Realization.Betti.SingularSupportsPullback
public import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Point supports in a chart

Excise to the two open chart domains. The homeomorphism between them
identifies their relative pairs, including the punctured subspaces.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.SingularSupports

open CategoryTheory HomologicalComplex SingularSubcomplexes

variable {X E : Type} [TopologicalSpace X] [TopologicalSpace E]

/-- Excision to an open neighborhood of a closed point. -/
def openPointEquiv [T1Space X] (U : Set X) (hU : IsOpen U)
    (x : X) (hx : x ∈ U) (n : ℕ) :
    Supported X {x} n ≃ₗ[ℚ] Supported U {⟨x, hx⟩} n := by
  have cover : U ∪ {x}ᶜ = Set.univ := by
    apply Set.eq_univ_of_forall
    intro y
    by_cases h : y = x
    · exact Or.inl (h.symm ▸ hx)
    · exact Or.inr h
  let e := RelativeExcision.excisionIso (space X) U {x}ᶜ hU
    isClosed_singleton.isOpen_compl cover n
  let i : RelativeCochains.complex
        (RelativeUnion.localBoundary (subsetSingular (space X) U) (boundary X {x})) ≅
      RelativeCochains.complex (boundary U (Subtype.val ⁻¹' {x})) :=
    RelativeCochains.pullbackIso (subsetSingularIso (space X) U).symm rfl
  have hs : (Subtype.val : U → X) ⁻¹' {x} = {⟨x, hx⟩} := by
    ext y
    exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
  exact (e ≪≫ homologyMapIso i n).toLinearEquiv.trans (equalityEquiv U hs n)

/-- Transport point supports by the inverse pullback of a homeomorphism. -/
def homeoPointEquiv (g : X ≃ₜ E) (x : X) (n : ℕ) :
    Supported X {x} n ≃ₗ[ℚ] Supported E {g x} n := by
  let i : space X ≅ space E := TopCat.isoOfHomeo g
  have h : i.hom ⁻¹' ({g x} : Set E) ⊆ {x} := fun _ hy ↦ g.injective hy
  have k : i.inv ⁻¹' ({x} : Set X) ⊆ {g x} := by
    intro y hy
    exact (g.symm_apply_eq.mp hy)
  let e := RelativeCochains.pullbackIsoOfLE (TopCat.toSSet.mapIso i)
    (SingularSupportsPullback.pairCondition i.hom h)
    (SingularSupportsPullback.pairCondition i.inv k)
  exact (homologyMapIso e n).toLinearEquiv.symm

/-- A chart identifies the relative cohomology at a point with that at
its coordinate image, via actual excision and maps of singular pairs. -/
def chartEquiv [T1Space X] [T1Space E] (e : OpenPartialHomeomorph X E)
    (x : X) (hx : x ∈ e.source) (n : ℕ) :
    Supported X {x} n ≃ₗ[ℚ] Supported E {e x} n :=
  (openPointEquiv e.source e.open_source x hx n).trans
    ((homeoPointEquiv e.toHomeomorphSourceTarget ⟨x, hx⟩ n).trans
      (openPointEquiv e.target e.open_target (e x) (e.map_source hx) n).symm)

end HodgeConjecture.SingularSupports
