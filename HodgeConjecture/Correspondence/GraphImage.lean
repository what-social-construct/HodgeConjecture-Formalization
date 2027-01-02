module

public import HodgeConjecture.Correspondence.GenericSheets
public import HodgeConjecture.Cycles.FinitePushforwardCoefficients
public import HodgeConjecture.Cycles.DivisorSupport

/-!
# Closed image of a reduced top cycle

The finite pushforward has one term of residue degree one on the
image of a closed immersion and no term outside it. This identifies
the image class even if the schemes have several components.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeCycles

universe u

namespace SchemeCycles.TopChow

variable {Z W : Scheme.{u}} [IsNoetherian Z] [IsNoetherian W]
  (k : Type u) [Field k] (q : W ⟶ Spec (.of k)) [LocallyOfFiniteType q]
  (e : Z ⟶ W) [IsClosedImmersion e] (m : ℤ)

local notation "δ" => DimensionFunction.ofLocallyOfFiniteType k W q
local notation "γ" => DimensionFunction.ofLocallyOfFiniteType k Z (e ≫ q)

/-- Degree-weighted finite pushforward of the unique cycle representative
of the reduced top class on the source. -/
def pushReduced (bound : ∀ w, δ w ≤ m) : cyclesOfDegree ℚ δ m := by
  let b := FiniteBoundary.degree_le k q e m bound
  let z := (classEquiv γ m b).symm (reduced γ m b Set.univ)
  refine ⟨finitePushforward ℚ e z.val, ?_⟩
  rw [finitePushforward_eq_closedImmersionPushforward]
  apply closedImmersionPushforward_mem_cyclesOfDegree ℚ γ δ e m _ z.property
  intro V
  rw [supportDegree, ambientGenericPoint_closedImageSubscheme, supportDegree,
    DimensionFunction.ofLocallyOfFiniteType_apply_of_isFinite k q e]

theorem pushReduced_eq (bound : ∀ w, δ w ≤ m) :
    rationalClassMap δ m (pushReduced k q e m bound) = reduced δ m bound (Set.range e) := by
  classical
  let b := FiniteBoundary.degree_le k q e m bound
  let z := (classEquiv γ m b).symm (reduced γ m b Set.univ)
  have hz : rationalClassMap γ m z = reduced γ m b Set.univ :=
    (classEquiv γ m b).apply_symm_apply _
  have he : (pushReduced k q e m bound).val = finitePushforward ℚ e z.val := rfl
  apply TopChow.ext δ m bound
  intro w hw
  rw [atPoint_class, atPoint_reduced, he, finitePushforward_apply_pointSupport]
  split
  · rename_i h
    obtain ⟨x, rfl⟩ := h
    have hx : γ x = m := by
      rw [DimensionFunction.ofLocallyOfFiniteType_apply_of_isFinite k q e]
      exact hw
    have hd := finitePushforwardDegree_eq_residueFieldDegree e (pointSupport Z x)
    rw [ambientGenericPoint_pointSupport, finitePushforwardDegree_of_isClosedImmersion] at hd
    rw [finsum_eq_single _ (⟨x, rfl⟩ : {t : Z // e.base t = e x})]
    · change (residueFieldDegree e x : ℚ) * z.val (pointSupport Z x) = 1
      rw [← hd, ← atPoint_class γ m b x hx z, hz, atPoint_reduced]
      simp
    · intro t ht
      exact (ht (Subtype.ext (e.isClosedEmbedding.injective t.property))).elim
  · rename_i h
    apply finsum_eq_zero_of_forall_eq_zero
    intro t
    exact (h ⟨t.val, t.property⟩).elim

end SchemeCycles.TopChow

namespace Incidence.RulingCover

attribute [local instance] squareNoetherian

variable {Z S T : Scheme.{u}} [IsNoetherian Z] [IsNoetherian S]
  {k : Type u} [Field k] {p : S ⟶ Spec (.of k)} [LocallyOfFiniteType p]
  {π : T ⟶ S} [IsFinite π] {m : ℤ} (D : RulingCover k p π m)

/-- A closed immersion with the same point image as the exchange graph
pushes the reduced top cycle to the exchange class. -/
theorem pushReduced_exchange (e : Z ⟶ pullback π π) [IsClosedImmersion e]
    (h : Set.range e = Set.range (GraphPoint.embedding π D.swap D.over)) :
    rationalClassMap (grading k p π) m
      (TopChow.pushReduced k (Sheets.squareMap π ≫ p) e m D.top) = D.exchangeGraph := by
  rw [TopChow.pushReduced_eq, h]
  rfl

end Incidence.RulingCover
end HodgeConjecture
