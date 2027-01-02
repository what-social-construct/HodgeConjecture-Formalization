module

public import HodgeConjecture.Correspondence.CoverConvolution

/-!
# Descent of generic pairings on a double cover

A system of four coefficients per generic base point comes from the
original square exactly when it agrees on pairs with the same image.
Simultaneous sheet exchange gives a sufficient condition, even if a
generic field extension does not separate any additional points.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.Incidence.RulingCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeCycles Sheets

universe u

variable {S T : Scheme.{u}} [IsNoetherian S]
  {k : Type u} [Field k] {p : S ⟶ Spec (.of k)} [LocallyOfFiniteType p]
  {π : T ⟶ S} [IsFinite π] {m : ℤ} (D : RulingCover k p π m)

attribute [local instance] squareNoetherian

local notation "δ" => DimensionFunction.ofLocallyOfFiniteType k S p
local notation "γ" => grading k p π
local notation "H" => Chow k p π m

variable (b : ∀ s : S, DimensionFunction.ofLocallyOfFiniteType k S p s = m → Bool → Bool → ℚ)

/-- Coefficients on geometric pairs must agree above each original point. -/
def Compatible : Prop :=
  ∀ s h i j r t, (D.split s h).pair i j default = (D.split s h).pair r t default →
    b s h i j = b s h r t

def Represents (U : H) : Prop := ∀ s h i j, D.entry s h i j U = b s h i j

theorem represents_compatible {U : H} (hU : D.Represents b U) : D.Compatible b := by
  intro s h i j r t e
  rw [← hU s h i j, ← hU s h r t]
  simp only [entry, e]

/-- Top Chow descent, including uniqueness on the entire relative square.
The class is assembled over the original points, without a transfer degree. -/
theorem descent_iff : (∃! U, D.Represents b U) ↔ D.Compatible b := by
  constructor
  · rintro ⟨U,hU,_⟩
    exact D.represents_compatible b hU
  intro hb
  have lift (w : (pullback π π : Scheme)) (hw : γ w = m) :
      ∃ i j, (D.split (squareMap π w) ((degree w).symm.trans hw)).pair i j default = w :=
    (D.split _ _).exhaustive w rfl
  choose i j hij using lift
  let f (w : (pullback π π : Scheme)) (hw : γ w = m) :=
    b (squareMap π w) ((degree w).symm.trans hw) (i w hw) (j w hw)
  have hf (s : S) (h : δ s = m) (r t : Bool) (w : (pullback π π : Scheme)) (hw : γ w = m)
      (e : (D.split s h).pair r t default = w) : f w hw = b s h r t := by
    have hs : squareMap π w = s := by rw [← e, pair_over]
    subst s
    exact hb _ _ _ _ _ _ ((hij w hw).trans e.symm)
  have hu : D.Represents b (D.assemble f) := by
    intro s h r t
    rw [entry_assemble]
    exact hf s h r t _ _ rfl
  exact ⟨_, hu, fun U hU ↦ D.ext fun s h r t ↦ (hU s h r t).trans (hu s h r t).symm⟩

omit [AlgebraicGeometry.IsNoetherian S] in
theorem compatible_of_exchange
    (h : ∀ s hs i j, b s hs (!i) (!j) = b s hs i j) : D.Compatible b := by
  intro s hs i j r t e
  have eq : (i = j) ↔ (r = t) := by
    have f (u v : Bool) : (D.split s hs).pair u v default ∈
        Set.range (GraphPoint.embedding π (𝟙 T) (Category.id_comp π)) ↔ u = v := by
      rw [Sheets.mem_graph, Category.comp_id, (D.split s hs).distinct.eq_iff, eq_comm]
    rw [← f, ← f, e]
  have cases' : (i = r ∧ j = t) ∨ (i = !r ∧ j = !t) := by
    revert eq
    cases i <;> cases j <;> cases r <;> cases t <;> decide
  rcases cases' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rfl
  · exact h s hs r t

/-- The canonical lift for simultaneously invariant sheet data. -/
def descend (h : ∀ s hs i j, b s hs (!i) (!j) = b s hs i j) : H :=
  ((D.descent_iff b).mpr (D.compatible_of_exchange b h)).choose

theorem entry_descend (h : ∀ s hs i j, b s hs (!i) (!j) = b s hs i j)
    (s : S) (hs : δ s = m) (i j : Bool) :
    D.entry s hs i j (D.descend b h) = b s hs i j :=
  ((D.descent_iff b).mpr (D.compatible_of_exchange b h)).choose_spec.1 s hs i j

end HodgeConjecture.Incidence.RulingCover
