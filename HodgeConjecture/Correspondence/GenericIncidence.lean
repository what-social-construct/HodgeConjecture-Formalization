module

public import HodgeConjecture.Correspondence.FiniteCover
public import HodgeConjecture.Correspondence.SheetDescent
public import HodgeConjecture.Correspondence.ExchangePushforward

/-!
# From generic incidence degrees to a family summand

In a relative composition law it suffices to compare the action of
one graph and the entries of one mixed product. The graph action
already determines the unit on the cover and its sign projector.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.Incidence.PairOver

open AlgebraicGeometry CategoryTheory SchemeCycles Side

universe u

variable {S : Scheme.{u}} [IsNoetherian S] (k : Type u) [Field k]
  (p : S ⟶ Spec (.of k)) [LocallyOfFiniteType p] (P : PairOver S) (m : ℤ)
  (D : RulingCover k p (P.map cover) m)
  (c : Composition (P.Global k p m 1))

/-- Composition in diagram order with the exchange graph as first arrow. -/
def ExchangeAction : Prop :=
  ∀ (U : P.Global k p m 1 cover cover) s hs i j,
    D.entry s hs i j (c.mul D.exchangeGraph U) = D.entry s hs (!i) j U

/-- The familiar graph formula on cycle representatives gives the
required action. Only the involution on the actual cover is used. -/
theorem exchange_of_pushforward (hinv : D.swap ≫ D.swap = 𝟙 _)
    (graph : ∀ z : cyclesOfDegree ℚ (RulingCover.grading k p (P.map cover)) m,
      c.mul D.exchangeGraph (rationalClassMap _ m z) =
        rationalClassMap _ m (D.pushFirst hinv z)) :
    P.ExchangeAction k p m D c := by
  intro U s hs i j
  obtain ⟨z, rfl⟩ := rationalClassMap_surjective (RulingCover.grading k p (P.map cover)) m U
  exact (congrArg (D.entry s hs i j) ((graph z).trans (D.exchange_push hinv z))).trans
    (D.entry_exchange_left _ s hs i j)

theorem exchange_laws (h : P.ExchangeAction k p m D c) :
    c.diag cover = D.diagonal ∧
    c.mul D.exchangeGraph D.exchangeGraph = c.diag cover := by
  have he : c.diag cover = D.diagonal := by
    apply D.ext
    intro s hs i j
    have a := h (c.diag cover) s hs (!i) j
    rw [c.right, Bool.not_not, D.entry_exchange] at a
    rw [← a, D.entry_diagonal]
    cases i <;> cases j <;> decide
  refine ⟨he, ?_⟩
  rw [he]
  apply D.ext
  intro s hs i j
  rw [h, D.entry_exchange, D.entry_diagonal]
  cases i <;> cases j <;> decide

/-- No comparison on all cover products or on an open family is needed.
The mixed comparison concerns just the coefficients on generic pairs. -/
theorem surface_of_generic
    (h : P.ExchangeAction k p m D c)
    (I : P.Global k p m 1 cover family) (J : P.Global k p m 1 family cover)
    (mixed : ∀ s hs i j, D.entry s hs i j (c.mul I J) = if i = j then 0 else 1) :
    let e := -c.mul J (c.mul D.negative I)
    c.mul I J = D.exchangeGraph ∧ c.mul D.negative D.negative = D.negative ∧
      c.mul e e = e ∧
      (∃ v : Factor (⟨cover⟩ : c.Object) ⟨family⟩, v.p = D.negative ∧
        v.projector = e ∧ Nonempty (v.source ≅ v.target)) := by
  intro e
  obtain ⟨hid, hinv⟩ := P.exchange_laws k p m D c h
  have he : c.mul I J = D.exchangeGraph := by
    apply D.ext
    intro s hs i j
    rw [mixed, D.entry_exchange]
  let v := Incidence.surface (T := (⟨cover⟩ : c.Object)) (X := ⟨family⟩)
    D.exchangeGraph hinv I J he
  have hp : v.p = D.negative := by
    exact congrArg (fun u : RulingCover.Chow k p (P.map cover) m ↦
      (1 / 2 : ℚ) • (u - D.exchangeGraph)) hid
  have hv : v.projector = e := by
    have a := surface_projector (T := (⟨cover⟩ : c.Object)) (X := ⟨family⟩)
      D.exchangeGraph hinv I J he
    change v.projector = -c.mul J (c.mul v.p I) at a
    rw [hp] at a
    exact a
  refine ⟨he, ?_, ?_, ⟨v, hp, hv, ⟨v.summandIso⟩⟩⟩
  · rw [← hp]
    exact v.idem
  · rw [← hv]
    exact v.projector_idem

end HodgeConjecture.Incidence.PairOver
