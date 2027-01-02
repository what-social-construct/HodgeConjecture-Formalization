module

public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.Morphisms.SurjectiveOnStalks

/-!
# Coverage on the square of a split cover

A point in the image of a section factors through that section over
its own residue field. This keeps both projections over the same
field when lifting a point on the square.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.SchemeCycles.DoubleFiber

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

variable {S T B P Y : Scheme.{u}}

private theorem fixed (q : P ⟶ B) (t : B ⟶ P) (ht : t ≫ q = 𝟙 B) (x : B) :
    P.fromSpecResidueField (t x) ≫ q ≫ t = P.fromSpecResidueField (t x) := by
  have : SurjectiveOnStalks (t ≫ q) := by rw [ht]; infer_instance
  have := SurjectiveOnStalks.of_comp t q
  have hi : IsIso (t.residueFieldMap x) := by
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    refine ⟨(t.residueFieldMap x).hom.injective, ?_⟩
    intro a
    obtain ⟨b, rfl⟩ := B.residue_surjective x a
    obtain ⟨c, rfl⟩ := t.stalkMap_surjective x b
    exact ⟨P.residue (t x) c, rfl⟩
  apply (cancel_epi (Spec.map (t.residueFieldMap x))).mp
  rw [← Category.assoc, t.SpecMap_residueFieldMap_fromSpecResidueField,
    Category.assoc, ← Category.assoc t, ht, Category.id_comp]

private theorem through_section (q : P ⟶ B) (t : Bool → (B ⟶ P))
    (ht : ∀ i, t i ≫ q = 𝟙 B) (cov : ∀ z : P, ∃ (i : Bool) (x : B), t i x = z)
    (g : Y ⟶ P) (w : Y) :
    ∃ i, Y.fromSpecResidueField w ≫ g ≫ q ≫ t i = Y.fromSpecResidueField w ≫ g := by
  obtain ⟨i,x,hx⟩ := cov (g w)
  have h : P.fromSpecResidueField (g w) ≫ q ≫ t i = P.fromSpecResidueField (g w) := by
    rw [← hx]
    exact fixed _ _ (ht i) x
  refine ⟨i, ?_⟩
  rw [← Category.assoc, ← g.SpecMap_residueFieldMap_fromSpecResidueField, Category.assoc, h]

/-- If the two sections cover a base change of T, the four ordered pairs
of sections cover the points on its relative square over that base. -/
theorem cover (π : T ⟶ S) (u : B ⟶ S) (a : Bool → (B ⟶ T))
    (over : ∀ i, a i ≫ π = u)
    (hcov : ∀ z : (pullback π u : Scheme), ∃ (i : Bool) (x : B),
      (pullback.lift (a i) (𝟙 B) (by simp [over])) x = z)
    (w : (pullback (pullback.fst π π ≫ π) u : Scheme)) :
    ∃ (i j : Bool) (x : B),
      (pullback.lift (a i) (a j) ((over i).trans (over j).symm)) x =
        pullback.fst (pullback.fst π π ≫ π) u w := by
  let p := pullback.fst π π ≫ π
  let r := pullback.fst p u
  let b := pullback.snd p u
  let d := (pullback p u : Scheme).fromSpecResidueField w
  let t (i : Bool) : B ⟶ pullback π u := pullback.lift (a i) (𝟙 B) (by simp [over])
  have ht (i : Bool) : t i ≫ pullback.snd π u = 𝟙 B := pullback.lift_snd _ _ _
  have leg (l : pullback π π ⟶ T) (hl : l ≫ π = p) :
      ∃ i, d ≫ b ≫ a i = d ≫ r ≫ l := by
    let g : pullback p u ⟶ pullback π u := pullback.lift (r ≫ l) b
      (by rw [Category.assoc, hl]; exact pullback.condition)
    obtain ⟨i, hi⟩ := through_section (pullback.snd π u) t ht hcov g w
    refine ⟨i, ?_⟩
    simpa only [g, t, Category.assoc, pullback.lift_fst, pullback.lift_snd_assoc, d] using
      congrArg (fun m ↦ m ≫ pullback.fst π u) hi
  obtain ⟨i, hi⟩ := leg (pullback.fst π π) rfl
  obtain ⟨j, hj⟩ := leg (pullback.snd π π) pullback.condition.symm
  let l : B ⟶ pullback π π := pullback.lift (a i) (a j) ((over i).trans (over j).symm)
  have h : d ≫ b ≫ l = d ≫ r := by
    apply pullback.hom_ext
    · simpa only [l, Category.assoc, pullback.lift_fst] using hi
    · simpa only [l, Category.assoc, pullback.lift_snd] using hj
  refine ⟨i, j, b w, ?_⟩
  have e := congrArg (fun m ↦ m (default : Spec ((pullback p u : Scheme).residueField w))) h
  simpa only [Scheme.Hom.comp_apply, d, Scheme.fromSpecResidueField_apply] using e

end HodgeConjecture.SchemeCycles.DoubleFiber
