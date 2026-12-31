module

public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.Pullbacks

/-!
# Gluing two chart maps along an embedded scheme

The two open charts need only cover the image of the source. The
result records its value on each chart, including the lift to that chart.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.GeometricHodge.Pencil

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

variable {C X U V Y S : Scheme.{0}}

private theorem glue_two (A B : C.Opens) (cover : ∀ x : C, x ∈ A ∨ x ∈ B)
    (a : (A : Scheme) ⟶ Y) (b : (B : Scheme) ⟶ Y)
    (h : pullback.fst A.ι B.ι ≫ a = pullback.snd _ _ ≫ b) :
    ∃ p : C ⟶ Y, A.ι ≫ p = a ∧ B.ι ≫ p = b := by
  let W : Bool → C.Opens := fun t ↦ if t then B else A
  have hc : IsOpenCover W := by
    apply top_unique
    intro x _
    rcases cover x with hx | hx
    · exact Opens.mem_iSup.mpr ⟨false, hx⟩
    · exact Opens.mem_iSup.mpr ⟨true, hx⟩
  let 𝒰 := C.openCoverOfIsOpenCover W hc
  let m : ∀ t, 𝒰.X t ⟶ Y := fun t ↦ by
    change (W t : Scheme) ⟶ Y
    cases t
    · exact a
    · exact b
  have hm : ∀ s t, pullback.fst (𝒰.f s) (𝒰.f t) ≫ m s = pullback.snd _ _ ≫ m t := by
    intro s t
    change Bool at s t
    cases s <;> cases t
    · have e : pullback.fst A.ι A.ι = pullback.snd A.ι A.ι :=
        (cancel_mono A.ι).mp pullback.condition
      exact congrArg (· ≫ a) e
    · exact h
    · change pullback.fst B.ι A.ι ≫ b = pullback.snd B.ι A.ι ≫ a
      simpa only [pullbackSymmetry_hom_comp_fst_assoc, pullbackSymmetry_hom_comp_snd_assoc] using
        congrArg ((pullbackSymmetry B.ι A.ι).hom ≫ ·) h.symm
    · have e : pullback.fst B.ι B.ι = pullback.snd B.ι B.ι :=
        (cancel_mono B.ι).mp pullback.condition
      exact congrArg (· ≫ b) e
  exact ⟨𝒰.glueMorphisms m hm, 𝒰.ι_glueMorphisms m hm false, 𝒰.ι_glueMorphisms m hm true⟩

/-- Glue compatible maps on two charts whose inverse images cover C. -/
theorem glue (j : C ⟶ X) (i : U ⟶ X) (l : V ⟶ X) [IsOpenImmersion i] [IsOpenImmersion l]
    (cover : ∀ x : C, j x ∈ i.opensRange ∨ j x ∈ l.opensRange)
    (a : U ⟶ Y) (b : V ⟶ Y)
    (h : pullback.fst i l ≫ a = pullback.snd _ _ ≫ b)
    (π : Y ⟶ S) (q : X ⟶ S) (ha : a ≫ π = i ≫ q) (hb : b ≫ π = l ≫ q) :
    ∃ p : C ⟶ Y, p ≫ π = j ≫ q ∧
      (∀ x : C, j x ∈ i.opensRange → ∃ u : U, i u = j x ∧ p x = a u) ∧
      (∀ x : C, j x ∈ l.opensRange → ∃ v : V, l v = j x ∧ p x = b v) := by
  let A := j ⁻¹ᵁ i.opensRange
  let B := j ⁻¹ᵁ l.opensRange
  have hi : Set.range (A.ι ≫ j) ⊆ Set.range i := by
    rintro _ ⟨x, rfl⟩
    exact x.property
  have hl : Set.range (B.ι ≫ j) ⊆ Set.range l := by
    rintro _ ⟨x, rfl⟩
    exact x.property
  let u := IsOpenImmersion.lift i (A.ι ≫ j) hi
  let v := IsOpenImmersion.lift l (B.ι ≫ j) hl
  have hu : u ≫ i = A.ι ≫ j := IsOpenImmersion.lift_fac ..
  have hv : v ≫ l = B.ι ≫ j := IsOpenImmersion.lift_fac ..
  have hw : (pullback.fst A.ι B.ι ≫ u) ≫ i = (pullback.snd A.ι B.ι ≫ v) ≫ l := by
    rw [Category.assoc, Category.assoc, hu, hv, pullback.condition_assoc]
  have hh : pullback.fst A.ι B.ι ≫ u ≫ a = pullback.snd A.ι B.ι ≫ v ≫ b := by
    simpa only [pullback.lift_fst_assoc, pullback.lift_snd_assoc, Category.assoc] using
      congrArg ((pullback.lift _ _ hw) ≫ ·) h
  obtain ⟨p, hp, hp'⟩ := glue_two A B cover (u ≫ a) (v ≫ b) hh
  refine ⟨p, ?_, ?_, ?_⟩
  · refine Scheme.hom_ext_of_forall _ _ fun x ↦ ?_
    rcases cover x with hx | hx
    · refine ⟨A, hx, ?_⟩
      rw [← Category.assoc, hp, Category.assoc, ha, ← Category.assoc, hu, Category.assoc]
    · refine ⟨B, hx, ?_⟩
      rw [← Category.assoc, hp', Category.assoc, hb, ← Category.assoc, hv, Category.assoc]
  · intro x hx
    let z : A := ⟨x, hx⟩
    exact ⟨u z, congrArg (fun m : (A : Scheme) ⟶ X ↦ m z) hu,
      congrArg (fun m : (A : Scheme) ⟶ Y ↦ m z) hp⟩
  · intro x hx
    let z : B := ⟨x, hx⟩
    exact ⟨v z, congrArg (fun m : (B : Scheme) ⟶ X ↦ m z) hv,
      congrArg (fun m : (B : Scheme) ⟶ Y ↦ m z) hp'⟩

end HodgeConjecture.GeometricHodge.Pencil
