module

public import Mathlib.CategoryTheory.Idempotents.Karoubi

/-!
# Extension by factoring a projector through a parameter object

Use the parameter object with its twist already included. Composition is
written in diagram order. Restriction only needs to be faithful on
endomorphisms of the parameter object, never on the ambient space.
-/

@[expose] public section

set_option autoImplicit false

namespace HodgeConjecture.Incidence

open CategoryTheory CategoryTheory.Idempotents

variable {C D : Type*} [Category* C] [Category* D] {T X : C}

/-- A retraction after projecting on the parameter object T. -/
structure Factor (T X : C) where
  p : T ⟶ T
  A : T ⟶ X
  B : X ⟶ T
  idem : p ≫ p = p
  norm : p ≫ A ≫ B ≫ p = p

namespace Factor

variable (w : Factor T X)

def projector : X ⟶ X := w.B ≫ w.p ≫ w.A

theorem norm_assoc : w.p ≫ w.A ≫ w.B ≫ w.p ≫ w.A = w.p ≫ w.A := by
  simpa only [Category.assoc] using congrArg (fun f ↦ f ≫ w.A) w.norm

theorem projector_idem : w.projector ≫ w.projector = w.projector := by
  simp only [projector, Category.assoc, w.norm_assoc]

def source : Karoubi C := ⟨T, w.p, w.idem⟩
def target : Karoubi C := ⟨X, w.projector, w.projector_idem⟩

/-- The actual inclusion and retraction give the summand isomorphism. -/
def summandIso : w.source ≅ w.target where
  hom := ⟨w.p ≫ w.A, by
    change w.p ≫ (w.p ≫ w.A) ≫ (w.B ≫ w.p ≫ w.A) = w.p ≫ w.A
    simp only [Category.assoc, w.norm_assoc]
    rw [← Category.assoc w.p w.p, w.idem]⟩
  inv := ⟨w.B ≫ w.p, by
    change (w.B ≫ w.p ≫ w.A) ≫ (w.B ≫ w.p) ≫ w.p = w.B ≫ w.p
    simp only [Category.assoc, w.idem, w.norm]⟩
  hom_inv_id := by
    apply Karoubi.hom_ext
    change (w.p ≫ w.A) ≫ (w.B ≫ w.p) = w.p
    rw [Category.assoc, w.norm]
  inv_hom_id := by
    apply Karoubi.hom_ext
    change (w.B ≫ w.p) ≫ (w.p ≫ w.A) = w.B ≫ w.p ≫ w.A
    rw [Category.assoc, ← Category.assoc w.p w.p, w.idem]

/-- An arbitrary realization functor transports the factorization. -/
def map (F : C ⥤ D) : Factor (F.obj T) (F.obj X) where
  p := F.map w.p
  A := F.map w.A
  B := F.map w.B
  idem := by rw [← F.map_comp, w.idem]
  norm := by simp only [← F.map_comp, w.norm]

theorem map_projector (F : C ⥤ D) :
    F.map w.projector = (w.map F).projector := by
  simp only [projector, map, Functor.map_comp]

end Factor

variable (F : C ⥤ D) (w : Factor (F.obj T) (F.obj X))

/-- Any lifts of the incidences work. Only the two parameter identities
are reflected across restriction. -/
def ofLifts (hinj : Function.Injective (F.map (X := T) (Y := T)))
    (p : T ⟶ T) (A : T ⟶ X) (B : X ⟶ T)
    (hp : F.map p = w.p) (hA : F.map A = w.A) (hB : F.map B = w.B) :
    Factor T X where
  p := p
  A := A
  B := B
  idem := hinj (by rw [Functor.map_comp, hp, w.idem])
  norm := hinj (by simp only [Functor.map_comp, hp, hA, hB, w.norm])

/-- Extend the open factorization. The parameter projector is unique.
The ambient projector can depend on the two lifts. -/
theorem extend (hT : Function.Bijective (F.map (X := T) (Y := T)))
    (ha : Function.Surjective (F.map (X := T) (Y := X)))
    (hb : Function.Surjective (F.map (X := X) (Y := T))) :
    ∃ v : Factor T X, F.map v.p = w.p ∧ F.map v.A = w.A ∧ F.map v.B = w.B ∧
      F.map v.projector = w.projector ∧ (∀ p : T ⟶ T, F.map p = w.p → p = v.p) ∧
      Nonempty (v.source ≅ v.target) := by
  obtain ⟨p, hp⟩ := hT.surjective w.p
  obtain ⟨A, hA⟩ := ha w.A
  obtain ⟨B, hB⟩ := hb w.B
  let v := ofLifts F w hT.injective p A B hp hA hB
  refine ⟨v, hp, hA, hB, ?_, fun p' h ↦ hT.injective (h.trans hp.symm), ⟨v.summandIso⟩⟩
  change F.map (B ≫ p ≫ A) = _
  rw [Functor.map_comp, Functor.map_comp, hB, hp, hA]
  rfl

/-- Two extensions of the same parameter projector have canonically
identified summands via their displayed factorizations. This does not
assert equality of the ambient endomorphisms. -/
def compare (hinj : Function.Injective (F.map (X := T) (Y := T)))
    (v v' : Factor T X) (h : F.map v.p = F.map v'.p) : v.target ≅ v'.target :=
  v.summandIso.symm ≪≫ eqToIso (show v.source = v'.source from by
    apply Karoubi.ext (P := v.source) (Q := v'.source) rfl
    change v.p ≫ 𝟙 T = 𝟙 T ≫ v'.p
    rw [Category.comp_id, Category.id_comp, hinj h]) ≪≫ v'.summandIso

end HodgeConjecture.Incidence
