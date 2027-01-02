module

public import HodgeConjecture.Correspondence.RulingEquations
public import HodgeConjecture.Cycles.GraphPoint
public import Mathlib.AlgebraicGeometry.Pullbacks

/-!
# Intersecting a ruling with its moved return incidence

On the chart where the last homogeneous coordinate is one, the two
maps to the middle quadric are the closed immersions x = 0 and y = 0.
They carry opposite labels for the square root. Their fiber product
over the quadric is the cover itself, including over the branch locus.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.Incidence.MovedRuling

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open RulingEquations SchemeCycles

universe u

variable {R : Type u} [CommRing R] (f : R)

abbrev base (R : Type u) [CommRing R] := Spec (.of R)
abbrev cover := Spec (.of (Cover f))
abbrev line := Spec (.of (Line f))
abbrev surface := Spec (.of (Surface f))

def projection : cover f ⟶ base R :=
  Spec.map (CommRingCat.ofHom (algebraMap R (Cover f)))

instance finite : IsFinite (projection f) := by
  rw [projection, IsFinite.SpecMap_iff]
  exact RingHom.finite_algebraMap.mpr inferInstance

/-- The covering involution sends the square root to its negative. -/
def swap : cover f ⟶ cover f :=
  Spec.map (CommRingCat.ofHom (starRingEnd (Cover f)))

theorem swap_over : swap f ≫ projection f = projection f := by
  rw [swap, projection, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  change star (algebraMap R (Cover f) r) = _
  ext <;> simp

theorem swap_square : swap f ≫ swap f = 𝟙 (cover f) := by
  rw [swap, ← Spec.map_comp, ← Spec.map_id]
  congr 1
  apply CommRingCat.hom_ext
  exact RingHom.ext fun r ↦ star_star r

def label : line f ⟶ cover f :=
  Spec.map (CommRingCat.ofHom (specialize (a := f) (b := C f) C rfl))

def movedLabel : line f ⟶ cover f := label f ≫ swap f

def first : line f ⟶ surface f := Spec.map (CommRingCat.ofHom (left f))
def second : line f ⟶ surface f := Spec.map (CommRingCat.ofHom (right f))
def origin : cover f ⟶ line f := Spec.map (CommRingCat.ofHom (zeroSection f))

instance first_closed : IsClosedImmersion (first f) :=
  IsClosedImmersion.spec_of_surjective _ (left_surjective f)

instance second_closed : IsClosedImmersion (second f) :=
  IsClosedImmersion.spec_of_surjective _ (right_surjective f)

theorem origin_label : origin f ≫ label f = 𝟙 (cover f) := by
  rw [origin, label, ← Spec.map_comp, ← Spec.map_id]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  change zeroSection f (specialize (a := f) (b := C f) C rfl r) = r
  ext <;> simp [zeroSection, specialize]

theorem origin_moved : origin f ≫ movedLabel f = swap f := by
  rw [movedLabel, ← Category.assoc, origin_label, Category.id_comp]

/-- The quotient by the second equation on the first line represents
the scheme intersection. This uses the whole quotient ring. -/
theorem ring_square :
    IsPushout (CommRingCat.ofHom (left f)) (CommRingCat.ofHom (right f))
      (CommRingCat.ofHom (zeroSection f)) (CommRingCat.ofHom (zeroSection f)) where
  w := CommRingCat.hom_ext (both_legs f)
  isColimit' := by
    refine ⟨PushoutCocone.isColimitAux' _ (fun c ↦ ?_)⟩
    let a : Line f →+* c.pt := c.inl.hom
    let b : Line f →+* c.pt := c.inr.hom
    have comm (r : Surface f) : a (left f r) = b (right f r) :=
      DFunLike.congr_fun (congrArg CommRingCat.Hom.hom c.condition) r
    have hk : RingHom.ker (zeroSection f) ≤ RingHom.ker a := by
      rw [ker_zeroSection, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker,
        comm, right_y, map_zero]
    let e := (zeroSection f).liftOfSurjective (zeroSection_surjective f) ⟨a, hk⟩
    have he (r : Line f) : e (zeroSection f r) = a r :=
      RingHom.liftOfSurjective_comp_apply _ _ _ _
    refine ⟨CommRingCat.ofHom e, ?_, ?_, ?_⟩
    · exact CommRingCat.hom_ext (RingHom.ext he)
    · apply CommRingCat.hom_ext
      apply RingHom.ext
      intro z
      obtain ⟨r, rfl⟩ := right_surjective f z
      have eq : zeroSection f (left f r) = zeroSection f (right f r) :=
        DFunLike.congr_fun (both_legs f) r
      change e (zeroSection f (right f r)) = b (right f r)
      rw [← eq, he, comm]
    · intro m ha _
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro z
      obtain ⟨r, rfl⟩ := zeroSection_surjective f z
      have hr : m.hom (zeroSection f r) = a r :=
        DFunLike.congr_fun (congrArg CommRingCat.Hom.hom ha) r
      exact hr.trans (he r).symm

theorem square : IsPullback (origin f) (origin f) (first f) (second f) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (ring_square f)

abbrev intersection := pullback (first f) (second f)

def toBase : surface f ⟶ base R :=
  Spec.map (CommRingCat.ofHom ((algebraMap R[X][X] (Surface f)).comp
    ((C : R[X] →+* R[X][X]).comp C)))

theorem first_over : first f ≫ toBase f = label f ≫ projection f := by
  rw [first, toBase, label, projection, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  change left f (algebraMap R[X][X] (Surface f) (C (C r))) =
    specialize (a := f) (b := C f) C rfl (algebraMap R (Cover f) r)
  ext <;> simp [left, specialize]

theorem second_over : second f ≫ toBase f = movedLabel f ≫ projection f := by
  rw [movedLabel, Category.assoc, swap_over, second, toBase, label, projection,
    ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  change right f (algebraMap R[X][X] (Surface f) (C (C r))) =
    specialize (a := f) (b := C f) C rfl (algebraMap R (Cover f) r)
  ext <;> simp [right, specialize]

/-- The outer map remembers the two labels of a point of the actual
fiber product over the middle surface. -/
def outer : intersection f ⟶ pullback (projection f) (projection f) :=
  pullback.lift (pullback.fst _ _ ≫ label f) (pullback.snd _ _ ≫ movedLabel f) (by
    rw [Category.assoc, Category.assoc, ← first_over, ← second_over,
      ← Category.assoc, ← Category.assoc, pullback.condition])

/-- Under the intersection isomorphism the outer map is the graph
of exchange as a morphism of schemes, including nilpotents. -/
theorem outer_graph :
    (square f).isoPullback.hom ≫ outer f =
      GraphPoint.embedding (projection f) (swap f) (swap_over f) := by
  apply pullback.hom_ext
  · simp [outer, origin_label]
  · simp [outer, origin_moved]

theorem outer_eq :
    outer f = (square f).isoPullback.inv ≫
      GraphPoint.embedding (projection f) (swap f) (swap_over f) := by
  rw [← outer_graph, Iso.inv_hom_id_assoc]

instance outer_closed : IsClosedImmersion (outer f) := by
  rw [outer_eq]
  infer_instance

theorem outer_range :
    Set.range (outer f) =
      Set.range (GraphPoint.embedding (projection f) (swap f) (swap_over f)) := by
  ext w
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨(square f).isoPullback.inv z, congrArg (fun g ↦ g z) (outer_eq f).symm⟩
  · rintro ⟨v, rfl⟩
    exact ⟨(square f).isoPullback.hom v, congrArg (fun g ↦ g v) (outer_graph f)⟩

end HodgeConjecture.Incidence.MovedRuling
