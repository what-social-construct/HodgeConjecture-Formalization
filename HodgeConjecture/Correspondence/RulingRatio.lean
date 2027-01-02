module

public import HodgeConjecture.Correspondence.PrimeGerm
public import HodgeConjecture.Correspondence.PrimeLines
public import HodgeConjecture.Cycles.RationalFunctionPresentation

/-!
# The rational function moving the two rulings

In a trivialization put a = z - w t and b = z + w t. The equation
a b = x y identifies y I and a J as ideals, even at the branch.
The ratio is independent of the trivialization by cross multiplication
of sections on overlaps.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace HodgeConjecture.Incidence.RulingMove

open AlgebraicGeometry CategoryTheory SchemeCycles TopologicalSpace

universe u

/-- No cancellation of common components or inversion of 2w is needed. -/
theorem ideal_identity {R : Type u} [CommRing R] (x y a b : R) (eqn : a*b = x*y) :
    Ideal.span {y} * Ideal.span {a,x} = Ideal.span {a} * Ideal.span {y,b} := by
  rw [Ideal.span_insert a {x}, Ideal.span_insert y {b}, Ideal.mul_sup, Ideal.mul_sup]
  simp only [Ideal.span_singleton_mul_span_singleton, eqn, mul_comm y a, mul_comm y x]

variable {X : Scheme.{u}}

/-- Section data on one affine chart of the incidence space, with both
factors written in the same order. -/
structure Chart (I J : IntegralClosedSubscheme X) where
  U : X.affineOpens
  nonempty : Nonempty U.1
  x : Γ(X, U.1)
  y : Γ(X, U.1)
  a : Γ(X, U.1)
  b : Γ(X, U.1)
  eqn : a*b = x*y
  left : I.val.ideal U = Ideal.span {a,x}
  right : J.val.ideal U = Ideal.span {y,b}
  ha : a ≠ 0
  hy : y ≠ 0

namespace Chart

variable {I J : IntegralClosedSubscheme X} (c d : Chart I J)

open RulingEquations in
/-- On x₃ = 1 over the cover, derive all four sections and the equation
from the chart ring and the two restriction maps to affine lines. -/
def ofLines {R : Type u} [CommRing R] [Nontrivial R] (w : R)
    (U : X.affineOpens) (hne : Nonempty U.1) (e : Surface (w ^ 2) ≃+* Γ(X, U.1))
    (hi : I.val.ideal U = (RingHom.ker (restrictLeft w)).map e)
    (hj : J.val.ideal U = (RingHom.ker (restrictRight w)).map e) : Chart I J where
  U := U
  nonempty := hne
  x := e (RulingEquations.x (w ^ 2))
  y := e (RulingEquations.y (w ^ 2))
  a := e (RulingEquations.a w)
  b := e (RulingEquations.b w)
  eqn := by rw [← map_mul, ← map_mul, ab_eq_xy]
  left := by rw [hi, ker_restrictLeft, Ideal.map_span, Set.image_insert_eq,
    Set.image_singleton, Set.pair_comm]
  right := by rw [hj, ker_restrictRight, Ideal.map_span, Set.image_insert_eq,
    Set.image_singleton]
  ha := by simpa only [map_zero] using e.injective.ne (a_ne_zero w)
  hy := by simpa only [map_zero] using e.injective.ne (y_ne_zero (w ^ 2))

/-- The two local presentations agree after clearing denominators on the overlap. -/
def Agree : Prop :=
  let i : c.U.1 ⊓ d.U.1 ⟶ c.U.1 := homOfLE inf_le_left
  let j : c.U.1 ⊓ d.U.1 ⟶ d.U.1 := homOfLE inf_le_right
  X.presheaf.map i.op c.a * X.presheaf.map j.op d.y =
    X.presheaf.map j.op d.a * X.presheaf.map i.op c.y

/-- The equation controls the whole stalk ideals, including any common locus. -/
theorem balanced (z : X) (h : z ∈ c.U.1) :
    Ideal.span {(X.presheaf.germ c.U.1 z h).hom c.y} * primeGerm I z c.U h =
    Ideal.span {(X.presheaf.germ c.U.1 z h).hom c.a} * primeGerm J z c.U h := by
  have he : Ideal.span {c.y} * I.val.ideal c.U = Ideal.span {c.a} * J.val.ideal c.U := by
    rw [c.left, c.right]
    exact ideal_identity c.x c.y c.a c.b c.eqn
  simpa only [primeGerm, Ideal.map_mul, Ideal.map_span, Set.image_singleton] using
    congrArg (Ideal.map (X.presheaf.germ c.U.1 z h).hom) he

variable [IsIntegral X]

theorem mem_generic : genericPoint X ∈ c.U.1 :=
  ((genericPoint_spec X).mem_open_set_iff c.U.1.isOpen).mpr (by simpa using c.nonempty)

theorem germ_ne_zero (z : X) (h : z ∈ c.U.1) (s : Γ(X, c.U.1)) (hs : s ≠ 0) :
    (X.presheaf.germ c.U.1 z h).hom s ≠ 0 := by
  simpa only [map_zero] using (germ_injective_of_isIntegral X z h).ne hs

/-- The actual unit of the generic stalk given by a/y. -/
def ratio : X.functionFieldˣ :=
  Units.mk0 _ (div_ne_zero (c.germ_ne_zero _ c.mem_generic _ c.ha)
    (c.germ_ne_zero _ c.mem_generic _ c.hy))

theorem ratio_germ (z : X) (h : z ∈ c.U.1) :
    (c.ratio : X.functionField) =
      algebraMap (X.presheaf.stalk z) X.functionField ((X.presheaf.germ c.U.1 z h).hom c.a) /
      algebraMap (X.presheaf.stalk z) X.functionField ((X.presheaf.germ c.U.1 z h).hom c.y) := by
  let := c.nonempty
  rw [sectionToFunctionField_through_stalk X c.U.1 ⟨z,h⟩ c.a,
    sectionToFunctionField_through_stalk X c.U.1 ⟨z,h⟩ c.y]
  rfl

theorem ratio_eq (h : c.Agree d) : c.ratio = d.ratio := by
  apply Units.ext
  apply (div_eq_div_iff (c.germ_ne_zero _ c.mem_generic _ c.hy)
    (d.germ_ne_zero _ d.mem_generic _ d.hy)).mpr
  have hm : genericPoint X ∈ c.U.1 ⊓ d.U.1 := ⟨c.mem_generic, d.mem_generic⟩
  have res {V : X.Opens} (i : c.U.1 ⊓ d.U.1 ⟶ V) (s : Γ(X, V)) :
      (X.presheaf.germ _ _ hm).hom (X.presheaf.map i.op s) =
        (X.presheaf.germ V _ (i.le hm)).hom s :=
    X.presheaf.germ_res_apply i _ hm s
  have he := congrArg (X.presheaf.germ _ _ hm).hom h
  rw [map_mul, map_mul, res, res, res, res] at he
  exact he

end Chart

end HodgeConjecture.Incidence.RulingMove
