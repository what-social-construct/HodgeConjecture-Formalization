module

public import HodgeConjecture.LinearAlgebra.CollapseObstruction
public import HodgeConjecture.Realization.GeometricCollapse

/-!
# The two obstructions for the actual collapse

The algebraic part is the preimage of the cycle map's range under inclusion
in Betti cohomology. This definition does not assume Hodge type of every
cycle. One can use a smaller witnessed subspace in the exact sequence.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture

open AlgebraicGeometry CategoryTheory LinearMap SingularCochains SingularHomologyEvaluation
open CollapseObstruction

namespace Collapse

variable {X Y : TopCat.{0}} {n : ℕ} (q : X ⟶ Y) (E : Submodule ℚ (Cohomology X n))

/-- No finiteness or cyclicity of the homology kernel is required. -/
def evaluate : E →ₗ[ℚ] Module.Dual ℚ (ker (push q n)) :=
  (ker (push q n)).subtype.dualMap.comp ((evaluation X n).toLinearMap.comp E.subtype)

theorem ker_evaluate :
    ker (evaluate q E) = (range (cohomologyPullback q n).hom).comap E.subtype := by
  apply SetLike.ext
  intro α
  rw [mem_ker, Submodule.mem_comap]
  change evaluate q E α = 0 ↔ ∃ w, cohomologyPullback q n w = α.val
  rw [descends_iff]
  constructor
  · intro h γ hγ
    exact LinearMap.congr_fun h ⟨γ, hγ⟩
  · intro h
    exact LinearMap.ext (fun γ ↦ h γ γ.property)

/-- The right-hand obstruction uses the image of E, even if the
vanishing space is large and E evaluates to zero. -/
theorem obstruction_sequence (C : Submodule ℚ E) :
    let e := evaluate q E
    Function.Injective (includeKernel e C) ∧
    range (includeKernel e C) = ker (evalQuot e C) ∧
    Function.Surjective (evalQuot e C) :=
  shortExact _ C

end Collapse

namespace GeometricHodge

variable {X : Scheme.{0}} {f : X ⟶ Spec (.of ℂ)} [IsNoetherian X] [LocallyOfFiniteType f]
  {d p : ℕ} [SmoothOfRelativeDimension d f] {Y : TopCat.{0}}

/-- The exact criterion for the chosen Hodge test and any cycle map. -/
theorem at_iff_collapse (cl : Chow f d p →ₗ[ℚ] Betti f p) (q : SchemeBetti.space f ⟶ Y) :
    let E := hodgeClasses f d p
    let C := (range cl).comap E.subtype
    let e := Collapse.evaluate q E
    At f d p cl ↔ (range (cohomologyPullback q (2 * p)).hom).comap E.subtype ≤ C ∧
      C.map e = range e := by
  intro E C e
  have he : At f d p cl ↔ C = ⊤ := by
    rw [eq_top_iff]
    exact ⟨fun h α _ ↦ h α α.property, fun h α ha ↦ h (show (⟨α, ha⟩ : E) ∈ ⊤ from trivial)⟩
  rw [he, coverage_iff e C, Collapse.ker_evaluate]

end GeometricHodge

end HodgeConjecture
