module

public import HodgeConjecture.Realization.Betti.PointPullback
public import HodgeConjecture.Realization.Betti.RelativeCochainsNaturality
public import HodgeConjecture.Realization.Betti.PuncturedHomotopy

/-!
# Punctured homotopies and the relative boundary

The relative point class is a residue. Naturality of the connecting
map therefore lets us compare pullbacks by a homotopy on the punctured
spaces alone.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.SingularSupports

open CategoryTheory DerivativeHomotopy AngularCohomology

variable {d : ℕ} {Z : Type} [TopologicalSpace Z] (z : Z)

/-- Restrict the actual cochain pullback to the boundary from the complement. -/
theorem pointPull_residue (k : C(Z, Fin d → ℂ)) (hk : ∀ w, k w = 0 → w = z)
    (n : ℕ) (u : H (Fin d → ℂ) n) :
    pointPull z 0 k hk (n + 1) (residue _ {0} n u) =
      residue _ {z} n (SingularCochains.cohomologyPullback
        (TopCat.ofHom (punctured z k hk)) n u) := by
  have h : Set.MapsTo (TopCat.ofHom k) ({z}ᶜ : Set Z) ({0}ᶜ : Set (Fin d → ℂ)) :=
    fun w hw h0 ↦ hw (hk w h0)
  have he := RelativeCochains.connecting_subtype_naturality (TopCat.ofHom k)
    {z}ᶜ {0}ᶜ h (TopCat.ofHom (punctured z k hk)) rfl n
  exact congrArg (fun f ↦ f u) he

/-- In positive dimension the relative boundary is onto. In dimension
zero both maps already coincide. -/
theorem pointPull_eq_of_punctured_homotopy (k i : C(Z, Fin d → ℂ))
    (hk : ∀ w, k w = 0 → w = z) (hi : ∀ w, i w = 0 → w = z)
    (h : ContinuousMap.Homotopic (punctured z k hk) (punctured z i hi)) :
    pointPull z 0 k hk (2 * d) = pointPull z 0 i hi (2 * d) := by
  cases d with
  | zero => exact pointPull_congr z 0 (fun _ ↦ Subsingleton.elim _ _) hk hi _
  | succ d =>
    apply LinearMap.ext
    intro u
    obtain ⟨v, hv⟩ := (originBoundary (d + 1) (2 * d + 1) (by omega)).surjective u
    rw [← hv, originBoundary_apply]
    exact (pointPull_residue z k hk _ v).trans
      ((congrArg (fun f ↦ residue _ {z} (2 * d + 1) (f v))
        (SingularHomotopy.cohomologyPullback_eq_of_homotopic h _)).trans
          (pointPull_residue z i hi _ v).symm)

end HodgeConjecture.SingularSupports
