module

public import HodgeConjecture.Realization.Betti.CochainDualComparison
public import HodgeConjecture.Realization.Betti.SubcomplexCochains

@[expose] public section

/-!
# Cohomology of a subspace via its singular simplices
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace HodgeConjecture.SingularMayerVietoris

open CategoryTheory CategoryTheory.Limits HomologicalComplex SingularSubcomplexes

/-- Contravariant cochain comparison along an actual simplicial isomorphism. -/
def pullbackIso {S T : SSet.{0}} (e : S ≅ T) :
    SubcomplexCochains.complex T ≅ SubcomplexCochains.complex S where
  hom := SubcomplexCochains.pullback e.hom
  inv := SubcomplexCochains.pullback e.inv
  hom_inv_id := by
    rw [← SubcomplexCochains.pullback_comp, e.inv_hom_id]
    ext n φ
    rfl
  inv_hom_id := by
    rw [← SubcomplexCochains.pullback_comp, e.hom_inv_id]
    ext n φ
    rfl

/-- Cohomology of contained simplices is the singular cohomology of the actual subtype space. -/
def chartCohomologyIso (X : TopCat.{0}) (U : Set X) (n : ℕ) :
    (SubcomplexCochains.complex (subsetSingular X U).toSSet).homology n ≅
      SingularCochains.Cohomology (TopCat.of U) n :=
  (homologyMapIso (pullbackIso (subsetSingularIso X U)) n).symm

end HodgeConjecture.SingularMayerVietoris
