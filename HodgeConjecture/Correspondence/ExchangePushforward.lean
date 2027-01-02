module

public import HodgeConjecture.Correspondence.CoverConvolution
public import HodgeConjecture.Cycles.IsomorphismTransport
public import HodgeConjecture.Cycles.DivisorSupport

/-!
# The exchange graph acts by finite pushforward

For a global involution of the cover, compute the degree-weighted
pushforward on the actual cycle group of the relative square. Its
action on top Chow is left convolution with the reduced exchange graph.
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
  (hinv : D.swap ≫ D.swap = 𝟙 T)

attribute [local instance] squareNoetherian

local notation "γ" => grading k p π
local notation "W" => pullback π π

include hinv in
omit [AlgebraicGeometry.IsNoetherian S] [IsFinite π] in
theorem changeFirst_square : D.changeFirst ≫ D.changeFirst = 𝟙 W := by
  apply pullback.hom_ext <;> simp [changeFirst, hinv]

def firstIso : W ≅ W :=
  ⟨D.changeFirst, D.changeFirst, D.changeFirst_square hinv, D.changeFirst_square hinv⟩

/-- The actual finite pushforward preserves degree on the cover square. -/
def pushFirst (z : cyclesOfDegree ℚ γ m) : cyclesOfDegree ℚ γ m := by
  let e := D.firstIso hinv
  refine ⟨finitePushforward ℚ e.hom z.val, ?_⟩
  rw [finitePushforward_eq_closedImmersionPushforward]
  apply closedImmersionPushforward_mem_cyclesOfDegree ℚ γ γ e.hom m _ z.property
  intro Z
  rw [supportDegree, ambientGenericPoint_closedImageSubscheme, supportDegree]
  change γ (D.changeFirst (ambientGenericPoint Z)) = _
  rw [degree, degree]
  exact congrArg (DimensionFunction.ofLocallyOfFiniteType k S p)
    (congrArg (fun f ↦ f (ambientGenericPoint Z)) D.changeFirst_over)

set_option maxHeartbeats 800000 in
theorem exchange_push (z : cyclesOfDegree ℚ γ m) :
    rationalClassMap γ m (D.pushFirst hinv z) =
      D.convolution D.exchangeGraph (rationalClassMap γ m z) := by
  apply D.ext
  intro s hs i j
  rw [entry_exchange_left, entry, entry, TopChow.atPoint_class, TopChow.atPoint_class]
  have hv : (D.pushFirst hinv z).val = finitePushforward ℚ (D.firstIso hinv).hom z.val := rfl
  rw [hv]
  rw [finitePushforward_eq_closedImmersionPushforward, closedImmersionPushforward_iso_apply,
    closedImage_pointSupport]
  have he : (D.split s hs).pair i j ≫ D.changeFirst = (D.split s hs).pair (!i) j := by
    apply pullback.hom_ext <;> simp [Sheets.pair, changeFirst, D.exchange]
  have hw : (D.firstIso hinv).inv.base ((D.split s hs).pair i j default) =
      (D.split s hs).pair (!i) j default := congrArg (fun f ↦ f default) he
  rw [hw]

end HodgeConjecture.Incidence.RulingCover
