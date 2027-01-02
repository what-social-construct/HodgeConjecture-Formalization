module

public import RulingIncidence
public import HodgeConjecture.Correspondence.SheetDescent
import Mathlib.Tactic.NormNum

/-!
# Descent of the split ruling degrees

Compute the pairing in the split model over each chosen splitting field.
Descend the resulting numbers to the top Chow group of the original
cover square. Identifying a composite through a given total family with
these readings is a separate comparison.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.RulingDegree

open AlgebraicGeometry CategoryTheory Incidence SchemeCycles

attribute [local instance] RulingCover.squareNoetherian

variable {S T : Scheme.{0}} [IsNoetherian S]
  {k : Type} [Field k] {p : S ⟶ Spec (.of k)} [LocallyOfFiniteType p]
  {π : T ⟶ S} [IsFinite π] {m : ℤ} (D : RulingCover k p π m)

local notation "δ" => DimensionFunction.ofLocallyOfFiniteType k S p

def unsignedTable (s : S) (h : δ s = m) (i j : Bool) : ℚ :=
  let L := (D.split s h).L
  pairing L (sheet L (unsigned L) i) (sheet L (unsigned L) j)

def signedTable (s : S) (h : δ s = m) (i j : Bool) : ℚ :=
  let L := (D.split s h).L
  pairing L (sheet L (signed L) i) (sheet L (signed L) j)

omit [AlgebraicGeometry.IsNoetherian S] [IsFinite π] in
theorem unsignedTable_eq (s : S) (h : δ s = m) (i j : Bool) :
    unsignedTable D s h i j = if i = j then 0 else 1 := by
  cases i <;> cases j <;> simp [unsignedTable, unsigned]

omit [AlgebraicGeometry.IsNoetherian S] [IsFinite π] in
theorem signedTable_eq (s : S) (h : δ s = m) (i j : Bool) :
    signedTable D s h i j = if i = j then -2 else 2 := by
  cases i <;> cases j <;> norm_num [signedTable, signed]

def unsignedGram : RulingCover.Chow k p π m :=
  D.descend (unsignedTable D) (by
    intro s hs i j
    cases i <;> cases j <;> simp [unsignedTable_eq])

def signedGram : RulingCover.Chow k p π m :=
  D.descend (signedTable D) (by
    intro s hs i j
    cases i <;> cases j <;> simp [signedTable_eq])

theorem unsignedGram_eq : unsignedGram D = D.exchangeGraph := by
  apply D.ext
  intro s hs i j
  rw [unsignedGram, D.entry_descend, unsignedTable_eq, D.entry_exchange]

theorem signedGram_eq : signedGram D = (-4 : ℚ) • D.negative := by
  apply D.ext
  intro s hs i j
  rw [signedGram, D.entry_descend, signedTable_eq]
  cases i <;> cases j <;>
    norm_num [RulingCover.negative, RulingCover.entry_diagonal, RulingCover.entry_exchange]

/-- For any proposed mixed composite, the generic model comparison
is equivalent to a single identity on the original square. -/
theorem represents_unsigned_iff (U : RulingCover.Chow k p π m) :
    D.Represents (unsignedTable D) U ↔ U = D.exchangeGraph := by
  rw [← unsignedGram_eq]
  constructor
  · intro h
    apply D.ext
    intro s hs i j
    rw [h s hs i j, unsignedGram, D.entry_descend]
  · rintro rfl s hs i j
    rw [unsignedGram, D.entry_descend]

theorem represents_signed_iff (U : RulingCover.Chow k p π m) :
    D.Represents (signedTable D) U ↔ U = (-4 : ℚ) • D.negative := by
  rw [← signedGram_eq]
  constructor
  · intro h
    apply D.ext
    intro s hs i j
    rw [h s hs i j, signedGram, D.entry_descend]
  · rintro rfl s hs i j
    rw [signedGram, D.entry_descend]

/-- Normalizing the signed degree rule gives the sign idempotent. -/
theorem normalized :
    let e := (-1 / 4 : ℚ) • signedGram D
    e = D.negative ∧ D.convolution e e = e := by
  intro e
  have he : e = D.negative := by
    dsimp only [e]
    rw [signedGram_eq, smul_smul]
    norm_num
  refine ⟨he, ?_⟩
  rw [he]
  exact D.complementary.1

end HodgeConjecture.RulingDegree
