module

public import HodgeConjecture.Realization.FourfoldDetection

/-!
# A detected surface and its signed lift

The fixed support square and the separator-normalized reflection may
differ. They use the same Chow generator. An allowed family containing
all dimension-preserving divisor images therefore suffices.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.GeometricHodge.Fourfold

open AlgebraicGeometry SchemeCycles AmbientCycleClass OpenCycleClass
open LinearMap Specialization

variable {X : Variety} {A : Ambient X}

abbrev Ambient.square (A : Ambient X) (W : IntegralClosedSubscheme X.scheme)
    (hw : Surface (X := X) W) :=
  A.data.supportSquare (by rw [A.dim]; decide) W hw

/-- If the absolute class survives, the fixed projector already contains
the generator itself. This uses both support and coverage of the square. -/
theorem Ambient.generator (A : Ambient X) (W : IntegralClosedSubscheme X.scheme)
    (hw : Surface (X := X) W) (hn : A.cl (fundamentalClass _ _ W hw) ≠ 0) :
    let z := fundamentalClass _ _ W hw
    z ∈ range (A.square W hw).diagram.alg ∧ away X.map 4 W (A.cl z) = 0 := by
  intro z
  have hp : 1 < X.dim := by rw [A.dim]; decide
  have hm : A.cl z ∈ ker (away X.map 4 W) := by
    rw [ker_away_eq_map X.map _ _ 3 A.data.traces (A.data.vanishing hp)
      A.data.residues W hw]
    exact ⟨z, Submodule.subset_span (Set.mem_singleton _), rfl⟩
  refine ⟨?_, mem_ker.mp hm⟩
  let sq := A.square W hw
  obtain ⟨w, hw', he⟩ := sq.ker_eq_map.le hm
  obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp (sq.supported hw')
  have hn' : k ≠ 0 := by
    intro h
    rw [h, zero_smul] at hk
    exact hn (he.symm.trans (by rw [← hk, map_zero]))
  have hmem := (range sq.diagram.alg).smul_mem k⁻¹ hw'
  rw [← hk, inv_smul_smul₀ hn'] at hmem
  exact hmem

/-- Allowed surfaces for the given family. One may enlarge this set. -/
def Section.allows (s : Section X) (W : IntegralClosedSubscheme X.scheme) : Prop :=
  ∃ D, s.Divisor D ∧ W = imageSubscheme s.g D

variable {ι : Type*} (sections : ι → Section X) (C : ∀ i, Comparison A (sections i))
  (B : Submodule ℚ (E X)) (α : E X)

/-- Apply detection to the restriction of the ambient functional to E.
The coefficient lifts the signed difference evaluated at α, on the
very same surface selected by the restriction test. -/
theorem witnessed_difference
    (detect : Separator.Detects A.pair B (fun i ↦ (sections i).restrict) α)
    (φ : Module.Dual ℚ (Betti X.map 2))
    (hB : ∀ b ∈ B, φ b = 0) (ha : φ α ≠ 0) :
    ∃ (i : ι) (W : IntegralClosedSubscheme X.scheme) (hw : Surface (X := X) W)
      (T : Module.End ℚ (Betti X.map 2)),
      let z := fundamentalClass _ _ W hw
      (sections i).allows W ∧ z ∈ range (C i).push ∧
      z ∈ range (A.square W hw).diagram.alg ∧ φ (A.cl z) ≠ 0 ∧
      Function.Involutive T ∧ T (A.cl z) = -A.cl z ∧
      (∀ b ∈ B, T b = b.val) ∧ (∀ x ∈ E X, T x ∈ E X) ∧
      (∀ x, away X.map 4 W (T x) = away X.map 4 W x) ∧
      aVanishingCycle LinearMap.id T α = A.cl ((-2 * (φ α / φ (A.cl z))) • z) ∧
      φ (aVanishingCycle LinearMap.id T α) = -2 * φ α ∧
      φ (aVanishingCycle LinearMap.id T α) ≠ 0 := by
  obtain ⟨β, he⟩ := A.pair.surjective (φ.comp (E X).subtype)
  obtain ⟨i, hi⟩ := detect β (by rw [he]; exact hB) (by rw [he]; exact ha)
  obtain ⟨D, hd, hw, hz, hne⟩ := (C i).extract β hi
  let W := imageSubscheme (sections i).g D
  let z := fundamentalClass _ _ W hw
  rw [he] at hne
  change φ (A.cl z) ≠ 0 at hne
  obtain ⟨hm, hs⟩ := A.generator W hw (fun h ↦ hne (by rw [h, map_zero]))
  have hb : ∀ x ∈ B.map (E X).subtype, φ x = 0 := by
    rintro _ ⟨b, h, rfl⟩
    exact hB b h
  obtain ⟨T, ht, hn, hf, hrest⟩ := exists_separatorReflection A.cl (away X.map 4 W)
    (E X) _ φ α z hb ha (A.typed z) hne hs
  exact ⟨i, W, hw, T, ⟨D, hd, rfl⟩, hz, hm, hne, ht, hn,
    fun b h ↦ hf _ ⟨b, h, rfl⟩, hrest⟩

end HodgeConjecture.GeometricHodge.Fourfold
