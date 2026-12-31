module

public import HodgeConjecture.Cycles.ProperCurveFinite
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.GroupTheory.CosetCover

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.SchemeCycles

open AlgebraicGeometry CategoryTheory TopologicalSpace

variable {k A : Type} [Field k] [Infinite k] [CommRing A] [Algebra k A]
  (G : ℕ → Submodule k A) [GradedAlgebra G]

omit [Infinite k] in
private theorem positive_form (z : Proj G) :
    ∃ (n : ℕ) (a : A), 0 < n ∧ a ∈ G n ∧ z ∈ Proj.basicOpen G a := by
  by_contra! h
  apply z.not_irrelevant_le
  rw [HomogeneousIdeal.irrelevant_le]
  intro i hi a ha
  exact of_not_not (h i a hi ha)

/-- Finitely many projective points lie in a common homogeneous basic open. -/
theorem form_avoiding_finite {T : Type} [Finite T] (t : T → Proj G) :
    ∃ (d : ℕ) (b : A), 0 < d ∧ b ∈ G d ∧ ∀ y, t y ∈ Proj.basicOpen G b := by
  classical
  let _ := Fintype.ofFinite T
  choose n a hn ha hx using fun y ↦ positive_form G (t y)
  let d := ∏ y, n y
  have hd : 0 < d := Finset.prod_pos fun y _ ↦ hn y
  let P : T → Submodule k (G d) := fun y ↦
    ((t y).asHomogeneousIdeal.toIdeal.restrictScalars k).comap (G d).subtype
  have hP (y : T) : P y ≠ ⊤ := by
    obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem n (Finset.mem_univ y)
    have hm' : 0 < m := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h, mul_zero] at hm
      exact hd.ne' hm
    have he : a y ^ m ∈ G d := by
      rw [show d = m * n y from hm.trans (Nat.mul_comm _ _)]
      exact SetLike.pow_mem_graded m (ha y)
    have hpow : t y ∈ Proj.basicOpen G (a y ^ m) := by
      rw [Proj.basicOpen_pow G _ _ hm']
      exact hx y
    intro h
    rw [Proj.mem_basicOpen] at hpow
    exact hpow (show (⟨a y ^ m, he⟩ : G d) ∈ P y by rw [h]; exact Submodule.mem_top)
  have hu : (⋃ i, (P i : Set (G d))) ≠ Set.univ := by
    intro h
    obtain ⟨i, hi⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ h
    exact hP i hi
  obtain ⟨b, hb⟩ := (Set.ne_univ_iff_exists_notMem _).mp hu
  exact ⟨d, b.val, hd, b.property, fun y h ↦ hb (Set.mem_iUnion.mpr ⟨y, h⟩)⟩

omit [Infinite k] in
private theorem homogeneous_separating (x z : Proj G) (hx : IsClosed ({x} : Set (Proj G)))
    (hne : z ≠ x) :
    ∃ (n : ℕ) (a : A), 0 < n ∧ a ∈ G n ∧ z ∈ Proj.basicOpen G a ∧ x ∉ Proj.basicOpen G a := by
  obtain ⟨s, hs⟩ := (ProjectiveSpectrum.isClosed_iff_zeroLocus G {x}).mp hx
  have hz : z ∉ ProjectiveSpectrum.zeroLocus G s := by rw [← hs]; exact hne
  have hx' : x ∈ ProjectiveSpectrum.zeroLocus G s := by rw [← hs]; exact Set.mem_singleton _
  rw [ProjectiveSpectrum.mem_zeroLocus] at hz hx'
  obtain ⟨r, hr, hrz⟩ := Set.not_subset.mp hz
  have h₁ : z ∈ Proj.basicOpen G r := hrz
  have h₂ : x ∉ Proj.basicOpen G r := fun h ↦ h (hx' hr)
  rw [Proj.basicOpen_eq_iSup_proj] at h₁ h₂
  obtain ⟨m, hm⟩ := Opens.mem_iSup.mp h₁
  have hrm : GradedRing.proj G m r ∈ G m := ((DirectSum.decompose G r) m).property
  obtain ⟨n, b, hn, hb, hbz⟩ := positive_form G z
  refine ⟨m + n, GradedRing.proj G m r * b, Nat.add_pos_right _ hn,
    SetLike.mul_mem_graded hrm hb, ?_, ?_⟩
  · rw [Proj.basicOpen_mul]
    exact ⟨hm, hbz⟩
  · rw [Proj.basicOpen_mul]
    exact fun h ↦ h₂ (Opens.mem_iSup.mpr ⟨m, h.1⟩)

variable {C : Scheme.{0}} [IsIntegral C] [IsNoetherian C]
  (j : C ⟶ Proj G) [IsClosedImmersion j]

/-- A pair of forms of the same positive degree, without a common zero
on the curve. The first form vanishes at x but not at the generic point. -/
theorem curve_pencil_at (hC : topologicalKrullDim C = 1)
    (x : C) (hx : x ≠ genericPoint C) :
    ∃ (d : ℕ) (f g : A), 0 < d ∧ f ∈ G d ∧ g ∈ G d ∧
      j (genericPoint C) ∈ Proj.basicOpen G f ∧ j x ∉ Proj.basicOpen G f ∧
      ∀ y : C, j y ∈ Proj.basicOpen G f ∨ j y ∈ Proj.basicOpen G g := by
  have hc := j.isClosedMap _ (isClosed_singleton_of_curve_ne_genericPoint hC.le hx)
  rw [Set.image_singleton] at hc
  obtain ⟨n, a, hn, ha, hη, hax⟩ :=
    homogeneous_separating G (j x) (j (genericPoint C)) hc (j.injective.ne hx.symm)
  let S := {y : C | j y ∉ Proj.basicOpen G a}
  have hs : IsClosed S := ((Proj.basicOpen G a).isOpen.preimage j.continuous).isClosed_compl
  have : Finite S := (finite_of_curve_closed_notMem_genericPoint hC.le hs (not_not.mpr hη)).to_subtype
  obtain ⟨m, b, hm, hb, hby⟩ := form_avoiding_finite G (fun y : S ↦ j y.val)
  have hb' : b ^ n ∈ G (m * n) := by rw [Nat.mul_comm]; exact SetLike.pow_mem_graded n hb
  refine ⟨m * n, a ^ m, b ^ n, Nat.mul_pos hm hn, SetLike.pow_mem_graded m ha, hb', ?_⟩
  rw [Proj.basicOpen_pow G a m hm, Proj.basicOpen_pow G b n hn]
  exact ⟨hη, hax, fun y ↦ or_iff_not_imp_left.mpr (fun hy ↦ hby ⟨y, hy⟩)⟩

/-- An integral projective curve admits a basepoint-free pencil separating
a closed point from the generic point, without any smoothness hypothesis. -/
theorem curve_pencil (hC : topologicalKrullDim C = 1) :
    ∃ (d : ℕ) (f g : A), 0 < d ∧ f ∈ G d ∧ g ∈ G d ∧
      j (genericPoint C) ∈ Proj.basicOpen G f ∧ (∃ x : C, j x ∉ Proj.basicOpen G f) ∧
      ∀ y : C, j y ∈ Proj.basicOpen G f ∨ j y ∈ Proj.basicOpen G g := by
  have : Nontrivial C := by
    by_contra! h
    have := topologicalKrullDim_zero_of_discreteTopology C
    rw [hC] at this
    exact not_le_of_gt zero_lt_one this
  obtain ⟨x, hx⟩ := exists_ne (genericPoint C)
  obtain ⟨d, f, g, hd, hf, hg, hη, hfx, h⟩ := curve_pencil_at G j hC x hx
  exact ⟨d, f, g, hd, hf, hg, hη, ⟨x, hfx⟩, h⟩

end HodgeConjecture.SchemeCycles
