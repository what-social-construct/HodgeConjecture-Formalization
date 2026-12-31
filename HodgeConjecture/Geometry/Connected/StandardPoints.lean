module

public import HodgeConjecture.Geometry.Connected.ChartTest
public import HodgeConjecture.Geometry.Connected.Selected

/-! # Transporting a clopen test to the roots of a standard étale presentation -/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.AnalyticConnected

open AlgebraicGeometry.Scheme.ComplexPoints Filter Topology Polynomial

variable {ι : Type} {S : Type} [CommRing S] [Algebra (MvPolynomial ι ℂ) S]
    (L : StandardEtalePresentation (MvPolynomial ι ℂ) S)

/-- A complex point evaluates polynomials in the distinguished generator
by substituting its base coordinates and its value on the generator. -/
theorem eval_presentation (ρ : S →+* ℂ) (hρ : OverBase ι ρ)
    (q : Polynomial (MvPolynomial ι ℂ)) :
    ρ (Polynomial.aeval L.x q) =
      polyFun q ((fun i ↦ ρ (algebraMap (MvPolynomial ι ℂ) S (MvPolynomial.X i))), ρ L.x) := by
  have h : ρ.comp (algebraMap (MvPolynomial ι ℂ) S) =
      MvPolynomial.eval (fun i ↦ ρ (algebraMap (MvPolynomial ι ℂ) S (MvPolynomial.X i))) := by
    refine MvPolynomial.ringHom_ext (fun r ↦ ?_) (fun i ↦ ?_)
    · rw [MvPolynomial.eval_C]
      exact hρ r
    · rw [MvPolynomial.eval_X]
      rfl
  rw [Polynomial.aeval_def, Polynomial.hom_eval₂, h, polyFun, Polynomial.eval_map]

private def chartCoords (ρ : S →+* ℂ) : (ι → ℂ) × ℂ :=
  ((fun i ↦ ρ (algebraMap (MvPolynomial ι ℂ) S (MvPolynomial.X i))), ρ L.x)

private def chartDomain : Set ((ι → ℂ) × ℂ) :=
  {z | polyFun L.f z = 0 ∧ polyFun L.g z ≠ 0}

private theorem chart_mem (ρ : S →+* ℂ) (hρ : OverBase ι ρ) :
    chartCoords L ρ ∈ chartDomain L := by
  change polyFun L.f (chartCoords L ρ) = 0 ∧ polyFun L.g (chartCoords L ρ) ≠ 0
  rw [chartCoords, ← eval_presentation L ρ hρ, ← eval_presentation L ρ hρ,
    L.hasMap.1, map_zero]
  exact ⟨rfl, (L.hasMap.2.map ρ).ne_zero⟩

private theorem chart_lift (z : chartDomain L) :
    ∃ ρ : S →+* ℂ, OverBase ι ρ ∧ chartCoords L ρ = z.val := by
  let _ : Algebra (MvPolynomial ι ℂ) ℂ := (MvPolynomial.eval z.val.1).toAlgebra
  have hev (q : Polynomial (MvPolynomial ι ℂ)) :
      Polynomial.aeval z.val.2 q = polyFun q z.val := by
    rw [Polynomial.aeval_def, polyFun, Polynomial.eval_map]
    rfl
  have hmap : L.HasMap z.val.2 := by
    refine ⟨?_, ?_⟩
    · rw [hev]
      exact z.property.1
    · rw [hev]
      exact Ne.isUnit z.property.2
  let ρ : S →+* ℂ := ((L.P.lift z.val.2 hmap).comp L.equivRing.toAlgHom).toRingHom
  have hbase (r : MvPolynomial ι ℂ) :
      ρ (algebraMap _ S r) = MvPolynomial.eval z.val.1 r := by
    change L.P.lift _ hmap (L.equivRing (algebraMap _ S r)) = _
    rw [AlgEquiv.commutes, AlgHom.commutes]
    rfl
  refine ⟨ρ, fun c ↦ ?_, Prod.ext ?_ ?_⟩
  · rw [hbase, MvPolynomial.eval_C]
  · funext i
    exact (hbase (MvPolynomial.X i)).trans (MvPolynomial.eval_X i)
  · change L.P.lift _ hmap (L.equivRing L.x) = _
    rw [L.equivRing_x, StandardEtalePair.lift_X]

/-- The same fraction formula gives continuity of the lifted family and
uniqueness of the lift at each point. -/
private theorem chart_fraction (s : S) :
    ∃ (q : Polynomial (MvPolynomial ι ℂ)) (n : ℕ), ∀ ρ : S →+* ℂ, OverBase ι ρ →
      ρ s = polyFun q (chartCoords L ρ) / polyFun L.g (chartCoords L ρ) ^ n := by
  obtain ⟨q, n, h⟩ := L.exists_mul_aeval_x_g_pow_eq_aeval_x s
  refine ⟨q, n, fun ρ hρ ↦ ?_⟩
  apply eq_div_of_mul_eq (pow_ne_zero _ (chart_mem L ρ hρ).2)
  have he := congrArg ρ h
  rw [map_mul, map_pow, eval_presentation L ρ hρ, eval_presentation L ρ hρ] at he
  exact he

/-- A clopen test selects roots locally constantly on the open chart where
the denominator of the presentation is nonzero. -/
theorem standard_choice [Fintype ι] (A : Set (S →+* ℂ)) (hA : ChartTest ι A) :
    ∃ B : Set ((ι → ℂ) × ℂ),
      (∀ x t, polyFun L.f (x, t) = 0 → polyFun L.g (x, t) ≠ 0 → StableAt L.f B x t) ∧
      ∀ ρ : S →+* ℂ, OverBase ι ρ →
        (((fun i ↦ ρ (algebraMap (MvPolynomial ι ℂ) S (MvPolynomial.X i))), ρ L.x) ∈ B ↔
          ρ ∈ A) := by
  choose χ hχ hc using chart_lift L
  have hcont (s : S) : Continuous (fun z ↦ χ z s) := by
    obtain ⟨q, n, he⟩ := chart_fraction L s
    have he' (z : chartDomain L) : χ z s = polyFun q z.val / polyFun L.g z.val ^ n := by
      rw [he _ (hχ z), hc]
    simp only [he']
    exact ((continuous_polyFun q).comp continuous_subtype_val).div
      (((continuous_polyFun L.g).comp continuous_subtype_val).pow n)
      (fun z ↦ pow_ne_zero _ z.property.2)
  have hcl := hA (chartDomain L) χ hχ hcont
  obtain ⟨B, hB, hb⟩ := IsInducing.subtypeVal.isOpen_iff.mp hcl.isOpen
  obtain ⟨D, hD, hd⟩ := IsInducing.subtypeVal.isOpen_iff.mp hcl.isClosed.isOpen_compl
  have hBD (z : (ι → ℂ) × ℂ) (hz : z ∈ chartDomain L) : z ∈ D ↔ z ∉ B := by
    change (⟨z, hz⟩ : chartDomain L) ∈ Subtype.val ⁻¹' D ↔
      (⟨z, hz⟩ : chartDomain L) ∉ Subtype.val ⁻¹' B
    rw [hd, hb]
    rfl
  refine ⟨B, ?_, ?_⟩
  · intro x t hf hg
    by_cases hx : (x,t) ∈ B
    · filter_upwards [hB.mem_nhds hx] with z hz
      exact fun _ ↦ iff_of_true hz hx
    · have hne := (continuous_polyFun L.g).continuousAt.eventually_ne hg
      filter_upwards [hD.mem_nhds ((hBD _ ⟨hf, hg⟩).mpr hx), hne] with z hz hgz
      exact fun hfz ↦ iff_of_false ((hBD z ⟨hfz, hgz⟩).mp hz) hx
  · intro ρ hρ
    let z : chartDomain L := ⟨chartCoords L ρ, chart_mem L ρ hρ⟩
    have he : χ z = ρ := by
      refine RingHom.ext fun s ↦ ?_
      obtain ⟨q, n, hq⟩ := chart_fraction L s
      rw [hq _ (hχ z), hc, hq _ hρ]
    change z ∈ Subtype.val ⁻¹' B ↔ ρ ∈ A
    rw [hb, Set.mem_ofPred_eq, he]

end HodgeConjecture.AnalyticConnected
