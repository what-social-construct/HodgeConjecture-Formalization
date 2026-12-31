module

public import HodgeConjecture.Geometry.Connected.ChartTest
public import HodgeConjecture.Geometry.SmoothComplexManifold

/-!
# Clopen tests in smooth algebraic coordinates

An affine étale coordinate morphism makes its ring of sections an étale
algebra over the polynomial ring. Evaluations preserve the original
complex constants. A distinguished open on which a test is constant then
gives an open neighborhood in the scheme.
-/

public section

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.AnalyticConnected

open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.ComplexPoints Topology

variable {X : Scheme.{0}} {f : X ⟶ Spec (.of ℂ)} {V : X.Opens}

private theorem chart_const (d : ℕ) (hV : IsAffineOpen V)
    (e : Spec Γ(X, V) ⟶ Spec (.of (MvPolynomial (Fin d) ℂ)))
    (he : e ≫ AffineComplexPoints.structureMorphism (MvPolynomial (Fin d) ℂ) = hV.fromSpec ≫ f)
    (c : ℂ) :
    (Spec.preimage e).hom (MvPolynomial.C c) = constHom (y := f) V c := by
  have h : CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin d) ℂ)) ≫ Spec.preimage e =
      (Scheme.ΓSpecIso (.of ℂ)).inv ≫ f.appLE ⊤ V (by simp) := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, Spec.map_comp,
      ← Scheme.isoSpec_Spec_inv, ← IsAffineOpen.fromSpec_top, IsAffineOpen.SpecMap_appLE_fromSpec]
    exact he
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) c

private def pointTest (A : Set (Scheme.ComplexPoints f)) (V : X.Opens) :
    Set (Γ(X, V) →+* ℂ) :=
  {ρ | ∃ (x : Scheme.ComplexPoints f) (hx : x.Mem V), evalHom x hx = ρ ∧ x ∈ A}

private theorem eval_mem_iff (hV : IsAffineOpen V) (A : Set (Scheme.ComplexPoints f))
    (x : Scheme.ComplexPoints f) (hx : x.Mem V) :
    evalHom x hx ∈ pointTest A V ↔ x ∈ A := by
  constructor
  · rintro ⟨y, hy, he, h⟩
    exact eq_of_evalHom_eq hV hy hx he ▸ h
  · exact fun h ↦ ⟨x, hx, rfl, h⟩

private theorem chart_test (d : ℕ) (hV : IsAffineOpen V)
    [Algebra (MvPolynomial (Fin d) ℂ) Γ(X, V)]
    (hc : ∀ c : ℂ, algebraMap (MvPolynomial (Fin d) ℂ) Γ(X, V) (MvPolynomial.C c) =
      constHom (y := f) V c)
    (A : Set (Scheme.ComplexPoints f)) (hA : IsClopen A) :
    ChartTest (Fin d) (pointTest A V) := by
  intro Z χ hχ hcont
  have hb (z : Z) (c : ℂ) : χ z (constHom (y := f) V c) = c := by
    rw [← hc]
    exact hχ z c
  let g : Z → {x : Scheme.ComplexPoints f // x.Mem V} :=
    fun z ↦ ⟨ofRingHom hV (hb z), ofRingHom_mem hV (hb z)⟩
  have hg (z : Z) : evalHom (g z).val (g z).property = χ z :=
    RingHom.ext fun s ↦ eval_ofRingHom hV (hb z) s (g z).property
  have hcg : Continuous g := by
    apply (isInducing_evalMap (y := f) hV).continuous_iff.mpr
    apply continuous_pi
    intro s
    exact (hcont s).congr fun z ↦ (DFunLike.congr_fun (hg z) s).symm
  have he : {z | χ z ∈ pointTest A V} = (fun z ↦ (g z).val) ⁻¹' A := by
    ext z
    change χ z ∈ pointTest A V ↔ (g z).val ∈ A
    rw [← hg z]
    exact eval_mem_iff hV A (g z).val (g z).property
  rw [he]
  exact hA.preimage (continuous_subtype_val.comp hcg)

/-- The ring-level local test on étale charts gives Zariski-local
constancy of every clopen test in the analytic topology. -/
theorem local_of_smooth (f : X ⟶ Spec (.of ℂ)) (d : ℕ) [SmoothOfRelativeDimension d f]
    (h : ∀ (S : Type) [CommRing S] [Algebra (MvPolynomial (Fin d) ℂ) S]
      [Algebra.Etale (MvPolynomial (Fin d) ℂ) S], ZariskiLocal (Fin d) S)
    (A : Set (Scheme.ComplexPoints f)) (hA : IsClopen A) (x : Scheme.ComplexPoints f) :
    ∃ U : X.Opens, x.Mem U ∧ ∀ y : Scheme.ComplexPoints f, y.Mem U → (y ∈ A ↔ x ∈ A) := by
  obtain ⟨V, hV, e, hx, he, hw⟩ := exists_etaleCoordinates d x
  let _ : Algebra (MvPolynomial (Fin d) ℂ) Γ(X, V) := (Spec.preimage e).hom.toAlgebra
  have he' : Etale (Spec.map (Spec.preimage e)) := by rwa [Spec.map_preimage]
  have : Algebra.Etale (MvPolynomial (Fin d) ℂ) Γ(X, V) :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mp he'
  have hc (c : ℂ) : algebraMap (MvPolynomial (Fin d) ℂ) Γ(X, V) (MvPolynomial.C c) =
      constHom (y := f) V c := chart_const d hV e hw c
  have hb (y : Scheme.ComplexPoints f) (hy : y.Mem V) : OverBase (Fin d) (evalHom y hy) := by
    intro c
    rw [hc, evalHom_apply, eval_constHom]
  obtain ⟨b, hbx, htest⟩ := h Γ(X, V) (pointTest A V) (chart_test d hV hc A hA)
    (evalHom x hx) (hb x hx)
  refine ⟨X.basicOpen b, (mem_basicOpen_iff hx).mpr hbx, fun y hy ↦ ?_⟩
  have hyV : y.Mem V := hy.mono (X.basicOpen_le b)
  rw [← eval_mem_iff hV A y hyV, ← eval_mem_iff hV A x hx]
  exact htest (evalHom y hyV) (hb y hyV) ((mem_basicOpen_iff hyV).mp hy)

end HodgeConjecture.AnalyticConnected
