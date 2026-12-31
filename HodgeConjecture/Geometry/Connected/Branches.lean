module

public import HodgeConjecture.Geometry.Connected.Selected
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.Separable

/-!
# Holomorphic dependence of a selection of simple roots

At a parameter with only simple roots the implicit function theorem
provides one local branch for each root. On a common neighborhood
these remain distinct, so the degree bound rules out additional roots.
A locally constant choice on the hypersurface then gives a fixed
product of holomorphic factors near the original parameter.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeConjecture.AnalyticConnected

open AlgebraicGeometry.Scheme.ComplexPoints Filter Topology Polynomial
open scoped ContDiff Classical

variable {ι : Type} [Fintype ι] {P : Polynomial (MvPolynomial ι ℂ)}
  {A : Set ((ι → ℂ) × ℂ)}

omit [Fintype ι] in
private theorem simple_card (hm : P.Monic) (x : ι → ℂ)
    (hs : ∀ u, polyFun P (x, u) = 0 → polyFun (Polynomial.derivative P) (x, u) ≠ 0) :
    (P.map (MvPolynomial.eval x)).roots.toFinset.card = P.natDegree := by
  have sep : (P.map (MvPolynomial.eval x)).Separable := by
    apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).mpr
    intro u
    rw [derivative_map]
    exact or_iff_not_imp_left.mpr fun h ↦ hs u (not_not.mp h)
  rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots sep),
    ← (IsAlgClosed.splits _).natDegree_eq_card_roots, hm.natDegree_map]

private theorem branch (x : ι → ℂ) (u : ℂ) (hu : polyFun P (x, u) = 0)
    (hd : polyFun (Polynomial.derivative P) (x, u) ≠ 0) (hs : StableAt P A x u) :
    ∃ ψ : (ι → ℂ) → ℂ, ψ x = u ∧ DifferentiableAt ℂ ψ x ∧
      ∀ᶠ y in 𝓝 x, polyFun P (y, ψ y) = 0 ∧ ((y, ψ y) ∈ A ↔ (x, u) ∈ A) := by
  obtain ⟨O, hO, hO', hxu⟩ := mem_nhds_iff.mp hs
  obtain ⟨W, _, ψ, hW, hx, _, _, he, hψ, _⟩ :=
    exists_analyticImplicitFunction (contDiff_polyFun P) hu
      (by rw [deriv_polyFun]; exact hd) hO' hxu
  refine ⟨ψ, he, (hψ x hx).2.2.2.differentiableAt (by simp), ?_⟩
  filter_upwards [hW.mem_nhds hx] with y hy
  obtain ⟨_, h₁, h₂, _⟩ := hψ y hy
  exact ⟨h₁, hO h₂ h₁⟩

omit [Fintype ι] in
private theorem branches_injective {R : Finset ℂ} (x : ι → ℂ) (ψ : R → (ι → ℂ) → ℂ)
    (he : ∀ u, ψ u x = u.val) (hd : ∀ u, ContinuousAt (ψ u) x) :
    ∀ᶠ y in 𝓝 x, Function.Injective (fun u ↦ ψ u y) := by
  suffices h : ∀ᶠ y in 𝓝 x, ∀ u v, ψ u y = ψ v y → u = v from
    h.mono fun _ hy _ _ ↦ hy _ _
  refine eventually_all.mpr fun u ↦ eventually_all.mpr fun v ↦ ?_
  by_cases h : u = v
  · exact Eventually.of_forall fun _ _ ↦ h
  have hne : ψ u x ≠ ψ v x := by
    rw [he, he]
    exact fun e ↦ h (Subtype.ext e)
  filter_upwards [((hd u).ne_iff_eventually_ne (hd v)).mp hne]
    with y hy
  exact fun e ↦ False.elim (hy e)

/-- At a simple fiber, a stable selection of roots yields a holomorphic
factor in the parameter and the extra polynomial variable. -/
theorem selected_differentiable (hm : P.Monic) (x : ι → ℂ) (t : ℂ)
    (hs : ∀ u, polyFun P (x, u) = 0 →
      polyFun (Polynomial.derivative P) (x, u) ≠ 0 ∧ StableAt P A x u) :
    DifferentiableAt ℂ (selected P A) (x, t) := by
  let R := (P.map (MvPolynomial.eval x)).roots.toFinset
  have hr (u : R) : polyFun P (x, u.val) = 0 :=
    (Polynomial.mem_roots (hm.map _).ne_zero).mp (Multiset.mem_toFinset.mp u.property)
  choose ψ he hd hψ using fun u : R ↦
    branch x u.val (hr u) (hs _ (hr u)).1 (hs _ (hr u)).2
  let g (u : R) (z : (ι → ℂ) × ℂ) := if (x, u.val) ∈ A then z.2 - ψ u z.1 else 1
  have hg (u : R) : DifferentiableAt ℂ (g u) (x, t) := by
    by_cases hu : (x, u.val) ∈ A
    · simp only [g, ite_eq_left hu]
      exact differentiableAt_snd.sub ((hd u).comp (x, t) differentiableAt_fst)
    · simp only [g, ite_eq_right hu]
      exact differentiableAt_const _
  have hh : DifferentiableAt ℂ (fun z ↦ ∏ u, g u z) (x, t) :=
    (HasFDerivAt.finsetProd (u := Finset.univ) (g := g)
      (fun u _ ↦ (hg u).hasFDerivAt)).differentiableAt
  refine hh.congr_of_eventuallyEq ?_
  have h₁ := (continuousAt_fst (p := (x, t))).tendsto.eventually
    (branches_injective x ψ he (fun u ↦ (hd u).continuousAt))
  have h₂ := (continuousAt_fst (p := (x, t))).tendsto.eventually
    (eventually_all.mpr hψ)
  filter_upwards [h₁, h₂] with z hz hz'
  have hR : Finset.univ.image (fun u ↦ ψ u z.1) =
      (P.map (MvPolynomial.eval z.1)).roots.toFinset := by
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hw
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hm.map _).ne_zero).mpr
        (hz' u).1)
    · rw [Finset.card_image_of_injective _ hz, Finset.card_univ, Fintype.card_coe,
        show R.card = P.natDegree from simple_card hm x (fun u hu ↦ (hs u hu).1)]
      exact (Multiset.toFinset_card_le _).trans
        ((Polynomial.card_roots' _).trans natDegree_map_le)
  unfold selected
  rw [← hR, Finset.prod_image hz.injOn]
  refine Finset.prod_congr rfl fun u _ ↦ ?_
  simp only [g, (hz' u).2]

end HodgeConjecture.AnalyticConnected
