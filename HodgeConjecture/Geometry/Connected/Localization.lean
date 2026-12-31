module

public import HodgeConjecture.Geometry.Connected.ChartTest

/-! # From standard étale charts to étale algebras -/

@[expose] public noncomputable section

set_option autoImplicit false

namespace HodgeConjecture.AnalyticConnected

/-- It suffices to find a distinguished neighbourhood of constancy for each
clopen test on a standard étale chart. Clearing denominators shrinks this to
a distinguished neighbourhood in the original algebra. -/
theorem etale_local {ι : Type} [Fintype ι]
    (h : ∀ (T : Type) [CommRing T] [Algebra (MvPolynomial ι ℂ) T],
      StandardEtalePresentation (MvPolynomial ι ℂ) T → ZariskiLocal ι T)
    (S : Type) [CommRing S] [Algebra (MvPolynomial ι ℂ) S]
    [Algebra.Etale (MvPolynomial ι ℂ) S] : ZariskiLocal ι S := by
  intro A hA ρ hρ
  have : (RingHom.ker ρ).IsPrime := RingHom.ker_isPrime _
  obtain ⟨b, hbQ, hstd⟩ :=
    Algebra.IsEtaleAt.exists_isStandardEtale (R := MvPolynomial ι ℂ) (RingHom.ker ρ)
  have hb : ρ b ≠ 0 := by simpa [RingHom.mem_ker] using hbQ
  let T := Localization.Away b
  let res : (T →+* ℂ) → S →+* ℂ := fun τ ↦ τ.comp (algebraMap S T)
  have base (τ : T →+* ℂ) : OverBase ι (res τ) ↔ OverBase ι τ := by
    simp only [OverBase, res, RingHom.comp_apply,
      IsScalarTower.algebraMap_apply (MvPolynomial ι ℂ) S T]
  have htest : ChartTest ι (res ⁻¹' A) := by
    intro Z χ hχ hc
    exact hA Z (fun z ↦ res (χ z)) (fun z ↦ (base _).mpr (hχ z))
      (fun s ↦ hc (algebraMap S T s))
  let lift : ∀ σ : S →+* ℂ, σ b ≠ 0 → (T →+* ℂ) :=
    fun σ hs ↦ IsLocalization.Away.lift (S := T) b (g := σ) (Ne.isUnit hs)
  have hres (σ : S →+* ℂ) (hs : σ b ≠ 0) : res (lift σ hs) = σ :=
    RingHom.ext fun s ↦ IsLocalization.Away.lift_eq b (Ne.isUnit hs) s
  have hlift (σ : S →+* ℂ) (hs : σ b ≠ 0) (hσ : OverBase ι σ) : OverBase ι (lift σ hs) :=
    (base _).mp (by rwa [hres])
  obtain ⟨u, hu, hloc⟩ := h T hstd.nonempty_standardEtalePresentation.some
    (res ⁻¹' A) htest (lift ρ hb) (hlift ρ hb hρ)
  obtain ⟨k, c, hc⟩ := IsLocalization.Away.surj (S := T) b u
  have hnum (σ : S →+* ℂ) (hs : σ b ≠ 0) : lift σ hs u * σ b ^ k = σ c := by
    have he (s : S) : lift σ hs (algebraMap S T s) = σ s := DFunLike.congr_fun (hres σ hs) s
    simpa only [map_mul, map_pow, he] using congrArg (lift σ hs) hc
  refine ⟨b * c, ?_, ?_⟩
  · rw [map_mul, ← hnum ρ hb]
    exact mul_ne_zero hb (mul_ne_zero hu (pow_ne_zero _ hb))
  intro σ hσ hs
  rw [map_mul, mul_ne_zero_iff] at hs
  have hsu : lift σ hs.1 u ≠ 0 := by
    intro hz
    apply hs.2
    rw [← hnum σ hs.1, hz, zero_mul]
  simpa only [Set.mem_preimage, hres] using hloc (lift σ hs.1) (hlift σ hs.1 hσ) hsu

end HodgeConjecture.AnalyticConnected
