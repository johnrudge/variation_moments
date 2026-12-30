module

public import SemialgMoments.Families.Rays1Aff

/-!
# Corollary raycoeff with the bound on the degree in `log r`

The manuscript sets `𝒮_q = 0` for `q < 0`, so the coefficient of `r^β (log r)^j` of a branch
vanishes for `j > n`. `coeff_of_inI`, `raycoeff1_ray`, `raycoeff1_aff` state membership in
`saSpan (n - j)` with truncated subtraction; the versions here add the vanishing.
-/

@[expose] public section
noncomputable section

open Complex Filter Topology Set MeasureTheory Metric unitInterval
open OAI.NumberTheory.Transcendence Geo Rect Problem26

namespace SemialgMoments.ArithVar

open VarN Monodromy BranchClaim

theorem coeff_of_inI' {q : ℕ} {P : ℝ → ℂ} (hP : InI q P) {η : ℝ} (hη0 : 0 < η)
    (hηc : ContinuousOn P (Ioo 0 η)) :
    ∃ (e : ℕ) (k₀ : ℤ) (J : ℕ) (g : ℕ → ℂ → ℂ), ConvExp P e k₀ J g ∧
      ∀ (k : ℤ) (j : ℕ), j ≤ J → convCoeff g k₀ k j ∈ saSpan (q - j) ∧
        (q < j → convCoeff g k₀ k j = 0) := by
  obtain ⟨K, hK⟩ := hP
  have hM := massHyp q K P hK
  obtain ⟨e, k₀, J, g, hg⟩ :=
    expHypC_of_coreG (coreG_of_coreM (coreM_holds _)) K P hK ⟨η, hη0, hηc⟩
  refine ⟨e, k₀, J, g, hg, fun k j hj => ?_⟩
  by_cases hk : k₀ ≤ k
  · exact prop_moving hK hM hg.plExp' k hk j hj
  · simp [convCoeff, hk]

/-- **Corollary raycoeff for one branch on the rays `s = ξ/r`**, with the degree bound. -/
theorem raycoeff1_ray' {n : ℕ} {M : ℕ → ℂ} (hM : HasPres n M) {ζ : ℂ} (hζq : ζ ∈ KZ.Qbar)
    (hζ : ζ ≠ 0) {β : ℝ → ℂ} (h : OneOfRay M ζ β) :
    ∃ (e : ℕ) (k₀ : ℤ) (J : ℕ) (g : ℕ → ℂ → ℂ), ConvExp β e k₀ J g ∧
      ∀ (k : ℤ) (j : ℕ), j ≤ J → convCoeff g k₀ k j ∈ saSpan (n - j) ∧
        (n < j → convCoeff g k₀ k j = 0) := by
  have hI := rays1_ray hM hζq hζ h
  obtain ⟨G, ρ, t₀, t₁, γ, F, Φ, -, -, ht₁, -, -, -, -, -, hΦ, -, hβ⟩ := h
  obtain ⟨η, hη, hc⟩ := exists_continuousOn_of_eventually ht₁ (fun x hx hx' => by
    have h1 : ContinuousAt (fun y : ℝ => ζ * (y : ℂ)) x :=
      (continuous_const.mul Complex.continuous_ofReal).continuousAt
    exact ContinuousAt.comp (f := fun y : ℝ => ζ * (y : ℂ)) (hΦ x hx hx').continuousAt h1) hβ
  exact coeff_of_inI' hI hη hc

/-- **Corollary raycoeff for one branch on the rays `s = a + ξ r`**, with the degree bound. -/
theorem raycoeff1_aff' {n : ℕ} {M : ℕ → ℂ} (hM : HasPres n M) {a ξ : ℂ} (ha : a ∈ KZ.Qbar)
    (hξq : ξ ∈ KZ.Qbar) (hξ : ξ ≠ 0) {β : ℝ → ℂ} (h : OneOfAff M a ξ β) :
    ∃ (e : ℕ) (k₀ : ℤ) (J : ℕ) (g : ℕ → ℂ → ℂ), ConvExp β e k₀ J g ∧
      ∀ (k : ℤ) (j : ℕ), j ≤ J → convCoeff g k₀ k j ∈ saSpan (n - j) ∧
        (n < j → convCoeff g k₀ k j = 0) := by
  have hI := rays1_aff hM ha hξq hξ h
  obtain ⟨G, ρ, t₀, t₁, γ, F, Φ, -, -, -, ht₁, -, -, -, -, -, -, hΦ, -, hβ⟩ := h
  obtain ⟨η, hη, hc⟩ := exists_continuousOn_of_eventually ht₁ (fun x hx hx' => by
    obtain ⟨hd, hΦa⟩ := hΦ x hx hx'
    have h1 : ContinuousAt (fun y : ℝ => (a + ξ * (y : ℂ))⁻¹) x :=
      ((continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).continuousAt).inv₀
        hd
    exact h1.mul (ContinuousAt.comp (f := fun y : ℝ => (a + ξ * (y : ℂ))⁻¹)
      hΦa.continuousAt h1)) hβ
  exact coeff_of_inI' hI hη hc

end SemialgMoments.ArithVar
