module

public import SemialgMoments.Families.GapLower
public import SemialgMoments.Families.CoreMProof

/-!
# Corollary `raycoeff` for differences of two branches

A germ in `2πi ℐ_q` which is continuous near `0⁺` has a convergent expansion in `r^{1/e}` and
`log r`, and the coefficient of `r^β (log r)^j` lies in `π 𝒮_{q-j}` (`coeff_of_inTwoPiI`; the
proof of Theorem B with `InV` replaced by `InTwoPiI`).  With Corollary `rays`(2) on the rays
`s = a + ξ r` (`varInclusion_affD`) and `s = ξ/r` (`varInclusion_ray`) this is Corollary
`raycoeff` for a difference of two branches: `raycoeff_aff`, `raycoeff_ray`.
-/

open Complex Filter Topology Set MeasureTheory
open OAI.NumberTheory.Transcendence Geo Rect Problem26

@[expose] public section
noncomputable section

namespace SemialgMoments.ArithVar

/-- **Expansion and coefficient bound for `2πi ℐ_q`.** -/
theorem coeff_of_inTwoPiI {q : ℕ} {Δ : ℝ → ℂ} (hΔ : InTwoPiI (q + 1) Δ) {η : ℝ} (hη0 : 0 < η)
    (hηc : ContinuousOn Δ (Ioo 0 η)) :
    ∃ (e : ℕ) (k₀ : ℤ) (J : ℕ) (g : ℕ → ℂ → ℂ), ConvExp Δ e k₀ J g ∧
      ∀ (k : ℤ) (j : ℕ), j ≤ J → FiltVar.piSA (q + 1) j (convCoeff g k₀ k j) := by
  obtain ⟨P, ⟨K, hK⟩, hP⟩ := id hΔ
  obtain ⟨η', hη'0, hη'⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 hP
  have hPc : ContinuousOn P (Ioo 0 (min η η')) := by
    have h2 : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    refine ((hηc.mono (Ioo_subset_Ioo_right (min_le_left _ _))).div_const
      (2 * Real.pi * I)).congr fun t ht => ?_
    have := hη' ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩
    simp only [Set.mem_ofPred_eq] at this
    show P t = Δ t / (2 * Real.pi * I)
    rw [this, mul_div_cancel_left₀ _ h2]
  obtain ⟨e, k₀, J, g, hg⟩ :=
    expHypC_of_coreG (coreG_of_coreM (coreM_holds _)) K P hK ⟨min η η', lt_min hη0 hη'0, hPc⟩
  have hc := hg.const_mul (2 * Real.pi * I) hP
  refine ⟨e, k₀, J, _, hc, fun k j hj => ?_⟩
  by_cases hk : k₀ ≤ k
  · exact piSA_of_plExp' hΔ (fun q' _ => massHyp q') hc.plExp' k hk j hj
  · left
    simp [convCoeff, hk]

/-- A germ which near `0⁺` equals `x ↦ φ x` with `φ` continuous on `(0, t₁]` is continuous on
some `(0, η)`. -/
theorem exists_continuousOn_of_eventually {Δ φ : ℝ → ℂ} {t₁ : ℝ} (ht₁ : 0 < t₁)
    (hφ : ∀ x : ℝ, 0 < x → x ≤ t₁ → ContinuousAt φ x)
    (hΔ : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), Δ r = φ r) :
    ∃ η > 0, ContinuousOn Δ (Ioo 0 η) := by
  obtain ⟨u, hu, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 hΔ
  have hu0 : 0 < u := hu
  refine ⟨min u t₁, lt_min hu0 ht₁, ?_⟩
  refine ContinuousOn.congr (f := φ) (fun x hx => (hφ x hx.1 (hx.2.le.trans
    (min_le_right _ _))).continuousWithinAt) fun x hx => ?_
  exact hsub ⟨hx.1, hx.2.trans_le (min_le_left _ _)⟩

/-- **Corollary `raycoeff` for two branches on the rays `s = a + ξ r`.** -/
theorem raycoeff_aff {q : ℕ} {M : ℕ → ℂ} (hM : HasPres (q + 1) M) {a ξ : ℂ} (ha : a ∈ KZ.Qbar)
    (hξq : ξ ∈ KZ.Qbar) (hξ : ξ ≠ 0) {Δ : ℝ → ℂ} (h : VarOfAffD M a ξ Δ) :
    ∃ (e : ℕ) (k₀ : ℤ) (J : ℕ) (g : ℕ → ℂ → ℂ), ConvExp Δ e k₀ J g ∧
      ∀ (k : ℤ) (j : ℕ), j ≤ J → FiltVar.piSA (q + 1) j (convCoeff g k₀ k j) := by
  have hT := varInclusion_affD hM ha hξq hξ h
  obtain ⟨G, ρ, t₀, t₁, γ, γ', F, F', D, -, -, -, ht₁, -, -, -, -, -, -, -, -, -, -, -, -, hD,
    -, hΔ⟩ := h
  obtain ⟨η, hη, hc⟩ := exists_continuousOn_of_eventually ht₁ (fun x hx hx' => by
    obtain ⟨hd, hDa⟩ := hD x hx hx'
    have h1 : ContinuousAt (fun y : ℝ => (a + ξ * (y : ℂ))⁻¹) x :=
      ((continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).continuousAt).inv₀
        hd
    exact h1.mul (ContinuousAt.comp (f := fun y : ℝ => (a + ξ * (y : ℂ))⁻¹)
      hDa.continuousAt h1)) hΔ
  exact coeff_of_inTwoPiI hT hη hc

/-- **Corollary `raycoeff` for two branches on the rays `s = ξ/r`.** -/
theorem raycoeff_ray {q : ℕ} {M : ℕ → ℂ} (hM : HasPres (q + 1) M) {ζ : ℂ} (hζq : ζ ∈ KZ.Qbar)
    (hζ : ζ ≠ 0) {Δ : ℝ → ℂ} (h : VarOfRay M ζ Δ) :
    ∃ (e : ℕ) (k₀ : ℤ) (J : ℕ) (g : ℕ → ℂ → ℂ), ConvExp Δ e k₀ J g ∧
      ∀ (k : ℤ) (j : ℕ), j ≤ J → FiltVar.piSA (q + 1) j (convCoeff g k₀ k j) := by
  have hT := varInclusion_ray hM hζq hζ h
  obtain ⟨G, ρ, t₀, t₁, γ, γ', F, F', Φ, Φ', -, -, ht₁, -, -, -, -, -, -, -, -, -, -, hΦ, -, -,
    hΔ⟩ := h
  obtain ⟨η, hη, hc⟩ := exists_continuousOn_of_eventually ht₁ (fun x hx hx' => by
    have h1 : ContinuousAt (fun y : ℝ => ζ * (y : ℂ)) x :=
      (continuous_const.mul Complex.continuous_ofReal).continuousAt
    exact (ContinuousAt.comp (f := fun y : ℝ => ζ * (y : ℂ)) (hΦ x hx hx').1.continuousAt h1).sub
      (ContinuousAt.comp (f := fun y : ℝ => ζ * (y : ℂ)) (hΦ x hx hx').2.continuousAt h1))
    hΔ
  exact coeff_of_inTwoPiI hT hη hc

end SemialgMoments.ArithVar
