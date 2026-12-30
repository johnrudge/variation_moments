module

public import SemialgMoments.Families.Packaging
public import SemialgMoments.Families.RayDeg
public import SemialgMoments.Families.RayCoeff

/-!
# Corollaries rays and raycoeff for the branches of `H` on the rays `s = ξ/r`

On the ray `s = ζ⁻¹/r` a branch of `H(s) = G(1/s)/s` is `ζ r β(r)` with `β` a branch of `G` on
the ray `t = ζ r` (`OneOfRay`), and a difference of two branches of `H` is `ζ r Δ(r)` with `Δ` a
difference of two branches of `G` (`VarOfRay`). (On the rays `s = a + ξ r`, `OneOfAff` and
`VarOfAffD` are already branches of `H`.)

* (`rays1_ray_H`, Corollary rays (1) for `H` on `s = ξ/r`, is in Families/Rays1);
* `raycoeff1_ray_H`, `raycoeff_ray_H`: Corollary raycoeff for one branch and for two branches
  of `H` on `s = ξ/r`, every `n`;
* `raycoeff_aff_all`: Corollary raycoeff for two branches on `s = a + ξ r`, every `n` (including
  `n = 0`, where the difference vanishes).
-/

@[expose] public section
noncomputable section

open Complex Filter Topology Set MeasureTheory Metric unitInterval
open OAI.NumberTheory.Transcendence Geo Rect Problem26

namespace SemialgMoments.ArithVar

open VarN Monodromy BranchClaim

/-- **Corollary raycoeff for one branch of `H` on the rays `s = ξ/r`.** -/
theorem raycoeff1_ray_H {n : ℕ} {M : ℕ → ℂ} (hM : HasPres n M) {ζ : ℂ} (hζq : ζ ∈ KZ.Qbar)
    (hζ : ζ ≠ 0) {β : ℝ → ℂ} (h : OneOfRay M ζ β) :
    ∃ (e : ℕ) (k₀ : ℤ) (J : ℕ) (g : ℕ → ℂ → ℂ),
      ConvExp (fun r => ζ * ((r : ℝ) : ℂ) * β r) e k₀ J g ∧
      ∀ (k : ℤ) (j : ℕ), j ≤ J → convCoeff g k₀ k j ∈ saSpan (n - j) ∧
        (n < j → convCoeff g k₀ k j = 0) := by
  have hI := rays1_ray_H hM hζq hζ h
  obtain ⟨G, ρ, t₀, t₁, γ, F, Φ, -, -, ht₁, -, -, -, -, -, hΦ, -, hβ⟩ := h
  obtain ⟨η, hη, hc⟩ := exists_continuousOn_of_eventually ht₁ (Δ := fun r => ζ * ((r : ℝ) : ℂ) * β r) (φ := fun r : ℝ =>
      ζ * ((r : ℝ) : ℂ) * Φ (ζ * (r : ℂ))) (fun x hx hx' => by
    have h1 : ContinuousAt (fun y : ℝ => ζ * (y : ℂ)) x :=
      (continuous_const.mul Complex.continuous_ofReal).continuousAt
    exact h1.mul (ContinuousAt.comp (f := fun y : ℝ => ζ * (y : ℂ))
      (hΦ x hx hx').continuousAt h1)) (by
    filter_upwards [hβ] with r hr
    show _ = _; rw [hr])
  exact coeff_of_inI' hI hη hc

/-- Coefficients of an element of `2πi ℐ_{n-1}`, every `n`. -/
theorem coeff_of_inTwoPiI_all {n : ℕ} {Δ : ℝ → ℂ} (hΔ : InTwoPiI n Δ) {η : ℝ} (hη0 : 0 < η)
    (hηc : ContinuousOn Δ (Ioo 0 η)) :
    ∃ (e : ℕ) (k₀ : ℤ) (J : ℕ) (g : ℕ → ℂ → ℂ), ConvExp Δ e k₀ J g ∧
      ∀ (k : ℤ) (j : ℕ), j ≤ J → FiltVar.piSA n j (convCoeff g k₀ k j) := by
  cases n with
  | succ q => exact coeff_of_inTwoPiI hΔ hη0 hηc
  | zero =>
    refine ⟨1, 0, 0, fun _ _ => 0, ⟨one_pos, fun _ => analyticAt_const, ?_⟩,
      fun k j _ => Or.inl ?_⟩
    · filter_upwards [show ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), Δ t = 0 from hΔ] with r hr
      simp [hr]
    · simp only [convCoeff]
      split_ifs <;> simp

/-- **Corollary raycoeff for two branches of `H` on the rays `s = ξ/r`**, every `n`. -/
theorem raycoeff_ray_H {n : ℕ} {M : ℕ → ℂ} (hM : HasPres n M) {ζ : ℂ} (hζq : ζ ∈ KZ.Qbar)
    (hζ : ζ ≠ 0) {Δ : ℝ → ℂ} (h : VarOfRay M ζ Δ) :
    ∃ (e : ℕ) (k₀ : ℤ) (J : ℕ) (g : ℕ → ℂ → ℂ),
      ConvExp (fun r => ζ * ((r : ℝ) : ℂ) * Δ r) e k₀ J g ∧
      ∀ (k : ℤ) (j : ℕ), j ≤ J → FiltVar.piSA n j (convCoeff g k₀ k j) := by
  have hT := rays2_ray_H hM hζq hζ h
  obtain ⟨G, ρ, t₀, t₁, γ, γ', F, F', Φ, Φ', -, -, ht₁, -, -, -, -, -, -, -, -, -, -, hΦ, -, -,
    hΔ⟩ := h
  obtain ⟨η, hη, hc⟩ := exists_continuousOn_of_eventually ht₁ (Δ := fun r => ζ * ((r : ℝ) : ℂ) * Δ r) (φ := fun r : ℝ =>
      ζ * ((r : ℝ) : ℂ) * (Φ (ζ * (r : ℂ)) - Φ' (ζ * (r : ℂ)))) (fun x hx hx' => by
    have h1 : ContinuousAt (fun y : ℝ => ζ * (y : ℂ)) x :=
      (continuous_const.mul Complex.continuous_ofReal).continuousAt
    exact h1.mul ((ContinuousAt.comp (f := fun y : ℝ => ζ * (y : ℂ))
      (hΦ x hx hx').1.continuousAt h1).sub
      (ContinuousAt.comp (f := fun y : ℝ => ζ * (y : ℂ)) (hΦ x hx hx').2.continuousAt h1)))
    (by
      filter_upwards [hΔ] with r hr
      show _ = _; rw [hr])
  exact coeff_of_inTwoPiI_all hT hη hc

/-- **Corollary raycoeff for two branches on the rays `s = a + ξ r`**, every `n`. -/
theorem raycoeff_aff_all {n : ℕ} {M : ℕ → ℂ} (hM : HasPres n M) {a ξ : ℂ} (ha : a ∈ KZ.Qbar)
    (hξq : ξ ∈ KZ.Qbar) (hξ : ξ ≠ 0) {Δ : ℝ → ℂ} (h : VarOfAffD M a ξ Δ) :
    ∃ (e : ℕ) (k₀ : ℤ) (J : ℕ) (g : ℕ → ℂ → ℂ), ConvExp Δ e k₀ J g ∧
      ∀ (k : ℤ) (j : ℕ), j ≤ J → FiltVar.piSA n j (convCoeff g k₀ k j) := by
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
  exact coeff_of_inTwoPiI_all hT hη hc

end SemialgMoments.ArithVar
