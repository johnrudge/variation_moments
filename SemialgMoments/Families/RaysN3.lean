module

public import SemialgMoments.Families.RaysN2
public import SemialgMoments.New.MassHypCor

/-!
# Unconditional consequences of `RaysHyp`

With `raysHyp_all` (Corollary `rays`(2) on the ray `s = r` and Proposition `continuation`),
Lemma `stieltjes` (`densHyp_of_raysHyp`) and the mass bound (`massHyp`), the following hold with
no hypothesis:

* `densHyp_all`: near `0` the measure has a density in `ℐ_{n-1}` (zero if `n = 0`).
* `thmC_polar_uncond`: **Theorem C (principal parts of the Mellin transform)**, coefficient form:
  at a rational point `β` the coefficient of `w^{-(j+1)}` lies in `𝒮_{n-j-1}`, and vanishes for
  `j + 1 > n`.
* `coeff_level_uncond`, `beta_level_uncond`.
* **Corollary `binom`(2)**: `mdim(π^r C(2m,m)^k) = r` and `mdim(π^r C_m^k) = r` for
  `1 ≤ k ≤ r` (`binom_mdim_eq_uncond`, `catalan_mdim_eq_uncond`), and the lower bounds
  `binom_level_uncond`, `catalan_level_uncond`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Topology

namespace SemialgMoments.ArithVar

/-- **`DensHyp n`, unconditionally.** -/
theorem densHyp_all (n : ℕ) : DensHyp n := densHyp_of_raysHyp (VarN.raysHyp_all n)

theorem massHyp_of_succ {n : ℕ} : ∀ q, n = q + 1 → MassHyp q := fun q _ => massHyp q

/-- **Theorem C, coefficient form, unconditionally.** -/
theorem thmC_polar_uncond {n : ℕ} (P : SemialgPair) (hN : ∀ i, P.N i ≤ n) {α : Type}
    [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ] {f₀ : α → ℝ} (hf₀ : Measurable f₀)
    (hpos : ∀ᵐ x ∂μ, 0 < f₀ x) {B₀ : ℝ} (hb : ∀ x, |f₀ x| ≤ B₀) (C : ℂ)
    (hmom : ∀ m, P.moment m = C * ∫ x, (f₀ x : ℂ) ^ m ∂μ) (β : ℚ)
    (hint : ∀ w : ℝ, 0 < w → Integrable (fun x => f₀ x ^ (w - (β : ℝ) - 1)) μ)
    (A : ℕ → ℂ) (J : ℕ)
    (hpol : (fun w : ℝ => C * (∫ x, ((f₀ x ^ (w - (β : ℝ) - 1) : ℝ) : ℂ) ∂μ) - polarPart A J w)
      =O[𝓝[>] (0 : ℝ)] fun _ : ℝ => (1 : ℝ)) :
    ∀ j ≤ J, A j ∈ saSpan (n - (j + 1)) ∧ (n < j + 1 → A j = 0) :=
  thmC_polar (densHyp_all n) massHyp_of_succ P hN μ hf₀ hpos hb C hmom β hint A J hpol

/-- **Theorem C at a pole of order `k`, unconditionally.** -/
theorem coeff_level_uncond {n : ℕ} (P : SemialgPair) (hN : ∀ i, P.N i ≤ n) {α : Type}
    [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ] {f₀ : α → ℝ} (hf₀ : Measurable f₀)
    (hpos : ∀ᵐ x ∂μ, 0 < f₀ x) {B₀ : ℝ} (hb : ∀ x, |f₀ x| ≤ B₀) (C : ℂ)
    (hmom : ∀ m, P.moment m = C * ∫ x, (f₀ x : ℂ) ^ m ∂μ) (β : ℚ)
    (hint : ∀ w : ℝ, 0 < w → Integrable (fun x => f₀ x ^ (w - (β : ℝ) - 1)) μ)
    {k : ℕ} (hk : 1 ≤ k) {g : ℝ → ℂ} (hg : AnalyticAt ℝ g 0)
    (hgM : ∀ w : ℝ, 0 < w → (w : ℂ) ^ k * ∫ x, ((f₀ x ^ (w - (β : ℝ) - 1) : ℝ) : ℂ) ∂μ = g w)
    (hCg : C * g 0 ≠ 0) :
    k ≤ n ∧ C * g 0 ∈ saSpan (n - k) :=
  coeff_level (densHyp_all n) massHyp_of_succ P hN μ hf₀ hpos hb C hmom β hint hk hg hgM hCg

end SemialgMoments.ArithVar

namespace SemialgMoments

open ArithVar

/-- **Theorem C for Beta-type moments, unconditionally.** -/
theorem beta_level_uncond {n : ℕ} {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (P : SemialgPair)
    (hN : ∀ i, P.N i ≤ n) {k : ℕ} (hk : 1 ≤ k) (C : ℂ) (hC : C ≠ 0)
    (hmom : ∀ m : ℕ, P.moment m = C * ((c * 4 ^ (m : ℝ) *
      (Real.Gamma (m + 1 / 2) * Real.Gamma b / Real.Gamma (m + 1 / 2 + b)) : ℝ) : ℂ) ^ k) :
    k ≤ n ∧ C * ((c / 2 : ℝ) : ℂ) ^ k ∈ saSpan (n - k) :=
  beta_level (densHyp_all n) massHyp_of_succ hb hc P hN hk C hC hmom

/-- **Corollary `binom`(2), lower bound, unconditionally.** -/
theorem binom_level_uncond {r k n : ℕ} (hk : 1 ≤ k)
    (h : ArithVar.HasPres n (fun m => (Real.pi : ℂ) ^ r * (((2 * m).choose m : ℕ) : ℂ) ^ k)) :
    r ≤ n :=
  binom_level hk (densHyp_all n) massHyp_of_succ h

theorem catalan_level_uncond {r k n : ℕ} (hk : 1 ≤ k)
    (h : ArithVar.HasPres n (fun m => (Real.pi : ℂ) ^ r * ((catalan m : ℕ) : ℂ) ^ k)) :
    r ≤ n :=
  catalan_level hk (densHyp_all n) massHyp_of_succ h

/-- **Corollary `binom`(2), unconditionally**: `mdim(π^r C(2m,m)^k) = r` for `1 ≤ k ≤ r`. -/
theorem binom_mdim_eq_uncond {r k : ℕ} (hk : 1 ≤ k) (hkr : k ≤ r) :
    ArithVar.mdim (fun m => (Real.pi : ℂ) ^ r * (((2 * m).choose m : ℕ) : ℂ) ^ k) = r :=
  binom_mdim_eq_of_rays hk hkr VarN.raysHyp_all massHyp

/-- **Corollary `binom`(2) for Catalan numbers, unconditionally.** -/
theorem catalan_mdim_eq_uncond {r k : ℕ} (hk : 1 ≤ k) (hkr : k ≤ r) :
    ArithVar.mdim (fun m => (Real.pi : ℂ) ^ r * ((catalan m : ℕ) : ℂ) ^ k) = r :=
  catalan_mdim_eq_of_rays hk hkr VarN.raysHyp_all massHyp

end SemialgMoments
