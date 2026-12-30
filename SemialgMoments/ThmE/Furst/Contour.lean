module

public import SemialgMoments.ThmE.Furst.Eval2
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.Data.Finsupp.Encodable

/-!
# The diagonal as a contour integral

`diag_contour`: for small `t`, `2πi D_{P/Q}(t) = ∮_{|x| = r} (P/Q)(x, t/x) dx / x`.
-/

@[expose] public section
noncomputable section

open Filter Topology Set Metric Complex Real
open scoped Classical

namespace SemialgMoments.ThmE.Furst

open SemialgMoments.ThmE.Analytic SemialgMoments.PSEval SemialgMoments.ThmE.Concrete

theorem mon2_div_eq (α : Fin 2 →₀ ℕ) {x : ℂ} (hx : x ≠ 0) (t : ℂ) :
    mon2 α x (t / x) / x = t ^ α 1 * (x - 0) ^ ((α 0 : ℤ) - α 1 - 1) := by
  rw [sub_zero, zpow_sub₀ hx, zpow_sub₀ hx, zpow_natCast, zpow_natCast, zpow_one, mon2, div_pow]
  field_simp

theorem int_mon (α : Fin 2 →₀ ℕ) {r : ℝ} (hr : 0 < r) (t : ℂ) :
    (∮ x in C(0, r), mon2 α x (t / x) / x) = if α 0 = α 1 then 2 * π * I * t ^ α 1 else 0 := by
  have hcongr : (∮ x in C(0, r), mon2 α x (t / x) / x) =
      ∮ x in C(0, r), t ^ α 1 * (x - 0) ^ ((α 0 : ℤ) - α 1 - 1) := by
    refine circleIntegral.integral_congr hr.le fun x hx => ?_
    have hx0 : x ≠ 0 := by
      rintro rfl; simp [abs_of_pos hr] at hx; linarith
    exact mon2_div_eq α hx0 t
  rw [hcongr, circleIntegral.integral_const_mul]
  split_ifs with h
  · rw [h, sub_self, zero_sub]
    have : (∮ z in C(0, r), (z - 0) ^ (-1 : ℤ)) = ∮ z in C(0, r), (z - 0)⁻¹ := by
      congr 1; funext z; exact zpow_neg_one _
    rw [this, circleIntegral.integral_sub_inv_of_mem_ball (by simpa using hr)]
    ring
  · rw [circleIntegral.integral_sub_zpow_of_ne (by omega), mul_zero]

theorem norm_coeff_div_le (P Q : MvPolynomial (Fin 2) ℂ) (hQ : MvPolynomial.constantCoeff Q = 1)
    (α : Fin 2 →₀ ℕ) :
    ‖MvPowerSeries.coeff α ((P : MvPowerSeries (Fin 2) ℂ) * (Q : MvPowerSeries (Fin 2) ℂ)⁻¹)‖ ≤
      l1 P * max 1 (l1 (1 - Q)) ^ (α 0 + α 1) := by
  set K := max 1 (l1 (1 - Q))
  have hK1 : 1 ≤ K := le_max_left _ _
  rw [MvPowerSeries.coeff_mul]
  refine (norm_sum_le _ _).trans ?_
  have hb : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal α,
      ‖MvPowerSeries.coeff p.1 (P : MvPowerSeries (Fin 2) ℂ) *
        MvPowerSeries.coeff p.2 ((Q : MvPowerSeries (Fin 2) ℂ)⁻¹)‖ ≤
          ‖P.coeff p.1‖ * K ^ (α 0 + α 1) := by
    intro p hp
    rw [norm_mul, MvPolynomial.coeff_coe]
    refine mul_le_mul_of_nonneg_left ((norm_coeff_inv_le Q hQ p.2).trans
      (pow_le_pow_right₀ hK1 ?_)) (norm_nonneg _)
    have hsum := congrArg Finsupp.degree (Finset.HasAntidiagonal.mem_antidiagonal.1 hp)
    rw [map_add, degree_fin2 α] at hsum
    omega
  refine (Finset.sum_le_sum hb).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (sum_antidiag_le_l1 P α) (by positivity)

/-- The diagonal embedding `ℕ → Fin 2 →₀ ℕ`. -/
def dg (m : ℕ) : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => m

theorem dg_injective : Function.Injective dg := fun a b h => by
  have := congrArg (fun α : Fin 2 →₀ ℕ => α 0) h; simpa [dg] using this

/-- **The diagonal as a contour integral.** -/
theorem diag_contour (P Q : MvPolynomial (Fin 2) ℂ) (hQ : MvPolynomial.constantCoeff Q = 1)
    {r : ℝ} (hr : 0 < r) (hrK : r * max 1 (l1 (1 - Q)) < 1) {t : ℂ} (ht : ‖t‖ ≤ r ^ 2) :
    2 * π * I * eval (diagSeries 2 P Q) t =
      ∮ x in C(0, r), E2 ((P : MvPowerSeries (Fin 2) ℂ) * (Q : MvPowerSeries (Fin 2) ℂ)⁻¹) x (t / x) / x := by
  set K := max 1 (l1 (1 - Q))
  set g := (P : MvPowerSeries (Fin 2) ℂ) * (Q : MvPowerSeries (Fin 2) ℂ)⁻¹
  have hK0 : 0 ≤ K := zero_le_one.trans (le_max_left _ _)
  have hnorm : ∀ θ : ℝ, ‖circleMap 0 r θ‖ = r := fun θ => by simp [abs_of_pos hr]
  have hne : ∀ θ : ℝ, circleMap 0 r θ ≠ 0 := fun θ h => by
    have := hnorm θ; rw [h, norm_zero] at this; linarith
  have htx : ∀ θ : ℝ, ‖t / circleMap 0 r θ‖ ≤ r := fun θ => by
    rw [norm_div, hnorm, div_le_iff₀ hr]; nlinarith
  have hac : ∀ θ : ℝ, AC2 g (circleMap 0 r θ) (t / circleMap 0 r θ) := fun θ =>
    ac2_of_bound hK0 (norm_coeff_div_le P Q hQ) (hnorm θ).le (htx θ) hrK
  -- the terms and their bounds
  set F : (Fin 2 →₀ ℕ) → ℝ → ℂ := fun α θ => deriv (circleMap 0 r) θ •
    (MvPowerSeries.coeff α g * mon2 α (circleMap 0 r θ) (t / circleMap 0 r θ) / circleMap 0 r θ)
  set bd : (Fin 2 →₀ ℕ) → ℝ := fun α => l1 P * ((r * K) ^ α 0 * (r * K) ^ α 1)
  have hbd : Summable bd := by
    have hq : 0 ≤ r * K := mul_nonneg hr.le hK0
    have hgeo : Summable fun n : ℕ => (r * K) ^ n := summable_geometric_of_lt_one hq hrK
    exact ((e2.summable_iff (f := fun p : ℕ × ℕ => (r * K) ^ p.1 * (r * K) ^ p.2)).2
      (hgeo.mul_of_nonneg hgeo (fun _ => by positivity) (fun _ => by positivity))).mul_left _
  have hFbd : ∀ α θ, ‖F α θ‖ ≤ bd α := by
    intro α θ
    simp only [F, bd, smul_eq_mul, norm_mul, norm_div, deriv_circleMap, mon2, norm_pow, hnorm,
      Complex.norm_I, mul_one]
    have h1 := norm_coeff_div_le P Q hQ α
    have h2 : ‖t / circleMap 0 r θ‖ ^ α 1 ≤ r ^ α 1 := pow_le_pow_left₀ (norm_nonneg _) (htx θ) _
    have hl : 0 ≤ l1 P := l1_nonneg P
    rw [norm_div, hnorm] at h2
    calc r * (‖MvPowerSeries.coeff α g‖ * (r ^ α 0 * (‖t‖ / r) ^ α 1) / r)
        = ‖MvPowerSeries.coeff α g‖ * (r ^ α 0 * (‖t‖ / r) ^ α 1) := by field_simp
      _ ≤ l1 P * K ^ (α 0 + α 1) * (r ^ α 0 * r ^ α 1) := by gcongr
      _ = l1 P * ((r * K) ^ α 0 * (r * K) ^ α 1) := by rw [pow_add]; ring
  have hsum := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := MeasureTheory.volume)
    (a := 0) (b := 2 * π) (F := F) (f := fun θ => deriv (circleMap 0 r) θ •
      (E2 g (circleMap 0 r θ) (t / circleMap 0 r θ) / circleMap 0 r θ))
    (fun α _ => bd α) (fun α => by
      refine (Continuous.aestronglyMeasurable ?_)
      simp only [F, deriv_circleMap]
      refine ((continuous_circleMap 0 r).mul continuous_const).smul ?_
      refine Continuous.div ?_ (continuous_circleMap 0 r) hne
      simp only [mon2]
      exact continuous_const.mul (((continuous_circleMap 0 r).pow _).mul
        ((continuous_const.div (continuous_circleMap 0 r) hne).pow _)))
    (fun α => Filter.Eventually.of_forall fun θ _ => hFbd α θ)
    (Filter.Eventually.of_forall fun θ _ => hbd)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun θ _ => by
      have := ((hac θ).of_norm.hasSum.div_const (circleMap 0 r θ)).const_smul
        (deriv (circleMap 0 r) θ)
      simpa [F, E2] using this)
  -- each term
  have hterm : ∀ α, (∫ θ in (0 : ℝ)..2 * π, F α θ) =
      MvPowerSeries.coeff α g * (if α 0 = α 1 then 2 * π * I * t ^ α 1 else 0) := by
    intro α
    have : (∫ θ in (0 : ℝ)..2 * π, F α θ) =
        ∮ x in C(0, r), MvPowerSeries.coeff α g * (mon2 α x (t / x) / x) := by
      simp only [circleIntegral, F, mul_div_assoc]
    rw [this, circleIntegral.integral_const_mul, int_mon α hr t]
  simp only [hterm] at hsum
  -- reindex along the diagonal
  have hsupp : ∀ α ∉ Set.range dg,
      MvPowerSeries.coeff α g * (if α 0 = α 1 then 2 * π * I * t ^ α 1 else 0) = 0 := by
    intro α hα
    rw [ite_eq_right, mul_zero]
    intro h
    apply hα
    refine ⟨α 0, Finsupp.ext fun i => ?_⟩
    fin_cases i
    · rfl
    · simpa [dg] using h
  rw [← (dg_injective.hasSum_iff hsupp)] at hsum
  have hD : HasSum (fun m => 2 * π * I * (PowerSeries.coeff m (diagSeries 2 P Q) * t ^ m))
      (∮ x in C(0, r), E2 g x (t / x) / x) := by
    convert hsum using 1
    · funext m
      have h0 : (dg m) 0 = m := rfl
      have h1 : (dg m) 1 = m := rfl
      simp only [Function.comp_apply, h0, h1, diagSeries, PowerSeries.coeff_mk]
      rw [show (Finsupp.equivFunOnFinite.symm fun _ : Fin 2 => m) = dg m from rfl, ite_eq_left trivial]
      ring
    · rfl
  rw [eval, ← hD.tsum_eq, tsum_mul_left]

end SemialgMoments.ThmE.Furst
