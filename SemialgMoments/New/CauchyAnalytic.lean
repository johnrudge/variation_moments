module

public import SemialgMoments.New.Conseq3

/-!
# The analytic Cauchy transform and its moment expansion

`prop3_1` takes the Cauchy transform of `ν` *formally*, as the power series `X · Σ_m M_m X^m`
in `s⁻¹`.  This file supplies the analytic identity that justifies the name: for a finite
measure `ν` carried by `[-R, R]` and any `s` with `‖s‖ > R`,

  `G_ν(s) = ∫ dν(x)/(s - x) = Σ_m M_m s^{-m-1}`,

the series converging absolutely.  So on `‖s‖ > R` the formal series of `prop3_1` is the
honest Cauchy transform of the measure, summed.

What is still not formalised is the transfer of *algebraicity* between the analytic function
`G_ν` on `‖s‖ > R` and the formal series: `prop3_1` assumes the formal series is algebraic over
`ℚ̄(s)`, and deducing that from an algebraic relation satisfied by the function would need the
identity theorem for the coefficients of a convergent power series.
-/

open MeasureTheory Set Filter

@[expose] public section
noncomputable section

namespace SemialgMoments

variable {ν : Measure ℝ} [IsFiniteMeasure ν] {R : ℝ}

/-- The Cauchy (Stieltjes) transform `G_ν(s) = ∫ dν(x) / (s - x)`. -/
def cauchyTransform (ν : Measure ℝ) (s : ℂ) : ℂ := ∫ x, (s - (x : ℂ))⁻¹ ∂ν

/-- **The moment expansion of the Cauchy transform.**  If `ν` is carried by `[-R, R]` and
`‖s‖ > R`, then `Σ_m M_m s^{-m-1}` converges to `G_ν(s)`. -/
theorem hasSum_cauchyTransform (hR : 0 ≤ R) (hsupp : ν (Icc (-R) R)ᶜ = 0) {s : ℂ} (hs : R < ‖s‖) :
    HasSum (fun m => ((∫ x, x ^ m ∂ν : ℝ) : ℂ) * s⁻¹ ^ (m + 1)) (cauchyTransform ν s) := by
  have hs0 : s ≠ 0 := by
    intro h; rw [h, norm_zero] at hs; linarith
  have hsn : (0 : ℝ) < ‖s‖ := lt_of_le_of_lt hR hs
  have hinv : ‖s⁻¹‖ = ‖s‖⁻¹ := norm_inv s
  set F : ℕ → ℝ → ℂ := fun m x => (x : ℂ) ^ m * s⁻¹ ^ (m + 1) with hF
  have hint : ∀ m, Integrable (F m) ν := fun m => integrable_of_supp hsupp (by fun_prop)
  -- the ratio controlling the geometric comparison
  have hq0 : 0 ≤ R * ‖s⁻¹‖ := by rw [hinv]; positivity
  have hq1 : R * ‖s⁻¹‖ < 1 := by
    rw [hinv, ← div_eq_mul_inv]
    exact (div_lt_one hsn).mpr hs
  have hbd : ∀ m, ∫ x, ‖F m x‖ ∂ν ≤ (‖s⁻¹‖ * ν.real Set.univ) * (R * ‖s⁻¹‖) ^ m := by
    intro m
    have hae : ∀ᵐ x ∂ν, ‖F m x‖ ≤ R ^ m * ‖s⁻¹‖ ^ (m + 1) := by
      rw [ae_iff]
      refine measure_mono_null (fun x hx => ?_) hsupp
      intro hmem
      refine hx ?_
      simp only [hF, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      gcongr
      exact abs_le.2 ⟨(mem_Icc.1 hmem).1, (mem_Icc.1 hmem).2⟩
    calc ∫ x, ‖F m x‖ ∂ν ≤ ∫ _x : ℝ, R ^ m * ‖s⁻¹‖ ^ (m + 1) ∂ν :=
          integral_mono_ae (hint m).norm (integrable_const _) hae
      _ = R ^ m * ‖s⁻¹‖ ^ (m + 1) * ν.real Set.univ := by
          rw [integral_const, smul_eq_mul]; ring
      _ = (‖s⁻¹‖ * ν.real Set.univ) * (R * ‖s⁻¹‖) ^ m := by rw [mul_pow, pow_succ]; ring
  have hsum : Summable fun m => ∫ x, ‖F m x‖ ∂ν :=
    Summable.of_nonneg_of_le (fun m => integral_nonneg fun x => norm_nonneg _) hbd
      ((summable_geometric_of_lt_one hq0 hq1).mul_left _)
  have h := hasSum_integral_of_summable_integral_norm hint hsum
  -- the term-by-term integrals are the moments
  have hterm : ∀ m, ∫ x, F m x ∂ν = ((∫ x, x ^ m ∂ν : ℝ) : ℂ) * s⁻¹ ^ (m + 1) := by
    intro m
    rw [hF]
    simp only
    rw [integral_mul_const, ← integral_complex_ofReal]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun x => by push_cast; ring)
  -- the sum of the series is the integrand of the Cauchy transform, `ν`-a.e.
  have htsum : ∫ x, ∑' m, F m x ∂ν = cauchyTransform ν s := by
    refine integral_congr_ae ?_
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun x hx => ?_) hsupp
    intro hmem
    refine hx ?_
    have hlt : ‖(x : ℂ) * s⁻¹‖ < 1 := by
      rw [norm_mul, hinv, Complex.norm_real, Real.norm_eq_abs, ← div_eq_mul_inv]
      exact (div_lt_one hsn).mpr
        (lt_of_le_of_lt (abs_le.2 ⟨(mem_Icc.1 hmem).1, (mem_Icc.1 hmem).2⟩) hs)
    show ∑' m, F m x = (s - (x : ℂ))⁻¹
    calc ∑' m, F m x = ∑' m, ((x : ℂ) * s⁻¹) ^ m * s⁻¹ := by
          refine tsum_congr fun m => ?_
          rw [hF]; simp only; rw [mul_pow, pow_succ]; ring
      _ = (∑' m, ((x : ℂ) * s⁻¹) ^ m) * s⁻¹ := tsum_mul_right
      _ = (1 - (x : ℂ) * s⁻¹)⁻¹ * s⁻¹ := by rw [tsum_geometric_of_norm_lt_one hlt]
      _ = (s - (x : ℂ))⁻¹ := by
          rw [← mul_inv]
          congr 1
          field_simp
  rw [htsum] at h
  exact h.congr_fun fun m => (hterm m).symm

/-- The Cauchy transform is the sum of the moment series. -/
theorem cauchyTransform_eq_tsum (hR : 0 ≤ R) (hsupp : ν (Icc (-R) R)ᶜ = 0)
    {s : ℂ} (hs : R < ‖s‖) :
    cauchyTransform ν s = ∑' m, ((∫ x, x ^ m ∂ν : ℝ) : ℂ) * s⁻¹ ^ (m + 1) :=
  (hasSum_cauchyTransform hR hsupp hs).tsum_eq.symm

end SemialgMoments
