module

public import SemialgMoments.New.CauchyAnalytic
public import SemialgMoments.New.PowerSeriesEval

/-!
# From an analytic algebraic relation to a formal one

`prop3_1` assumes the *formal* series `X · Σ_m M_m Xᵐ` is algebraic over `ℚ̄(s)`.  The notes
assume instead that the *function* `G_ν` is algebraic.  This file bridges the two: if `G_ν`
satisfies a polynomial relation over `ℚ̄[s⁻¹]` at every `s` with `‖s‖ > R`, then the formal
series satisfies the same relation, so `prop3_1` applies.

The argument is the expected one, now that `PowerSeriesEval` exists.  The moment series has
coefficients `O(Rᵐ)`, so it is absolutely convergent on `‖t‖ ≤ ρ` whenever `Rρ < 1`
(`absConv_momentSeries`), and its sum there is `G_ν(1/t)` (`eval_momentSeries`).  Evaluation is a
ring homomorphism, so the whole relation sums to the analytic one, which vanishes; the identity
theorem then kills the formal series.
-/

open MeasureTheory Set Filter PowerSeries Problem26 SemialgMoments.PSEval

@[expose] public section
noncomputable section

namespace SemialgMoments

variable {ν : Measure ℝ} [IsFiniteMeasure ν] {R : ℝ}

/-- The moment series `Σ_m M_m X^{m+1}`, the formal Cauchy transform in `s⁻¹`. -/
def momentSeries (ν : Measure ℝ) : PowerSeries ℂ :=
  PowerSeries.X * PowerSeries.mk fun m => ((∫ x, x ^ m ∂ν : ℝ) : ℂ)

theorem coeff_momentSeries_succ (m : ℕ) :
    coeff (m + 1) (momentSeries ν) = ((∫ x, x ^ m ∂ν : ℝ) : ℂ) := by
  rw [momentSeries, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]

theorem coeff_momentSeries_zero : coeff 0 (momentSeries ν) = 0 := by
  rw [momentSeries, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
    PowerSeries.constantCoeff_X, zero_mul]

/-- The moments are `O(Rᵐ)`. -/
theorem norm_moment_le_pow (hR : 0 ≤ R) (hsupp : ν (Icc (-R) R)ᶜ = 0) (m : ℕ) :
    ‖((∫ x, x ^ m ∂ν : ℝ) : ℂ)‖ ≤ R ^ m * ν.real Set.univ := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  have hae : ∀ᵐ x ∂ν, ‖x ^ m‖ ≤ R ^ m := by
    rw [ae_iff]
    refine measure_mono_null (fun x hx => ?_) hsupp
    intro hmem
    refine hx ?_
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg x)
      (abs_le.2 ⟨(mem_Icc.1 hmem).1, (mem_Icc.1 hmem).2⟩) m
  simpa using norm_integral_le_of_norm_le_const (μ := ν) hae

/-- The moment series converges absolutely on `‖t‖ ≤ ρ` whenever `Rρ < 1`. -/
theorem absConv_momentSeries (hR : 0 ≤ R) (hsupp : ν (Icc (-R) R)ᶜ = 0) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hRρ : R * ρ < 1) : AbsConv (momentSeries ν) ρ := by
  rw [AbsConv, ← summable_nat_add_iff 1]
  have hbd : ∀ n : ℕ, ‖coeff (n + 1) (momentSeries ν)‖ * ρ ^ (n + 1)
      ≤ (ν.real Set.univ * ρ) * (R * ρ) ^ n := by
    intro n
    rw [coeff_momentSeries_succ]
    calc ‖((∫ x, x ^ n ∂ν : ℝ) : ℂ)‖ * ρ ^ (n + 1)
        ≤ (R ^ n * ν.real Set.univ) * ρ ^ (n + 1) :=
          mul_le_mul_of_nonneg_right (norm_moment_le_pow hR hsupp n) (by positivity)
      _ = (ν.real Set.univ * ρ) * (R * ρ) ^ n := by rw [mul_pow]; ring
  refine Summable.of_nonneg_of_le (fun n => by positivity) hbd ?_
  exact (summable_geometric_of_lt_one (by positivity) hRρ).mul_left _

/-- **The sum of the moment series is the Cauchy transform.** -/
theorem eval_momentSeries (hR : 0 ≤ R) (hsupp : ν (Icc (-R) R)ᶜ = 0) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hRρ : R * ρ < 1) {t : ℂ} (ht0 : t ≠ 0) (ht : ‖t‖ ≤ ρ) :
    eval (momentSeries ν) t = cauchyTransform ν t⁻¹ := by
  have hpos : (0 : ℝ) < ‖t‖ := norm_pos_iff.2 ht0
  have h1 : R * ‖t‖ < 1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_left ht hR) hRρ
  have hRt : R < ‖t⁻¹‖ := by
    rw [norm_inv]
    calc R = R * ‖t‖ / ‖t‖ := by field_simp
      _ < 1 / ‖t‖ := by gcongr
      _ = ‖t‖⁻¹ := one_div _
  have hsum := hasSum_cauchyTransform hR hsupp hRt
  rw [inv_inv] at hsum
  have hg : HasSum (fun n => coeff n (momentSeries ν) * t ^ n) (cauchyTransform ν t⁻¹) := by
    rw [← hasSum_nat_add_iff' 1]
    simpa [coeff_momentSeries_zero, coeff_momentSeries_succ] using hsum
  exact (hasSum_eval (absConv_momentSeries hR hsupp hρ hRρ) ht).unique hg

/-! ## The transfer -/

variable {k : Type*} [Field k] [Algebra k ℂ]

/-- The summands of `aeval`, as power series. -/
theorem aeval_eq_sum (P : Polynomial (Polynomial k)) (φ : PowerSeries ℂ) :
    (Polynomial.aeval φ P : PowerSeries ℂ)
      = ∑ i ∈ P.support,
          ((((P.coeff i).map (algebraMap k ℂ) : Polynomial ℂ) : PowerSeries ℂ)) * φ ^ i := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  exact Finset.sum_congr rfl fun i _ => by rw [PS.algebraMap_poly]

/-- **The transfer.**  If the Cauchy transform satisfies a polynomial relation over `k[s⁻¹]` at
every `s` with `‖s‖ > R`, then the formal moment series satisfies it as a formal identity. -/
theorem aeval_momentSeries_eq_zero (hR : 0 ≤ R) (hsupp : ν (Icc (-R) R)ᶜ = 0)
    (P : Polynomial (Polynomial k))
    (hrel : ∀ s : ℂ, R < ‖s‖ →
      ∑ i ∈ P.support,
        ((P.coeff i).map (algebraMap k ℂ)).eval s⁻¹ * cauchyTransform ν s ^ i = 0) :
    (Polynomial.aeval (momentSeries ν) P : PowerSeries ℂ) = 0 := by
  set ρ : ℝ := 1 / (R + 1) with hρdef
  have hR1 : (0 : ℝ) < R + 1 := by linarith
  have hρ : 0 < ρ := by rw [hρdef]; positivity
  have hRρ : R * ρ < 1 := by
    rw [hρdef, mul_one_div, div_lt_one hR1]
    linarith
  have hF : AbsConv (momentSeries ν) ρ := absConv_momentSeries hR hsupp hρ.le hRρ
  -- each summand converges
  have hterm : ∀ i ∈ P.support,
      AbsConv ((((P.coeff i).map (algebraMap k ℂ) : Polynomial ℂ) : PowerSeries ℂ)
        * momentSeries ν ^ i) ρ := fun i _ =>
    AbsConv.mul hρ.le (AbsConv.polynomial hρ.le _) (AbsConv.pow hρ.le hF i)
  rw [aeval_eq_sum]
  refine eq_zero_of_eval_eq_zero_punctured hρ (AbsConv.sum hρ.le _ _ hterm) fun t ht0 ht => ?_
  rw [eval_sum hρ.le ht.le _ _ hterm]
  have hts : ∀ i ∈ P.support,
      eval ((((P.coeff i).map (algebraMap k ℂ) : Polynomial ℂ) : PowerSeries ℂ)
        * momentSeries ν ^ i) t
        = ((P.coeff i).map (algebraMap k ℂ)).eval t * cauchyTransform ν t⁻¹ ^ i := by
    intro i _
    rw [eval_mul hρ.le (AbsConv.polynomial hρ.le _) (AbsConv.pow hρ.le hF i) ht.le,
      eval_polynomial hρ.le _ ht.le, eval_pow hρ.le hF ht.le,
      eval_momentSeries hR hsupp hρ.le hRρ ht0 ht.le]
  rw [Finset.sum_congr rfl hts]
  have hRt : R < ‖t⁻¹‖ := by
    have hpos : (0 : ℝ) < ‖t‖ := norm_pos_iff.2 ht0
    have h1 : R * ‖t‖ < 1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_left ht.le hR) hRρ
    rw [norm_inv]
    calc R = R * ‖t‖ / ‖t‖ := by field_simp
      _ < 1 / ‖t‖ := by gcongr
      _ = ‖t‖⁻¹ := one_div _
  have h := hrel t⁻¹ hRt
  rw [inv_inv] at h
  exact h

/-- **The moment series is algebraic**, given an algebraic relation for the Cauchy transform. -/
theorem isAlgebraic_momentSeries (hR : 0 ≤ R) (hsupp : ν (Icc (-R) R)ᶜ = 0)
    {P : Polynomial (Polynomial k)} (hP : P ≠ 0)
    (hrel : ∀ s : ℂ, R < ‖s‖ →
      ∑ i ∈ P.support,
        ((P.coeff i).map (algebraMap k ℂ)).eval s⁻¹ * cauchyTransform ν s ^ i = 0) :
    IsAlgebraic (Polynomial k) (momentSeries ν) :=
  ⟨P, hP, aeval_momentSeries_eq_zero hR hsupp P hrel⟩

/-- The relation written with `eval₂`, which is usually the easier form to verify. -/
theorem sum_support_eq_eval₂ (P : Polynomial (Polynomial k)) (s y : ℂ) :
    ∑ i ∈ P.support, ((P.coeff i).map (algebraMap k ℂ)).eval s⁻¹ * y ^ i
      = Polynomial.eval₂ ((Polynomial.evalRingHom s⁻¹).comp
          (Polynomial.mapRingHom (algebraMap k ℂ))) y P := by
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  rfl

/-- `aeval_momentSeries_eq_zero` with the relation in `eval₂` form. -/
theorem aeval_momentSeries_eq_zero' (hR : 0 ≤ R) (hsupp : ν (Icc (-R) R)ᶜ = 0)
    (P : Polynomial (Polynomial k))
    (hrel : ∀ s : ℂ, R < ‖s‖ →
      Polynomial.eval₂ ((Polynomial.evalRingHom s⁻¹).comp
        (Polynomial.mapRingHom (algebraMap k ℂ))) (cauchyTransform ν s) P = 0) :
    (Polynomial.aeval (momentSeries ν) P : PowerSeries ℂ) = 0 :=
  aeval_momentSeries_eq_zero hR hsupp P fun s hs => by
    rw [sum_support_eq_eval₂]; exact hrel s hs

/-! ## Proposition 3 (1), with the analytic hypothesis -/

/-- **Proposition 3 (1) as the notes state it.**  The hypothesis is now about the *function*
`G_ν(s) = ∫ dν(x)/(s - x)`: it is assumed to satisfy a non-trivial polynomial relation
`Σ_i c_i(s⁻¹) G_ν(s)^i = 0` with `c_i ∈ ℚ̄[t]`, at every `s` outside the disc of radius `R`.
The conclusion is unchanged: the moments are algebraic, and they are not the moments of any
semialgebraic pair. -/
theorem prop3_1_analytic (hR : 0 ≤ R) (hsupp : ν (Icc (-R) R)ᶜ = 0)
    (hna : ∀ F : Finset ℝ, ν (↑F)ᶜ ≠ 0)
    {P : Polynomial (Polynomial KZ.Qbar)} (hP : P ≠ 0)
    (hrel : ∀ s : ℂ, R < ‖s‖ →
      ∑ i ∈ P.support,
        ((P.coeff i).map (algebraMap KZ.Qbar ℂ)).eval s⁻¹ * cauchyTransform ν s ^ i = 0) :
    (∀ m, ((∫ x, x ^ m ∂ν : ℝ) : ℂ) ∈ KZ.Qbar) ∧
      ¬ ∃ Q : SemialgPair, ∀ m, Q.moment m = ((∫ x, x ^ m ∂ν : ℝ) : ℂ) :=
  prop3_1 hsupp hna (isAlgebraic_momentSeries hR hsupp hP hrel)

/-! ## An end-to-end check

The chain above is long: a moment bound, a geometric comparison, an analytic identity, a
reindexing, the identity theorem.  Here it is run on a measure whose Cauchy transform can be
computed by hand.  For `ν = δ₀` we have `G_ν(s) = 1/s`, so `G_ν` satisfies `Y - t = 0` with
`t = s⁻¹`; the transfer must then force the formal moment series to be exactly `X`, which is
what `δ₀` has.  This checks every convention in the chain, `s ↔ s⁻¹` above all. -/

theorem cauchyTransform_dirac (s : ℂ) : cauchyTransform (Measure.dirac (0 : ℝ)) s = s⁻¹ := by
  rw [cauchyTransform, integral_dirac]
  norm_num

/-- `δ₀` is carried by `[-0, 0]`. -/
theorem dirac_supp : (Measure.dirac (0 : ℝ)) (Icc (-(0:ℝ)) 0)ᶜ = 0 := by
  rw [Measure.dirac_apply' _ (measurableSet_Icc.compl)]
  simp

/-- Running the transfer on `δ₀` recovers `momentSeries δ₀ = X` from the analytic relation
`G(s) = 1/s` alone. -/
theorem momentSeries_dirac : momentSeries (Measure.dirac (0 : ℝ)) = PowerSeries.X := by
  have h := aeval_momentSeries_eq_zero' (ν := Measure.dirac (0 : ℝ)) (R := 0) (k := KZ.Qbar)
    le_rfl dirac_supp (Polynomial.X - Polynomial.C (Polynomial.X : Polynomial KZ.Qbar))
    (fun s hs => by
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, cauchyTransform_dirac]
      simp)
  rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, PS.algebraMap_poly, Polynomial.map_X,
    Polynomial.coe_X, sub_eq_zero] at h
  exact h

end SemialgMoments
