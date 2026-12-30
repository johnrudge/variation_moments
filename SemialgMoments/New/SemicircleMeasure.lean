module

public import SemialgMoments.New.Semicircle
public import SemialgMoments.New.JacobiMeasure

/-!
# The semicircle law as a measure

`Semicircle.moment_eq` computes the semicircle moments as interval integrals.  `prop3_1`, and the
orthogonal-polynomial machinery of `JacobiMeasure`, are stated for a *measure* on `ℝ`.  This file
builds that measure,

  `scMeasure = √(4 - x²)/(2π) · 1_{[-2,2]} dx`,

shows it is a probability measure carried by `[-2, 2]` and not carried by any finite set — the two
standing hypotheses `hsupp` and `hna` — and identifies its moments with `semicircleMoment`.  So
the semicircle law is a genuine instance of the hypotheses of `prop3_1`, and it has orthogonal
polynomials with strictly positive off-diagonal Jacobi coefficients.
-/

open MeasureTheory Set Filter
open scoped NNReal ENNReal

@[expose] public section
noncomputable section

namespace SemialgMoments

/-- The semicircle law on `[-2, 2]`. -/
def scMeasure : Measure ℝ :=
  (volume.restrict (Icc (-2) 2)).withDensity fun x => ENNReal.ofReal (Semicircle.density x)

theorem density_nonneg (x : ℝ) : 0 ≤ Semicircle.density x := by
  rw [Semicircle.density]
  positivity

theorem continuous_density : Continuous Semicircle.density := by
  unfold Semicircle.density
  fun_prop

/-- Integration against `scMeasure` is integration against the density on `[-2, 2]`. -/
theorem integral_scMeasure (f : ℝ → ℝ) :
    ∫ x, f x ∂scMeasure = ∫ x in (-2 : ℝ)..2, f x * Semicircle.density x := by
  have hd : (fun x => ENNReal.ofReal (Semicircle.density x))
      = fun x => ((Real.toNNReal (Semicircle.density x) : ℝ≥0) : ℝ≥0∞) := rfl
  have hmeas : Measurable fun x => Real.toNNReal (Semicircle.density x) :=
    continuous_density.measurable.real_toNNReal
  rw [scMeasure, hd, integral_withDensity_eq_integral_smul hmeas,
    intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2),
    ← integral_Icc_eq_integral_Ioc]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [NNReal.smul_def, Real.coe_toNNReal _ (density_nonneg x), smul_eq_mul]
  ring

/-- `scMeasure` is carried by `[-2, 2]` — the hypothesis `hsupp` of `prop3_1`. -/
theorem scMeasure_supp : scMeasure (Icc (-2 : ℝ) 2)ᶜ = 0 := by
  rw [scMeasure, withDensity_apply _ measurableSet_Icc.compl,
    Measure.restrict_restrict measurableSet_Icc.compl]
  simp

theorem integral_density : (∫ x in (-2 : ℝ)..2, Semicircle.density x) = 1 := by
  have h := Semicircle.moment_even 0
  simp only [Nat.mul_zero, pow_zero, one_mul, catalan_zero, Nat.cast_one] at h
  exact h

instance : IsProbabilityMeasure scMeasure := by
  constructor
  have hint : Integrable Semicircle.density (volume.restrict (Icc (-2 : ℝ) 2)) :=
    (continuous_density.integrableOn_Icc (a := (-2 : ℝ)) (b := 2))
  rw [scMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun x => density_nonneg x)]
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2), integral_density]
  simp

/-- `scMeasure` is not carried by any finite set — the hypothesis `hna` of `prop3_1`. -/
theorem scMeasure_not_atomic (F : Finset ℝ) : scMeasure (↑F : Set ℝ)ᶜ ≠ 0 := by
  have hvol : (volume.restrict (Icc (-2 : ℝ) 2)) (↑F : Set ℝ) = 0 := by
    rw [Measure.restrict_apply F.finite_toSet.measurableSet]
    exact measure_mono_null Set.inter_subset_left (F.finite_toSet.measure_zero volume)
  have hF : scMeasure (↑F : Set ℝ) = 0 :=
    withDensity_absolutelyContinuous _ _ hvol
  rw [measure_compl F.finite_toSet.measurableSet (by simp [hF]), hF,
    measure_univ, tsub_zero]
  exact one_ne_zero

/-- **The moments of `scMeasure`.** -/
theorem scMeasure_moment (m : ℕ) :
    ((∫ x, x ^ m ∂scMeasure : ℝ) : ℂ) = semicircleMoment m := by
  rw [integral_scMeasure]
  exact Semicircle.moment_eq m

/-- **The semicircle measure is not the moment measure of a semialgebraic pair.** -/
theorem scMeasure_not_moment :
    ¬ ∃ P : SemialgPair, ∀ m, P.moment m = ((∫ x, x ^ m ∂scMeasure : ℝ) : ℂ) := by
  rintro ⟨P, hP⟩
  exact semicircle_not_moment ⟨P, fun m => (hP m).trans (scMeasure_moment m)⟩

/-! ## Orthogonal polynomials of the semicircle law -/

theorem scMeasure_posDef :
    Jacobi.PosDef (Jacobi.momLR (fun m => ∫ x, x ^ m ∂scMeasure)) :=
  posDef_of_measure scMeasure_supp scMeasure_not_atomic

/-- The semicircle law has orthogonal polynomials, with strictly positive off-diagonal Jacobi
coefficients. -/
theorem scMeasure_opB_pos (k : ℕ) :
    0 < Jacobi.opB (Jacobi.momLR fun m => ∫ x, x ^ m ∂scMeasure) (k + 1) :=
  opB_pos_of_measure scMeasure_supp scMeasure_not_atomic k

theorem scMeasure_orth (j k : ℕ) (hjk : j ≠ k) :
    ∫ x, (Jacobi.opP (Jacobi.momLR fun m => ∫ x, x ^ m ∂scMeasure) j).eval x *
      (Jacobi.opP (Jacobi.momLR fun m => ∫ x, x ^ m ∂scMeasure) k).eval x ∂scMeasure = 0 :=
  integral_opP_mul scMeasure_supp scMeasure_not_atomic j k hjk

/-! ## A concrete check: the first Jacobi coefficients of the semicircle law -/

theorem scMeasure_moment_real (m : ℕ) :
    (∫ x, x ^ m ∂scMeasure) = if 2 ∣ m then (catalan (m / 2) : ℝ) else 0 := by
  have h := scMeasure_moment m
  rw [semicircleMoment] at h
  split_ifs at h ⊢ with hm
  · exact_mod_cast h
  · exact_mod_cast h

theorem scMeasure_momLR_X_pow (n : ℕ) :
    Jacobi.momLR (fun m => ∫ x, x ^ m ∂scMeasure) (Polynomial.X ^ n)
      = ∫ x, x ^ n ∂scMeasure := by
  have := Jacobi.momLR_C_mul_X_pow (fun m => ∫ x, x ^ m ∂scMeasure) 1 n
  rw [Polynomial.C_1, one_mul, one_mul] at this
  exact this

/-- `a_0 = 0`: the semicircle law is symmetric. -/
theorem scMeasure_opA_zero :
    Jacobi.opA (Jacobi.momLR fun m => ∫ x, x ^ m ∂scMeasure) 0 = 0 := by
  have h1 : Jacobi.momLR (fun m => ∫ x, x ^ m ∂scMeasure) Polynomial.X = 0 := by
    have := scMeasure_momLR_X_pow 1
    rw [pow_one] at this
    rw [this, scMeasure_moment_real 1, ite_eq_right (by omega)]
  rw [Jacobi.opA, Jacobi.opP_zero, mul_one, mul_one, h1, zero_div]

/-- `b_1 = 1`.  The Jacobi matrix of the semicircle law is the free one, `a ≡ 0`, `b ≡ 1`; this
checks the construction against the first two entries. -/
theorem scMeasure_opB_one :
    Jacobi.opB (Jacobi.momLR fun m => ∫ x, x ^ m ∂scMeasure) 1 = 1 := by
  set L := Jacobi.momLR (fun m => ∫ x, x ^ m ∂scMeasure) with hL
  have h0 : L (Polynomial.X ^ 0) = 1 := by
    rw [hL, scMeasure_momLR_X_pow 0, scMeasure_moment_real 0]
    norm_num
  have h2 : L (Polynomial.X ^ 2) = 1 := by
    rw [hL, scMeasure_momLR_X_pow 2, scMeasure_moment_real 2]
    norm_num
  have hp1 : Jacobi.opP L 1 = Polynomial.X := by
    rw [Jacobi.opP_one, hL, scMeasure_opA_zero, map_zero, sub_zero]
  rw [Jacobi.opB, hp1, Jacobi.opP_zero, mul_one]
  rw [show Polynomial.X * Polynomial.X = (Polynomial.X : Polynomial ℝ) ^ 2 by ring]
  rw [h2, show (1 : Polynomial ℝ) = Polynomial.X ^ 0 by rw [pow_zero], h0, div_one]

end SemialgMoments
