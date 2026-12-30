module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Summing a formal power series

To turn an algebraic relation satisfied by an *analytic function* into one satisfied by its
*formal* power series we need a bridge between the two.  Mathlib has formal power series
(`PowerSeries`) and it has analytic functions (`FormalMultilinearSeries`,
`HasFPowerSeriesOnBall`), but almost nothing joining them.  This file supplies the piece needed.

`AbsConv f ρ` says the coefficients of `f` are absolutely summable against `ρⁿ`.  This is the
condition defining a Banach algebra of series, so it is closed under sums and products with no
loss of radius, and `eval f t = ∑' n, fₙ tⁿ` is a ring homomorphism on `‖t‖ ≤ ρ`.

`eq_zero_of_eval_eq_zero` is the identity theorem: a power series summing to `0` throughout a
disc of positive radius is the zero series.  It is proved by handing the series to Mathlib's
`HasFPowerSeriesAt.eq_formalMultilinearSeries`.
-/

open PowerSeries Filter Topology Finset

@[expose] public section
noncomputable section

namespace SemialgMoments.PSEval

variable {f g : PowerSeries ℂ} {ρ : ℝ} {t : ℂ}

/-- The coefficients of `f` are absolutely summable against `ρⁿ`. -/
def AbsConv (f : PowerSeries ℂ) (ρ : ℝ) : Prop := Summable fun n => ‖coeff n f‖ * ρ ^ n

/-- The sum of `f` at `t`. -/
def eval (f : PowerSeries ℂ) (t : ℂ) : ℂ := ∑' n, coeff n f * t ^ n

/-- `AbsConv` in the form the Cauchy-product lemmas want. -/
theorem absConv_iff (hρ : 0 ≤ ρ) :
    AbsConv f ρ ↔ Summable fun n => ‖coeff n f * ((ρ : ℂ)) ^ n‖ := by
  simp only [AbsConv, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ]

theorem summable_norm (h : AbsConv f ρ) (ht : ‖t‖ ≤ ρ) :
    Summable fun n => ‖coeff n f * t ^ n‖ := by
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) h
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg t) ht n) (norm_nonneg _)

theorem hasSum_eval (h : AbsConv f ρ) (ht : ‖t‖ ≤ ρ) :
    HasSum (fun n => coeff n f * t ^ n) (eval f t) :=
  ((summable_norm h ht).of_norm).hasSum

/-! ## Closure under the ring operations -/

theorem AbsConv.add (hρ : 0 ≤ ρ) (hf : AbsConv f ρ) (hg : AbsConv g ρ) : AbsConv (f + g) ρ := by
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (Summable.add hf hg)
  rw [map_add]
  calc ‖coeff n f + coeff n g‖ * ρ ^ n
      ≤ (‖coeff n f‖ + ‖coeff n g‖) * ρ ^ n :=
        mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)
    _ = ‖coeff n f‖ * ρ ^ n + ‖coeff n g‖ * ρ ^ n := by ring

/-- The antidiagonal sum of the scaled coefficients is the scaled coefficient of the product. -/
theorem antidiagonal_scaled (f g : PowerSeries ℂ) (z : ℂ) (n : ℕ) :
    ∑ kl ∈ antidiagonal n, (coeff kl.1 f * z ^ kl.1) * (coeff kl.2 g * z ^ kl.2)
      = coeff n (f * g) * z ^ n := by
  rw [PowerSeries.coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun kl hkl => ?_
  have : kl.1 + kl.2 = n := Finset.mem_antidiagonal.1 hkl
  rw [← this, pow_add]
  ring

theorem AbsConv.mul (hρ : 0 ≤ ρ) (hf : AbsConv f ρ) (hg : AbsConv g ρ) : AbsConv (f * g) ρ := by
  rw [absConv_iff hρ] at hf hg ⊢
  have h := summable_norm_sum_mul_antidiagonal_of_summable_norm hf hg
  refine h.congr fun n => ?_
  rw [antidiagonal_scaled]

theorem AbsConv.one (hρ : 0 ≤ ρ) : AbsConv (1 : PowerSeries ℂ) ρ := by
  refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
  have hn0 : n ≠ 0 := by simpa using hn
  simp [PowerSeries.coeff_one, hn0]

theorem AbsConv.pow (hρ : 0 ≤ ρ) (hf : AbsConv f ρ) : ∀ n, AbsConv (f ^ n) ρ
  | 0 => by
      rw [pow_zero]
      exact AbsConv.one hρ
  | n + 1 => by
      rw [pow_succ]
      exact AbsConv.mul hρ (AbsConv.pow hρ hf n) hf

theorem AbsConv.polynomial (hρ : 0 ≤ ρ) (p : Polynomial ℂ) :
    AbsConv (p : PowerSeries ℂ) ρ := by
  refine summable_of_ne_finset_zero (s := p.support) fun n hn => ?_
  rw [Polynomial.coeff_coe, Polynomial.notMem_support_iff.1 hn, norm_zero, zero_mul]

/-! ## `eval` is a ring homomorphism -/

theorem eval_add (hρ : 0 ≤ ρ) (hf : AbsConv f ρ) (hg : AbsConv g ρ) (ht : ‖t‖ ≤ ρ) :
    eval (f + g) t = eval f t + eval g t := by
  refine ((hasSum_eval (AbsConv.add hρ hf hg) ht).unique ?_)
  refine ((hasSum_eval hf ht).add (hasSum_eval hg ht)).congr_fun fun n => ?_
  rw [map_add, add_mul]

theorem eval_mul (hρ : 0 ≤ ρ) (hf : AbsConv f ρ) (hg : AbsConv g ρ) (ht : ‖t‖ ≤ ρ) :
    eval (f * g) t = eval f t * eval g t := by
  rw [eval, eval, eval, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (summable_norm hf ht) (summable_norm hg ht)]
  exact tsum_congr fun n => (antidiagonal_scaled f g t n).symm

theorem eval_one (ht : ‖t‖ ≤ ρ) : eval (1 : PowerSeries ℂ) t = 1 := by
  refine (hasSum_eval (AbsConv.one (le_trans (norm_nonneg t) ht)) ht).unique ?_
  have : HasSum (fun n => if n = 0 then (1 : ℂ) else 0) 1 := by
    simpa using hasSum_ite_eq (0 : ℕ) (1 : ℂ)
  refine this.congr_fun fun n => ?_
  rw [PowerSeries.coeff_one]
  split_ifs with h
  · rw [h]; simp
  · rw [zero_mul]

theorem eval_pow (hρ : 0 ≤ ρ) (hf : AbsConv f ρ) (ht : ‖t‖ ≤ ρ) :
    ∀ n, eval (f ^ n) t = eval f t ^ n
  | 0 => by rw [pow_zero, pow_zero, eval_one ht]
  | n + 1 => by
      rw [pow_succ, pow_succ, eval_mul hρ (AbsConv.pow hρ hf n) hf ht, eval_pow hρ hf ht n]

theorem eval_polynomial (hρ : 0 ≤ ρ) (p : Polynomial ℂ) (ht : ‖t‖ ≤ ρ) :
    eval (p : PowerSeries ℂ) t = p.eval t := by
  rw [eval, tsum_eq_sum (s := p.support) fun n hn => by
    rw [Polynomial.coeff_coe, Polynomial.notMem_support_iff.1 hn, zero_mul]]
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Polynomial.coeff_coe]

theorem AbsConv.zero (ρ : ℝ) : AbsConv (0 : PowerSeries ℂ) ρ := by
  have h : (fun n : ℕ => ‖coeff n (0 : PowerSeries ℂ)‖ * ρ ^ n) = fun _ => (0 : ℝ) := by
    funext n
    rw [map_zero, norm_zero, zero_mul]
  rw [AbsConv, h]
  exact summable_zero

theorem eval_zero (t : ℂ) : eval (0 : PowerSeries ℂ) t = 0 := by
  simp [eval]

theorem AbsConv.sum {ι : Type*} (hρ : 0 ≤ ρ) (s : Finset ι) (F : ι → PowerSeries ℂ)
    (h : ∀ i ∈ s, AbsConv (F i) ρ) : AbsConv (∑ i ∈ s, F i) ρ := by
  classical
  induction s using Finset.induction with
  | empty => simpa using AbsConv.zero ρ
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact AbsConv.add hρ (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem eval_sum {ι : Type*} (hρ : 0 ≤ ρ) (ht : ‖t‖ ≤ ρ) (s : Finset ι) (F : ι → PowerSeries ℂ)
    (h : ∀ i ∈ s, AbsConv (F i) ρ) : eval (∑ i ∈ s, F i) t = ∑ i ∈ s, eval (F i) t := by
  classical
  induction s using Finset.induction with
  | empty => simpa using eval_zero t
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        eval_add hρ (h a (Finset.mem_insert_self a s))
          (AbsConv.sum hρ s F fun i hi => h i (Finset.mem_insert_of_mem hi)) ht,
        ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

theorem AbsConv.X (hρ : 0 ≤ ρ) : AbsConv (PowerSeries.X : PowerSeries ℂ) ρ := by
  refine summable_of_ne_finset_zero (s := {1}) fun n hn => ?_
  have hn1 : n ≠ 1 := by simpa using hn
  simp [PowerSeries.coeff_X, hn1]

theorem eval_X (ht : ‖t‖ ≤ ρ) : eval (PowerSeries.X : PowerSeries ℂ) t = t := by
  refine (hasSum_eval (AbsConv.X (le_trans (norm_nonneg t) ht)) ht).unique ?_
  have h : HasSum (fun n : ℕ => if n = 1 then t else 0) t := by
    simpa using hasSum_ite_eq (1 : ℕ) t
  refine h.congr_fun fun n => ?_
  rw [PowerSeries.coeff_X]
  split_ifs with hn
  · rw [hn]; simp
  · rw [zero_mul]

/-! ## The identity theorem -/

/-- **A power series summing to zero on a disc of positive radius is zero.** -/
theorem eq_zero_of_eval_eq_zero (hρ : 0 < ρ) (hf : AbsConv f ρ)
    (hz : ∀ t : ℂ, ‖t‖ < ρ → eval f t = 0) : f = 0 := by
  set a : ℕ → ℂ := fun n => coeff n f with ha
  set p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ a with hp
  -- the radius is at least `ρ`
  have hbd : ∀ n, ‖p n‖ * (Real.toNNReal ρ : ℝ) ^ n ≤ ∑' n, ‖coeff n f‖ * ρ ^ n := by
    intro n
    rw [hp, FormalMultilinearSeries.ofScalars_norm, ha, Real.coe_toNNReal ρ hρ.le]
    exact hf.le_tsum n fun m _ => by positivity
  have hrad : (ENNReal.ofReal ρ) ≤ p.radius := by
    exact FormalMultilinearSeries.le_radius_of_bound p _ hbd
  -- the ball statement
  have hball : HasFPowerSeriesOnBall (fun _ : ℂ => (0 : ℂ)) p 0 (ENNReal.ofReal ρ) := by
    refine ⟨hrad, by simpa using hρ, fun {y} hy => ?_⟩
    have hy' : ‖y‖ < ρ := by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm y,
        ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg y)] at hy
      exact hy
    have h1 := hasSum_eval hf hy'.le
    rw [hz y hy'] at h1
    refine h1.congr_fun fun n => ?_
    rw [hp, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  have hconst : HasFPowerSeriesOnBall (fun _ : ℂ => (0 : ℂ))
      (constFormalMultilinearSeries ℂ ℂ (0 : ℂ)) 0 ⊤ :=
    hasFPowerSeriesOnBall_const
  have hEq : p = constFormalMultilinearSeries ℂ ℂ (0 : ℂ) :=
    hball.hasFPowerSeriesAt.eq_formalMultilinearSeries hconst.hasFPowerSeriesAt
  ext n
  have h2 := congrArg (fun q : FormalMultilinearSeries ℂ ℂ ℂ => q n fun _ => (1 : ℂ)) hEq
  simp only [hp, FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one,
    constFormalMultilinearSeries] at h2
  cases n with
  | zero => simpa [ha] using h2
  | succ k => simpa [ha] using h2

/-- The same on a *punctured* disc: multiplying by `X` fills in the origin. -/
theorem eq_zero_of_eval_eq_zero_punctured (hρ : 0 < ρ) (hf : AbsConv f ρ)
    (hz : ∀ t : ℂ, t ≠ 0 → ‖t‖ < ρ → eval f t = 0) : f = 0 := by
  have hXf : AbsConv (PowerSeries.X * f) ρ := AbsConv.mul hρ.le (AbsConv.X hρ.le) hf
  have hzero : PowerSeries.X * f = 0 := by
    refine eq_zero_of_eval_eq_zero hρ hXf fun t ht => ?_
    rw [eval_mul hρ.le (AbsConv.X hρ.le) hf ht.le, eval_X ht.le]
    rcases eq_or_ne t 0 with rfl | ht0
    · rw [zero_mul]
    · rw [hz t ht0 ht, mul_zero]
  ext n
  have h := congrArg (coeff (n + 1)) hzero
  rwa [PowerSeries.coeff_succ_X_mul, map_zero] at h

end SemialgMoments.PSEval
