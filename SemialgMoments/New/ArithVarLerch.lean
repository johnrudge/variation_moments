module

public import SemialgMoments.New.ArithVarDefs
public import SemialgMoments.New.BranchClaimOneVar

/-!
# Arithmetic variation: the integral representation of shifted reciprocal power series

For rational `a > 0` and `d ≥ 1`,
`Σ_m t^m/(m+a)^d = (1/(d-1)!) ∫_1^∞ u^{-a} (log u)^{d-1}/(u - t) du` for `|t| < 1`, and the part
`u ≥ 2` of the integral is holomorphic on `|t| < 2`.  We prove this, split at `u = 2`, for finite
linear combinations (`lerch_series_eq`).
-/

@[expose] public section
noncomputable section

namespace SemialgMoments.ArithVar

open Complex Filter Topology Set MeasureTheory

/-- The density `Σ A_{a,d} u^{-a} (log u)^{d-1}/(d-1)!` (principal branches). -/
def lerchDens (E : Finset (ℚ × ℕ)) (A : ℚ × ℕ → ℂ) (t : ℂ) : ℂ :=
  ∑ p ∈ E, A p / ((p.2 - 1).factorial : ℂ) * t ^ (-((p.1 : ℚ) : ℂ)) * Complex.log t ^ (p.2 - 1)

theorem analyticAt_lerchDens (E : Finset (ℚ × ℕ)) (A : ℚ × ℕ → ℂ) {t : ℂ}
    (ht : t ∈ Complex.slitPlane) : AnalyticAt ℂ (lerchDens E A) t := by
  change AnalyticAt ℂ (fun t : ℂ => ∑ p ∈ E, A p / ((p.2 - 1).factorial : ℂ) *
    t ^ (-((p.1 : ℚ) : ℂ)) * Complex.log t ^ (p.2 - 1)) t
  refine Finset.analyticAt_fun_sum _ fun p _ => ?_
  exact (analyticAt_const.mul (analyticAt_id.cpow analyticAt_const ht)).mul
    ((analyticAt_clog ht).pow _)

/-! ## The real integrals in the variable `v = log u` -/

/-- The integrand `v^n e^{-(m+a)v}`. -/
def lerK (a : ℝ) (n m : ℕ) (v : ℝ) : ℝ := v ^ n * Real.exp (-((m + a) * v))

theorem lerK_continuous (a : ℝ) (n m : ℕ) : Continuous (lerK a n m) := by
  unfold lerK; fun_prop

theorem lerK_nonneg (a : ℝ) (n m : ℕ) {v : ℝ} (hv : 0 ≤ v) : 0 ≤ lerK a n m v := by
  unfold lerK; positivity

theorem lerK_integrableOn {a : ℝ} (ha : 0 < a) (n m : ℕ) :
    IntegrableOn (lerK a n m) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := n) (b := m + a)
    (by have := n.cast_nonneg (α := ℝ); linarith) one_pos (by positivity)
  refine h.congr_fun (fun v _ => ?_) measurableSet_Ioi
  simp [lerK, Real.rpow_natCast]
  left; ring

theorem lerK_integrableOn' {a : ℝ} (ha : 0 < a) (n m : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    IntegrableOn (lerK a n m) (Ioi c) :=
  (lerK_integrableOn ha n m).mono_set (Ioi_subset_Ioi hc)

theorem lerK_integral {a : ℝ} (ha : 0 < a) (n m : ℕ) :
    ∫ v in Ioi 0, lerK a n m v = n.factorial / (m + a) ^ (n + 1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := n + 1) (r := m + a)
    (by positivity) (by positivity)
  rw [Real.Gamma_nat_eq_factorial] at h
  have e : (fun v : ℝ => lerK a n m v) =
      fun t : ℝ => t ^ ((n : ℝ) + 1 - 1) * Real.exp (-((m + a) * t)) := by
    ext v; simp [lerK, Real.rpow_natCast]
  rw [e, h]
  have : (1 / ((m : ℝ) + a)) ^ ((n : ℝ) + 1) = (1 / ((m : ℝ) + a)) ^ (n + 1) := by
    exact_mod_cast Real.rpow_natCast (1 / ((m : ℝ) + a)) (n + 1)
  rw [this, one_div, inv_pow]
  have : ((m : ℝ) + a) ^ (n + 1) ≠ 0 := by positivity
  field_simp

/-- The head `∫_0^{log 2}`. -/
def lerHd (a : ℝ) (n m : ℕ) : ℝ := ∫ v in (0 : ℝ)..Real.log 2, lerK a n m v

/-- The tail `∫_{log 2}^∞`. -/
def lerTl (a : ℝ) (n m : ℕ) : ℝ := ∫ v in Ioi (Real.log 2), lerK a n m v

theorem ler_log2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two

theorem lerHd_add_lerTl {a : ℝ} (ha : 0 < a) (n m : ℕ) :
    lerHd a n m + lerTl a n m = n.factorial / (m + a) ^ (n + 1) := by
  rw [← lerK_integral ha n m]
  exact intervalIntegral.integral_interval_add_Ioi (lerK_integrableOn ha n m)
    (lerK_integrableOn' ha n m ler_log2_pos.le)

theorem lerTl_nonneg (a : ℝ) (n m : ℕ) : 0 ≤ lerTl a n m :=
  setIntegral_nonneg measurableSet_Ioi fun _ hv =>
    lerK_nonneg a n m (ler_log2_pos.le.trans (le_of_lt hv))

theorem lerTl_le {a : ℝ} (ha : 0 < a) (n m : ℕ) :
    lerTl a n m ≤ (1 / 2) ^ m * lerTl a n 0 := by
  unfold lerTl
  rw [← integral_const_mul]
  refine setIntegral_mono_on (lerK_integrableOn' ha n m ler_log2_pos.le)
    ((lerK_integrableOn' ha n 0 ler_log2_pos.le).const_mul _) measurableSet_Ioi fun v hv => ?_
  have hv0 : 0 < v := ler_log2_pos.trans hv
  have h1 : Real.exp (-((m : ℝ) * v)) ≤ (1 / 2) ^ m := by
    have : (1 / 2 : ℝ) ^ m = Real.exp ((m : ℝ) * (-Real.log 2)) := by
      rw [Real.exp_nat_mul, Real.exp_neg, Real.exp_log two_pos, one_div]
    rw [this]
    refine Real.exp_le_exp.2 ?_
    have : (m : ℝ) * Real.log 2 ≤ m * v := mul_le_mul_of_nonneg_left (le_of_lt hv) m.cast_nonneg
    linarith
  have h2 : lerK a n m v = Real.exp (-((m : ℝ) * v)) * lerK a n 0 v := by
    simp only [lerK, Nat.cast_zero, zero_add]
    rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  rw [h2]
  exact mul_le_mul_of_nonneg_right h1 (lerK_nonneg a n 0 hv0.le)

/-! ## The tail series -/

/-- The tail function `Σ_m c_m t^m`, `c_m = (1/n!) ∫_{log 2}^∞ v^n e^{-(m+a)v} dv`. -/
def lerTail (a : ℝ) (n : ℕ) (t : ℂ) : ℂ :=
  ∑' m : ℕ, ((lerTl a n m / n.factorial : ℝ) : ℂ) * t ^ m

theorem lerTail_summable {a : ℝ} (ha : 0 < a) (n : ℕ) {t : ℂ} (ht : ‖t‖ < 2) :
    Summable fun m : ℕ => ((lerTl a n m / n.factorial : ℝ) : ℂ) * t ^ m := by
  have hf : (0 : ℝ) < n.factorial := by positivity
  have hgeo : Summable fun m : ℕ => lerTl a n 0 / n.factorial * (‖t‖ / 2) ^ m :=
    (summable_geometric_of_lt_one (by positivity) (by linarith)).mul_left _
  refine Summable.of_norm_bounded hgeo fun m => ?_
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (lerTl_nonneg a n m) hf.le), div_pow]
  have := lerTl_le ha n m
  calc lerTl a n m / n.factorial * ‖t‖ ^ m
      ≤ ((1 / 2) ^ m * lerTl a n 0) / n.factorial * ‖t‖ ^ m := by gcongr
    _ = lerTl a n 0 / n.factorial * (‖t‖ ^ m / 2 ^ m) := by
        rw [one_div, inv_pow]; field_simp

theorem lerTail_analytic {a : ℝ} (ha : 0 < a) (n : ℕ) :
    AnalyticOnNhd ℂ (lerTail a n) (Metric.ball 0 2) :=
  BranchClaim.analyticOnNhd_seriesSum_disc two_pos fun _ ht => lerTail_summable ha n ht

/-! ## The head -/

theorem ler_head_hasSum {a : ℝ} (ha : 0 < a) (n : ℕ) {t : ℂ} (ht : ‖t‖ < 1) :
    HasSum (fun m : ℕ => ((lerHd a n m : ℝ) : ℂ) * t ^ m)
      (∫ v in (0 : ℝ)..Real.log 2, ((v ^ n * Real.exp (-(a * v)) : ℝ) : ℂ) /
        (1 - t * ((Real.exp (-v) : ℝ) : ℂ))) := by
  have key := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (a := 0) (b := Real.log 2)
    (F := fun (m : ℕ) (v : ℝ) => ((lerK a n m v : ℝ) : ℂ) * t ^ m)
    (f := fun v : ℝ => ((v ^ n * Real.exp (-(a * v)) : ℝ) : ℂ) /
        (1 - t * ((Real.exp (-v) : ℝ) : ℂ)))
    (fun m _ => Real.log 2 ^ n * ‖t‖ ^ m)
    (fun m => ((Complex.continuous_ofReal.comp (lerK_continuous a n m)).mul
      continuous_const).aestronglyMeasurable)
    ?_ ?_ ?_ ?_
  · refine key.congr_fun fun m => ?_
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal]; rfl
  · refine fun m => Filter.Eventually.of_forall fun v hv => ?_
    rw [uIoc_of_le ler_log2_pos.le] at hv
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (lerK_nonneg a n m hv.1.le)]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    unfold lerK
    have h1 : v ^ n ≤ Real.log 2 ^ n := pow_le_pow_left₀ hv.1.le hv.2 n
    have h2 : Real.exp (-((m + a) * v)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by have := mul_pos (show (0 : ℝ) < m + a by positivity) hv.1; linarith)
    calc v ^ n * Real.exp (-((m + a) * v)) ≤ Real.log 2 ^ n * 1 :=
          mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
      _ = _ := mul_one _
  · exact Filter.Eventually.of_forall fun v _ =>
      (summable_geometric_of_lt_one (norm_nonneg t) ht).mul_left _
  · exact intervalIntegrable_const
  · refine Filter.Eventually.of_forall fun v hv => ?_
    rw [uIoc_of_le ler_log2_pos.le] at hv
    have hlt : ‖t * ((Real.exp (-v) : ℝ) : ℂ)‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have : Real.exp (-v) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hv.1])
      calc ‖t‖ * Real.exp (-v) ≤ ‖t‖ * 1 := mul_le_mul_of_nonneg_left this (norm_nonneg t)
        _ < 1 := by linarith
    have h := (hasSum_geometric_of_norm_lt_one hlt).mul_left
      ((v ^ n * Real.exp (-(a * v)) : ℝ) : ℂ)
    rw [← div_eq_mul_inv] at h
    refine h.congr_fun fun m => ?_
    have : lerK a n m v = v ^ n * Real.exp (-(a * v)) * Real.exp (-v) ^ m := by
      unfold lerK
      rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [this, mul_pow]; push_cast; ring

/-- The density of a single pair, in real form. -/
def lerG (a : ℝ) (n : ℕ) (t : ℂ) (u : ℝ) : ℂ :=
  ((u ^ (-a) * Real.log u ^ n : ℝ) : ℂ) / ((u : ℂ) - t)

theorem lerG_continuousAt (a : ℝ) (n : ℕ) {t : ℂ} (ht : ‖t‖ < 1) {u : ℝ} (hu : 1 ≤ u) :
    ContinuousAt (lerG a n t) u := by
  have hu0 : 0 < u := by linarith
  unfold lerG
  refine ContinuousAt.div ?_ (by fun_prop) ?_
  · exact Complex.continuous_ofReal.continuousAt.comp
      ((Real.continuousAt_rpow_const u (-a) (Or.inl hu0.ne')).mul
        ((Real.continuousAt_log hu0.ne').pow n))
  · intro h
    have : (u : ℂ) = t := sub_eq_zero.1 h
    have h2 : ‖t‖ = u := by rw [← this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu0]
    linarith

theorem lerG_eq (a : ℝ) (n : ℕ) (t : ℂ) {u : ℝ} (hu : 0 ≤ u) :
    lerG a n t u = (u : ℂ) ^ (-(a : ℂ)) * Complex.log u ^ n / ((u : ℂ) - t) := by
  unfold lerG
  rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_cpow hu, Complex.ofReal_log hu,
    Complex.ofReal_neg]

theorem ler_subst (a : ℝ) (n : ℕ) {t : ℂ} (ht : ‖t‖ < 1) :
    (∫ v in (0 : ℝ)..Real.log 2, ((v ^ n * Real.exp (-(a * v)) : ℝ) : ℂ) /
        (1 - t * ((Real.exp (-v) : ℝ) : ℂ))) = ∫ u in (1 : ℝ)..2, lerG a n t u := by
  have h := intervalIntegral.integral_deriv_smul_comp' (a := 0) (b := Real.log 2)
    (f := Real.exp) (f' := Real.exp) (g := lerG a n t)
    (fun x _ => Real.hasDerivAt_exp x) Real.continuous_exp.continuousOn ?_
  · rw [Real.exp_zero, Real.exp_log two_pos] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun v _ => ?_
    simp only [Function.comp, lerG, Complex.real_smul, Real.log_exp]
    have h1 : Real.exp v ^ (-a) = Real.exp (-(a * v)) := by
      rw [← Real.exp_mul]; congr 1; ring
    have hE : ((Real.exp v : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos v).ne'
    have h2 : ((Real.exp (-v) : ℝ) : ℂ) = ((Real.exp v : ℝ) : ℂ)⁻¹ := by
      rw [Real.exp_neg, Complex.ofReal_inv]
    have h3 : (1 : ℂ) - t * ((Real.exp v : ℝ) : ℂ)⁻¹ =
        (((Real.exp v : ℝ) : ℂ) - t) / ((Real.exp v : ℝ) : ℂ) := by field_simp
    rw [h1, h2, h3, div_div_eq_mul_div, mul_comm (Real.exp (-(a * v))) (v ^ n)]
    ring
  · rintro u ⟨v, hv, rfl⟩
    rw [uIcc_of_le ler_log2_pos.le] at hv
    exact (lerG_continuousAt a n ht (Real.one_le_exp hv.1)).continuousWithinAt

/-- The representation for a single pair `(a, n + 1)`. -/
theorem ler_single {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ∃ T : ℂ → ℂ, AnalyticOnNhd ℂ T (Metric.ball 0 2) ∧ ∀ t : ℂ, ‖t‖ < 1 →
      IntervalIntegrable (fun u : ℝ => (u : ℂ) ^ (-(a : ℂ)) * Complex.log u ^ n / ((u : ℂ) - t))
        volume 1 2 ∧
      HasSum (fun m : ℕ => 1 / ((m : ℂ) + (a : ℂ)) ^ (n + 1) * t ^ m)
        (1 / (n.factorial : ℂ) *
          (∫ u in (1 : ℝ)..2, (u : ℂ) ^ (-(a : ℂ)) * Complex.log u ^ n / ((u : ℂ) - t)) +
          T t) := by
  refine ⟨lerTail a n, lerTail_analytic ha n, fun t ht => ?_⟩
  have hc : ContinuousOn
      (fun u : ℝ => (u : ℂ) ^ (-(a : ℂ)) * Complex.log u ^ n / ((u : ℂ) - t)) (Icc 1 2) := by
    refine ContinuousOn.congr (f := lerG a n t)
      (fun u hu => (lerG_continuousAt a n ht hu.1).continuousWithinAt) fun u hu => ?_
    exact (lerG_eq a n t (by linarith [hu.1])).symm
  refine ⟨hc.intervalIntegrable_of_Icc one_le_two, ?_⟩
  have hint : (∫ u in (1 : ℝ)..2, (u : ℂ) ^ (-(a : ℂ)) * Complex.log u ^ n / ((u : ℂ) - t)) =
      ∫ u in (1 : ℝ)..2, lerG a n t u := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le one_le_two] at hu
    exact (lerG_eq a n t (by linarith [hu.1])).symm
  have hhead := ler_head_hasSum ha n ht
  rw [ler_subst a n ht, ← hint] at hhead
  have htail := (lerTail_summable ha n (t := t) (by linarith)).hasSum
  have hsum := (hhead.mul_left (1 / (n.factorial : ℂ))).add htail
  refine hsum.congr_fun fun m => ?_
  have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hma : ((m : ℂ) + (a : ℂ)) ^ (n + 1) ≠ 0 := by
    have : ((m : ℝ) + a) ^ (n + 1) ≠ 0 := by positivity
    exact_mod_cast this
  have h := congrArg (fun x : ℝ => (x : ℂ)) (lerHd_add_lerTl ha n m)
  simp only [Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_natCast] at h
  have h' : (lerTl a n m : ℂ) = (n.factorial : ℂ) / ((m : ℂ) + a) ^ (n + 1) - lerHd a n m := by
    rw [← h]; ring
  rw [Complex.ofReal_div, Complex.ofReal_natCast, h']
  field_simp
  ring

/-! ## Finite linear combinations -/

theorem lerch_series_eq (E : Finset (ℚ × ℕ)) (A : ℚ × ℕ → ℂ)
    (hE : ∀ p ∈ E, 0 < p.1 ∧ 1 ≤ p.2) :
    ∃ Tail : ℂ → ℂ, AnalyticOnNhd ℂ Tail (Metric.ball 0 2) ∧ ∀ t : ℂ, ‖t‖ < 1 →
      HasSum (fun m : ℕ => (∑ p ∈ E, A p / ((m : ℂ) + ((p.1 : ℚ) : ℂ)) ^ p.2) * t ^ m)
        ((∫ u in (1 : ℝ)..2, lerchDens E A (u : ℂ) / ((u : ℂ) - t)) + Tail t) := by
  have H : ∀ p : ℚ × ℕ, ∃ T : ℂ → ℂ, p ∈ E → (AnalyticOnNhd ℂ T (Metric.ball 0 2) ∧
      ∀ t : ℂ, ‖t‖ < 1 →
      IntervalIntegrable (fun u : ℝ => (u : ℂ) ^ (-(((p.1 : ℚ) : ℝ) : ℂ)) *
        Complex.log u ^ (p.2 - 1) / ((u : ℂ) - t)) volume 1 2 ∧
      HasSum (fun m : ℕ => 1 / ((m : ℂ) + (((p.1 : ℚ) : ℝ) : ℂ)) ^ (p.2 - 1 + 1) * t ^ m)
        (1 / ((p.2 - 1).factorial : ℂ) *
          (∫ u in (1 : ℝ)..2, (u : ℂ) ^ (-(((p.1 : ℚ) : ℝ) : ℂ)) * Complex.log u ^ (p.2 - 1) /
            ((u : ℂ) - t)) + T t)) := by
    intro p
    by_cases hp : p ∈ E
    · obtain ⟨T, hT⟩ := ler_single (a := ((p.1 : ℚ) : ℝ)) (by exact_mod_cast (hE p hp).1) (p.2 - 1)
      exact ⟨T, fun _ => hT⟩
    · exact ⟨0, fun h => absurd h hp⟩
  choose T hT using H
  refine ⟨fun t => ∑ p ∈ E, A p * T p t, fun z hz => ?_, fun t ht => ?_⟩
  · exact Finset.analyticAt_fun_sum _ fun p hp => analyticAt_const.mul ((hT p hp).1 z hz)
  · have hs := hasSum_sum (s := E) fun p hp => ((hT p hp).2 t ht).2.mul_left (A p)
    have hI : (∫ u in (1 : ℝ)..2, lerchDens E A (u : ℂ) / ((u : ℂ) - t)) =
        ∑ p ∈ E, A p * (1 / ((p.2 - 1).factorial : ℂ) *
          (∫ u in (1 : ℝ)..2, (u : ℂ) ^ (-(((p.1 : ℚ) : ℝ) : ℂ)) * Complex.log u ^ (p.2 - 1) /
            ((u : ℂ) - t))) := by
      simp only [lerchDens, Finset.sum_div]
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun p _ => ?_
        rw [← mul_assoc, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun u _ => ?_
        simp only [Complex.ofReal_ratCast]
        ring
      · intro p hp
        convert ((hT p hp).2 t ht).1.const_mul (A p / ((p.2 - 1).factorial : ℂ)) using 1
        funext u
        simp only [Complex.ofReal_ratCast]
        ring
    rw [hI, ← Finset.sum_add_distrib]
    convert hs using 2
    · rename_i m
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Nat.sub_add_cancel (hE p hp).2]
      simp only [Complex.ofReal_ratCast]
      ring
    · rename_i p _
      ring

end SemialgMoments.ArithVar
