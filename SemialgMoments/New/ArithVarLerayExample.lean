module

public import SemialgMoments.New.ArithVarLeraySys
public import SemialgMoments.New.ArithVarTwoPer
public import SemialgMoments.New.FiltVarUpper
public import SemialgMoments.New.FilteredJets

/-!
# Non-vacuity of the arc–period decomposition in dimension two

The pair `f(x, y) = x y` on `[0,1]²` with unit density has moments
`M m = ∫∫ (xy)^m = 1/(m+1)²` and moment generating function
`Σ_m t^m/(m+1)² = ∫₀¹ (-log v)/(1 - t v) dv` (since `∫₀¹ v^m (-log v) dv = 1/(m+1)²`).
The jump density `-log v` is a genuine (transcendental) period: near a real `t > 1`,
`2πi t⁻¹ log t = 2πi ∫_{1/t}^{1} dx/(t x)` is `2πi` times the period of the form `dx/(t x)` on the
line `w = 0` along the segment from the end point `x = 1/t` to the end point `x = 1`.

* `xyDatum`: the curve `w = 0`, the form `dx/(t x)`, the pole `x = 0`, the end points
  `x ∈ {1/t, 1}`; it is good off `{0, 1}` (`good_xy`);
* `perC_xy`: the period along `xyPath z` (the segment from `z⁻¹` to `1`) is `z⁻¹ log z`;
* `integral_pow_mul_negLog`: `∫₀¹ x^m (-log x) dx = 1/(m+1)²`;
* `hasSum_xy`: `Σ t^m/(m+1)² = momGen id (-log) 0 1 t` for `‖t‖ < 1`;
* `arcPerDecomp_xy`: **the arc–period decomposition** of `1/(m+1)²` (one arc `φ = id` on
  `[0,1]`, density `ρ = -log`, `R = 0`, `S₀ = ∅`, radius `1`);
* `exists_pair_xy`, `arcPerDecomp2_instance`: `1/(m+1)²` is the moment sequence of a semialgebraic
  pair with one term in two variables, which therefore satisfies the conclusion of
  `ArcPerDecomp2`.
-/

@[expose] public section
noncomputable section

open Filter Topology Set Polynomial unitInterval Problem26
open OAI.NumberTheory.Transcendence

namespace SemialgMoments.ArithVar.Leray

open SemialgMoments.OneVar SemialgMoments.Monodromy SemialgMoments.ArithVar.Two

/-- The datum: curve `w = 0`, form `dx/(t x)`, poles `x = 0`, end points `x ∈ {1/t, 1}`. -/
def xyDatum : PerDatum where
  P := X
  N := 1
  D := C (C X * X)
  B := X
  E := (C X * X - 1) * (X - 1)
  F := X

theorem xyP_eval (z x w : ℂ) : Two.evC xyDatum.P ((z, x), w) = w := by
  simp [xyDatum, Two.evC, spec3C, spec]

theorem xyN_eval (z x w : ℂ) : Two.evC xyDatum.N ((z, x), w) = 1 := by
  simp [xyDatum, Two.evC, spec3C, spec]

theorem xyD_eval (z x w : ℂ) : Two.evC xyDatum.D ((z, x), w) = z * x := by
  simp [xyDatum, Two.evC, spec3C, spec]

theorem xyB_eval (z x : ℂ) : bev xyDatum.B z x = x := by simp [xyDatum, bev]

theorem xyE_eval (z x : ℂ) : bev xyDatum.E z x = (z * x - 1) * (x - 1) := by simp [xyDatum, bev]

theorem xyF_eval (z x : ℂ) : bev xyDatum.F z x = x := by simp [xyDatum, bev]

theorem xy_spec3C_P (z : ℂ) : spec3C xyDatum.P z = X := by simp [xyDatum, spec3C]

theorem regular_X_C (x : ℂ) : x ∈ Regular (X : ℂ[X][X]) := by
  refine ⟨by simp, ?_⟩
  simpa [spec] using separable_X

theorem xy_toC_X : toC (X : KZ.Qbar[X][X]) = X := by simp [toC]

theorem xy_toC_E : toC xyDatum.E = (C X * X - 1) * (X - 1) := by simp [toC, xyDatum]

theorem xy_lc_toC_E : (toC xyDatum.E).leadingCoeff = X := by
  rw [xy_toC_E, leadingCoeff_mul]
  have h1 : (X - 1 : ℂ[X][X]).leadingCoeff = 1 := by
    simpa using leadingCoeff_X_sub_C (1 : ℂ[X])
  rw [h1, mul_one, leadingCoeff_sub_of_degree_lt]
  · simp
  · rw [degree_C_mul_X (X_ne_zero)]; simp

theorem good_xy {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1) : xyDatum.Good z where
  regB := by simp only [xyDatum]; rw [xy_toC_X]; exact regular_X_C z
  regE := by
    refine ⟨by rw [xy_lc_toC_E]; simpa using h0, ?_⟩
    have e : spec (toC xyDatum.E) z = C z * ((X - C z⁻¹) * (X - C 1)) := by
      refine Polynomial.funext fun x => ?_
      rw [toC_eval, xyE_eval]
      simp
      field_simp
    rw [e]
    have hne : z⁻¹ ≠ 1 := by
      intro h; apply h1; rw [← inv_inv z, h, inv_one]
    refine (separable_C _ |>.2 (Ne.isUnit h0)).mul ?_ ?_
    · refine (separable_X_sub_C).mul separable_X_sub_C ?_
      exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 hne).isUnit
    · exact ⟨C z⁻¹, 0, by rw [zero_mul, add_zero, ← C_mul, inv_mul_cancel₀ h0, C_1]⟩
  disj := fun x hx => by
    rw [xyB_eval] at hx; rw [xyE_eval, hx]; norm_num
  curve := fun x _ => by rw [xy_spec3C_P]; exact regular_X_C x
  pole := fun x w hx _ => by
    rw [xyB_eval] at hx; rw [xyD_eval]; exact mul_ne_zero h0 hx
  regF := by simp only [xyDatum]; rw [xy_toC_X]; exact regular_X_C z
  endF := fun x w _ hP => by rw [xyP_eval] at hP; rw [xyF_eval, hP]


/-- The segment from the end point `x = z⁻¹` to the end point `x = 1` on the line `w = 0`. -/
def xyPath (z : ℂ) (τ : I) : ℂ × ℂ := (z⁻¹ + ((τ : ℝ) : ℂ) * (1 - z⁻¹), 0)

theorem xyPath_re {z : ℂ} (hz : 0 < z.re) (τ : I) : 0 < (xyPath z τ).1.re := by
  have h1 : 0 < (z⁻¹).re := by
    rw [Complex.inv_re]; exact div_pos hz (Complex.normSq_pos.2 (fun h => by simp [h] at hz))
  have ht0 := τ.2.1
  have ht1 := τ.2.2
  simp only [xyPath, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.sub_re, Complex.one_re, zero_mul, sub_zero]
  rcases le_total (z⁻¹).re 1 with hle | hge
  · nlinarith [mul_nonneg ht0 (sub_nonneg.2 hle)]
  · nlinarith [mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 hge)]

theorem xyPath_slit {z : ℂ} (hz : 0 < z.re) (τ : I) : (xyPath z τ).1 ∈ Complex.slitPlane :=
  Or.inl (xyPath_re hz τ)

theorem rfun_xy (z x w : ℂ) : RfunC xyDatum.N xyDatum.D z x w = 1 / (z * x) := by
  simp only [RfunC, xyN_eval, xyD_eval]

theorem perC_xy {z : ℂ} (hz : 0 < z.re) : perC xyDatum z (xyPath z) = z⁻¹ * Complex.log z := by
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have hγ : Continuous (xyPath z) := by unfold xyPath; fun_prop
  set Φ : I → ℂ → ℂ := fun _ x => z⁻¹ * Complex.log x
  have hΦ : IsPrimAlong (spec3C xyDatum.P z) (RfunC xyDatum.N xyDatum.D z) (xyPath z) Φ := by
    refine ⟨⟨fun τ => analyticAt_const.mul (analyticAt_clog (xyPath_slit hz τ)),
      fun τ => Eventually.of_forall fun _ => EventuallyEq.rfl⟩, fun τ => ?_⟩
    filter_upwards [Complex.isOpen_slitPlane.mem_nhds (xyPath_slit hz τ)] with x hx
    rw [rfun_xy]
    have hx0 : x ≠ 0 := Complex.slitPlane_ne_zero hx
    convert ((Complex.hasDerivAt_log hx).const_mul z⁻¹) using 1
    field_simp
  unfold perC
  rw [per_eq' hγ hΦ]
  simp only [Φ, xyPath, Set.Icc.coe_one, Set.Icc.coe_zero, Complex.ofReal_one, Complex.ofReal_zero,
    one_mul, zero_mul, add_zero, add_sub_cancel, Complex.log_one, mul_zero, zero_sub]
  rw [Complex.log_inv]
  · ring
  · intro h; rw [Complex.arg_eq_pi_iff] at h; linarith [h.1]

theorem isFam_xy : IsFam xyDatum {z : ℂ | 0 < z.re} xyPath where
  cont := by
    unfold xyPath
    refine ContinuousOn.prodMk ?_ continuousOn_const
    refine (ContinuousOn.inv₀ (continuous_fst.continuousOn) fun q hq => ?_).add ?_
    · intro h; have := hq.1; simp only [mem_ofPred_eq] at this; rw [h] at this; simp at this
    · refine ContinuousOn.mul (by fun_prop) (continuousOn_const.sub ?_)
      refine ContinuousOn.inv₀ (continuous_fst.continuousOn) fun q hq => ?_
      intro h; have := hq.1; simp only [mem_ofPred_eq] at this; rw [h] at this; simp at this
  curve := fun z _ τ => by rw [xyP_eval]; rfl
  avoid := fun z hz τ => by
    rw [xyB_eval]; exact Complex.slitPlane_ne_zero (xyPath_slit hz τ)
  end0 := fun z hz => by
    have hz0 : z ≠ 0 := fun h => by simp [h] at hz
    simp [xyE_eval, xyPath, hz0]
  end1 := fun z _ => by
    simp [xyE_eval, xyPath]


open MeasureTheory

theorem xy_negLog_eq {x : ℝ} (hx : 0 ≤ x) : -Complex.log (x : ℂ) = ((-Real.log x : ℝ) : ℂ) := by
  rw [Complex.ofReal_neg, Complex.ofReal_log hx]

theorem intervalIntegrable_negLog :
    IntervalIntegrable (fun x : ℝ => -Complex.log (x : ℂ)) volume 0 1 := by
  have h : IntervalIntegrable (fun x : ℝ => ((-Real.log x : ℝ) : ℂ)) volume 0 1 :=
    ⟨(intervalIntegral.intervalIntegrable_log'.1.neg).ofReal, (intervalIntegral.intervalIntegrable_log'.2.neg).ofReal⟩
  refine h.congr fun x hx => ?_
  rw [uIoc_of_le zero_le_one] at hx
  exact (xy_negLog_eq hx.1.le).symm

/-- `∫₀¹ x^m (-log x) dx = 1/(m+1)²` (real version). -/
theorem integral_pow_mul_negLog_real (m : ℕ) :
    ∫ x in (0 : ℝ)..1, x ^ m * -Real.log x = 1 / ((m : ℝ) + 1) ^ 2 := by
  set G : ℝ → ℝ := fun x => (x ^ (m + 1) - (m + 1) * (x ^ (m + 1) * Real.log x)) / ((m : ℝ) + 1) ^ 2
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  have hGc : Continuous G := by
    have e : (fun x : ℝ => x ^ (m + 1) * Real.log x) = fun x => x ^ m * (x * Real.log x) := by
      funext x; ring
    have : Continuous fun x : ℝ => x ^ (m + 1) * Real.log x := by
      rw [e]; exact (continuous_pow m).mul Real.continuous_mul_log
    unfold G; fun_prop
  have hGd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt G (x ^ m * -Real.log x) x := by
    intro x hx
    have hx0 : x ≠ 0 := hx.1.ne'
    have h1 := hasDerivAt_pow (m + 1) x
    have h2 := (hasDerivAt_pow (m + 1) x).mul (Real.hasDerivAt_log hx0)
    have h3 := ((h1.sub (h2.const_mul ((m : ℝ) + 1))).div_const (((m : ℝ) + 1) ^ 2))
    convert h3 using 1
    field_simp
    push_cast
    ring
  have hint : IntervalIntegrable (fun x : ℝ => x ^ m * -Real.log x) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_log'.neg).continuousOn_mul (continuous_pow m).continuousOn
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hGc.continuousOn hGd hint]
  simp [G]

/-- `∫₀¹ x^m (-log x) dx = 1/(m+1)²`. -/
theorem integral_pow_mul_negLog (m : ℕ) :
    ∫ x in (0 : ℝ)..1, (x : ℂ) ^ m * -Complex.log (x : ℂ) = 1 / ((m : ℂ) + 1) ^ 2 := by
  have e : ∫ x in (0 : ℝ)..1, (x : ℂ) ^ m * -Complex.log (x : ℂ) =
      ∫ x in (0 : ℝ)..1, ((x ^ m * -Real.log x : ℝ) : ℂ) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le zero_le_one] at hx
    rw [xy_negLog_eq hx.1]; push_cast; rfl
  rw [e, intervalIntegral.integral_ofReal, integral_pow_mul_negLog_real]
  push_cast; rfl

theorem hasSum_xy {t : ℂ} (ht : ‖t‖ < 1) :
    HasSum (fun m : ℕ => 1 / ((m : ℂ) + 1) ^ 2 * t ^ m)
      (momGen (fun v => v) (fun v => -Complex.log v) 0 1 t) := by
  set F : ℕ → ℝ → ℂ := fun m x => (t * x) ^ m * -Complex.log (x : ℂ)
  have hFi : ∀ m, IntervalIntegrable (F m) volume 0 1 := fun m =>
    intervalIntegrable_negLog.continuousOn_mul (by fun_prop)
  have hFint : ∀ m, ∫ x in (0 : ℝ)..1, F m x = 1 / ((m : ℂ) + 1) ^ 2 * t ^ m := by
    intro m
    simp only [F, mul_pow, mul_assoc]
    rw [intervalIntegral.integral_const_mul, integral_pow_mul_negLog, mul_comm]
  have key := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume) (a := 0)
    (b := 1) (F := F) (f := fun x : ℝ => -Complex.log (x : ℂ) / (1 - t * (x : ℂ)))
    (fun m x => ‖t‖ ^ m * |Real.log x|)
    (fun m => (hFi m).def'.aestronglyMeasurable)
    (fun m => Eventually.of_forall fun x hx => by
      rw [uIoc_of_le zero_le_one] at hx
      simp only [F, norm_mul, norm_pow, norm_neg, Complex.norm_real]
      rw [← Complex.ofReal_log hx.1.le, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hx.1.le]
      refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) hx.1.le) ?_ m) (abs_nonneg _)
      nlinarith [norm_nonneg t, hx.2])
    (Eventually.of_forall fun x _ =>
      (summable_geometric_of_lt_one (norm_nonneg _) ht).mul_right _)
    (by
      have : (fun x : ℝ => ∑' m, ‖t‖ ^ m * |Real.log x|) =
          fun x => (1 - ‖t‖)⁻¹ * |Real.log x| := by
        funext x; rw [tsum_mul_right, tsum_geometric_of_lt_one (norm_nonneg _) ht]
      rw [this]
      exact (intervalIntegral.intervalIntegrable_log'.abs).const_mul _)
    (Eventually.of_forall fun x hx => by
      rw [uIoc_of_le zero_le_one] at hx
      have hn : ‖t * (x : ℂ)‖ < 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.1.le]
        nlinarith [norm_nonneg t, hx.2]
      have := (hasSum_geometric_of_norm_lt_one hn).mul_right (-Complex.log (x : ℂ))
      simpa [F, div_eq_inv_mul] using this)
  simp only [hFint] at key
  exact key


theorem arcPer_xy : ArcPer xyDatum (fun v => v) (fun v => -Complex.log v) 0 1 where
  le := zero_le_one
  analytic_φ := fun _ _ => analyticAt_id
  analytic_ρ := fun x hx => (analyticAt_clog (Or.inl (by simpa using hx.1))).neg
  int_ρ := intervalIntegrable_negLog
  crit := Set.finite_empty.subset fun x hx => by simp at hx
  jump := fun x hx _ _ _ => by
    refine ⟨fun u => -twoPiI * Complex.log u, ?_, Eventually.of_forall fun y => ?_⟩
    · have hre : 0 < ((x : ℂ)⁻¹).re := by
        rw [Complex.inv_re]
        simp only [Complex.ofReal_re, Complex.normSq_ofReal]
        have := hx.1
        positivity
      have hU : {z : ℂ | 0 < z.re} ∈ 𝓝 (x : ℂ)⁻¹ :=
        (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hre
      refine (perSys_of_fam hU isFam_xy).congr ?_
      filter_upwards [hU] with z hz
      rw [perC_xy hz, Complex.log_inv]
      · ring
      · intro h; rw [Complex.arg_eq_pi_iff] at h; linarith [h.1, (show 0 < z.re from hz)]
    · simp only [deriv_id'', div_one]
      ring

/-- **Non-vacuity of `ArcPerDecomp`** in a genuinely two-dimensional case: the moments
`1/(m+1)² = ∫∫_{[0,1]²} (xy)^m` of the pair `(xy, 1)` on `[0,1]²`. -/
theorem arcPerDecomp_xy :
    ArcPerDecomp (fun m => 1 / ((m : ℂ) + 1) ^ 2) xyDatum 1 (K := 1)
      (fun _ v => v) (fun _ v => -Complex.log v) (fun _ => 0) (fun _ => 1) (fun _ => 0) ∅ where
  pos := one_pos
  arc := fun _ => arcPer_xy
  good := by
    refine (Set.toFinite ({0, 1} : Set ℂ)).subset fun z hz => ?_
    by_contra h
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at h
    exact hz (good_xy h.1 h.2)
  fin := Set.finite_empty
  analytic_R := fun _ _ => analyticAt_const
  sum_eq := fun t ht => by
    simpa only [Finset.univ_unique, Finset.sum_singleton, zero_add] using hasSum_xy ht


/-- The pair `(x₀ x₁, 1_{(0,1)²})` in two variables (built by appending two unit intervals to
the point of mass `1`): a semialgebraic pair with one term of dimension `2` and moments
`1/(m+1)²`. -/
theorem exists_pair_xy : ∃ P : SemialgPair, P.r = 1 ∧ (∀ i, P.N i = 2) ∧
    ∀ m, P.moment m = 1 / ((m : ℂ) + 1) ^ 2 := by
  obtain ⟨g, hg⟩ := FiltVar.oneTerm_of_isSARealIn isSARealIn_zero_one
  have h2 := (hg.append.append).congr (M' := fun m => 1 / ((m : ℂ) + 1) ^ 2) fun m => by
    push_cast; field_simp
  exact ⟨h2.pair, rfl, fun _ => rfl, h2.pair_moment⟩

/-- **`ArcPerDecomp2` holds for a genuinely two-dimensional semialgebraic pair** (whose moment
generating function `Σ t^m/(m+1)² = ∫₀¹ (-log v)/(1 - t v) dv` is transcendental, with
logarithmic period jumps). -/
theorem arcPerDecomp2_instance : ∃ P : SemialgPair, (∀ i, P.N i ≤ 2) ∧
    ∃ (𝒟 : PerDatum) (r : ℝ) (K : ℕ) (φ ρ : Fin K → ℂ → ℂ) (a b : Fin K → ℝ) (R : ℂ → ℂ)
      (S₀ : Set ℂ), ArcPerDecomp P.moment 𝒟 r φ ρ a b R S₀ := by
  obtain ⟨P, -, hN, hM⟩ := exists_pair_xy
  have e : P.moment = (fun m : ℕ => 1 / ((m : ℂ) + 1) ^ 2) := by funext m; exact hM m
  exact ⟨P, fun i => (hN i).le, xyDatum, 1, 1, _, _, _, _, _, _, e ▸ arcPerDecomp_xy⟩

end SemialgMoments.ArithVar.Leray
