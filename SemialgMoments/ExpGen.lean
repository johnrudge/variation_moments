module

public import SemialgMoments.AlgPoly
public import SemialgMoments.PolyGrowth
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Polynomial.Basic

/-!
# The exponential generating function (paper, transcendence part of `cor:efunction`)

`𝓔(t) = Σ_m M_m t^m / m! = Σ_i ∫ exp(t f_i) h_i` is transcendental over `ℂ(t)` if no `f_i` is
constant and some `M_m` is not zero.
-/

open MeasureTheory Set Filter Bornology Topology
open scoped Nat

@[expose] public section
noncomputable section

namespace SemialgMoments

/-! ### Entire functions which are algebraic over `ℂ(t)` -/

theorem eval_norm_le (q : Polynomial ℂ) {t : ℂ} {N : ℕ} (hN : q.natDegree ≤ N) (ht : 1 ≤ ‖t‖) :
    ‖q.eval t‖ ≤ (∑ j ∈ Finset.range (q.natDegree + 1), ‖q.coeff j‖) * ‖t‖ ^ N := by
  rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  rw [norm_mul, norm_pow]
  gcongr
  exact (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)).trans hN

theorem exists_lower_bound {q : Polynomial ℂ} (hq : q ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ t in cobounded ℂ, δ ≤ ‖q.eval t‖ := by
  by_cases h : 0 < q.degree
  · exact ⟨1, one_pos, (q.tendsto_norm_atTop h tendsto_norm_cobounded_atTop).eventually_ge_atTop 1⟩
  · rw [Polynomial.eq_C_of_degree_le_zero (not_lt.1 h)] at hq ⊢
    refine ⟨‖q.coeff 0‖, norm_pos_iff.2 fun h0 => hq (by rw [h0, map_zero]), ?_⟩
    simp

/-- Cauchy's estimates for an everywhere convergent power series. -/
theorem coeff_bound {Φ : PowerSeries ℂ} {E : ℂ → ℂ} (hE : ∀ t, Ev Φ t (E t)) {r B : ℝ} (hr : 0 < r)
    (hB : ∀ t, ‖t‖ = r → ‖E t‖ ≤ B) (m : ℕ) : ‖PowerSeries.coeff m Φ‖ ≤ B / r ^ m := by
  let p : FormalMultilinearSeries ℂ ℂ ℂ :=
    FormalMultilinearSeries.ofScalars ℂ fun m => PowerSeries.coeff m Φ
  have hp : ∀ m (y : ℂ), p m (fun _ => y) = PowerSeries.coeff m Φ * y ^ m := fun m y => by
    simp [p, mul_comm]
  have hball : HasFPowerSeriesOnBall E p 0 ⊤ := by
    refine ⟨?_, by simp, fun {y} _ => ?_⟩
    · rw [top_le_iff]
      refine FormalMultilinearSeries.radius_eq_top_of_summable_norm _ fun s => ?_
      refine ((hE (s : ℝ)).1).congr fun m => ?_
      rw [norm_mul, norm_pow, Complex.norm_real, NNReal.norm_eq]
      simp [p]
    · rw [zero_add]
      simp_rw [hp]
      exact (hE y).2
  have hd : Differentiable ℂ E := fun z =>
    (hball.analyticAt_of_mem (by simp)).differentiableAt
  have h1 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (c := 0) m hr
    hd.diffContOnCl fun z hz => hB z (by simpa using hz)
  have h2 : iteratedDeriv m E 0 = (m ! : ℂ) * PowerSeries.coeff m Φ := by
    rw [iteratedDeriv_eq_iteratedFDeriv, ← hball.factorial_smul 1 m, hp]
    simp
  have h3 : (0 : ℝ) < m ! := by exact_mod_cast m.factorial_pos
  rw [h2, norm_mul, Complex.norm_natCast, mul_div_assoc] at h1
  exact le_of_mul_le_mul_left h1 h3

/-- An everywhere convergent power series which is algebraic over `ℂ(t)` is a polynomial. -/
theorem coeff_eventually_zero {Φ : PowerSeries ℂ} {E : ℂ → ℂ} (hE : ∀ t, Ev Φ t (E t))
    (halg : IsAlgebraic (Polynomial ℂ) Φ) : ∃ m₀, ∀ m ≥ m₀, PowerSeries.coeff m Φ = 0 := by
  obtain ⟨P, hP, hPΦ⟩ := halg
  have hrel : ∀ t, ∑ j ∈ Finset.range (P.natDegree + 1), (P.coeff j).eval t * E t ^ j = 0 := by
    intro t
    have h1 := Ev.sum (Finset.range (P.natDegree + 1)) fun j _ =>
      (Ev.poly (t := t) (P.coeff j)).mul ((hE t).pow j)
    have h2 : ∑ j ∈ Finset.range (P.natDegree + 1), (P.coeff j : PowerSeries ℂ) * Φ ^ j = 0 := by
      rw [← hPΦ, Polynomial.aeval_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Algebra.smul_def, PowerSeries.algebraMap_apply']
      simp
    rw [h2] at h1
    exact h1.unique Ev.zero
  set q := P.leadingCoeff with hq
  have hq0 : q ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hP
  obtain ⟨δ, hδ, hlow⟩ := exists_lower_bound hq0
  -- a bound for `q E` by polynomials
  obtain ⟨b, hb⟩ : ∃ (b : ℕ → Polynomial ℂ), ∀ t, ‖q.eval t * E t‖ ≤
      1 + ∑ j ∈ Finset.range P.natDegree, ‖(b j).eval t‖ := by
    rcases Nat.eq_zero_or_eq_succ_pred P.natDegree with h0 | h0
    · refine ⟨0, fun t => ?_⟩
      have h1 := hrel t
      rw [h0] at h1
      have h2 : q.eval t = 0 := by
        rw [hq, Polynomial.leadingCoeff, h0]; simpa using h1
      rw [h2, h0]; simp
    · set d := P.natDegree.pred
      rw [Nat.succ_eq_add_one] at h0
      refine ⟨fun j => P.coeff j * q ^ (d - j), fun t => ?_⟩
      rw [h0]
      refine root_bound ?_
      have h1 := hrel t
      rw [Finset.sum_range_succ, h0] at h1
      have h2 : ∑ j ∈ Finset.range (d + 1), (P.coeff j * q ^ (d - j)).eval t *
          (q.eval t * E t) ^ j =
          q.eval t ^ d * ∑ j ∈ Finset.range (d + 1), (P.coeff j).eval t * E t ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        have : q.eval t ^ d = q.eval t ^ (d - j) * q.eval t ^ j := by
          rw [← pow_add]; congr 1; omega
        rw [this, mul_pow, Polynomial.eval_mul, Polynomial.eval_pow]; ring
      have h3 : P.coeff (d + 1) = q := by rw [hq, Polynomial.leadingCoeff, h0]
      rw [h3] at h1
      rw [h2, mul_pow]
      linear_combination q.eval t ^ d * h1
  let N := (Finset.range P.natDegree).sup fun j => (b j).natDegree
  let K : ℝ := 1 + ∑ j ∈ Finset.range P.natDegree,
    ∑ i ∈ Finset.range ((b j).natDegree + 1), ‖(b j).coeff i‖
  have hgrow : ∀ᶠ r : ℝ in atTop, ∀ t : ℂ, ‖t‖ = r → ‖E t‖ ≤ K / δ * r ^ N := by
    obtain ⟨r₀, -, hr₀⟩ := (hasBasis_cobounded_norm (E := ℂ)).eventually_iff.1 hlow
    filter_upwards [eventually_ge_atTop (max r₀ 1)] with r hr t ht
    have h1 : 1 ≤ ‖t‖ := ht ▸ (le_max_right _ _).trans hr
    have h2 : δ ≤ ‖q.eval t‖ := hr₀ (show r₀ ≤ ‖t‖ from ht ▸ (le_max_left _ _).trans hr)
    have h3 : ‖q.eval t * E t‖ ≤ K * ‖t‖ ^ N := by
      refine (hb t).trans ?_
      rw [add_mul, Finset.sum_mul, one_mul]
      refine add_le_add (one_le_pow₀ h1) (Finset.sum_le_sum fun j hj => ?_)
      exact eval_norm_le _ (Finset.le_sup (f := fun j => (b j).natDegree) hj) h1
    rw [norm_mul] at h3
    rw [← ht, div_mul_eq_mul_div, le_div_iff₀ hδ, mul_comm]
    exact (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans h3
  refine ⟨N + 1, fun m hm => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  have h4 : Tendsto (fun r : ℝ => K / δ * (r ^ (k + 1))⁻¹) atTop (𝓝 (K / δ * 0)) :=
    ((tendsto_pow_atTop (Nat.succ_ne_zero k)).inv_tendsto_atTop).const_mul _
  rw [mul_zero] at h4
  refine norm_le_zero_iff.1 (ge_of_tendsto h4 ?_)
  filter_upwards [hgrow, eventually_gt_atTop 0] with r hr hr0
  refine (coeff_bound hE hr0 hr _).trans (le_of_eq ?_)
  field_simp
  ring

/-! ### The exponential generating function -/

section

variable {r : ℕ} {n : Fin r → ℕ} (f h : ∀ i, MvPolynomial (Fin (n i)) ℂ)

/-- The formal series `𝓔(t) = Σ_m M_m t^m / m!`. -/
def expSeries : PowerSeries ℂ := PowerSeries.mk fun m => polyMoment f h m / (m ! : ℂ)

/-- The entire function `𝓔(t) = Σ_i ∫_{[0,1]^{n_i}} exp(t f_i) h_i`. -/
def expFun (t : ℂ) : ℂ :=
  ∑ i, ∫ x in Icc (0 : Fin (n i) → ℝ) 1, Complex.exp (t * evR (f i) x) * evR (h i) x

theorem hasSum_exp_one {n : ℕ} (f h : MvPolynomial (Fin n) ℂ) (t : ℂ) :
    HasSum (fun m : ℕ => ∫ x in Icc (0 : Fin n → ℝ) 1, t ^ m / (m ! : ℂ) * (evR f x ^ m * evR h x))
      (∫ x in Icc (0 : Fin n → ℝ) 1, Complex.exp (t * evR f x) * evR h x) := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : Fin n → ℝ) 1) (continuous_evR f).continuousOn
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : Fin n → ℝ) 1) (continuous_evR h).continuousOn
  have : IsFiniteMeasure (volume.restrict (Icc (0 : Fin n → ℝ) 1)) :=
    ⟨by simpa using isCompact_Icc.measure_lt_top⟩
  refine hasSum_integral_of_dominated_convergence
    (fun m _ => (‖t‖ * |B|) ^ m / m ! * |D|) (fun m => ?_) (fun m => ?_) ?_ ?_ ?_
  · exact (continuous_const.mul (((continuous_evR f).pow m).mul
      (continuous_evR h))).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ fun x hx => ?_)
    have h1 := (hB x hx).trans (le_abs_self B)
    have h2 := (hD x hx).trans (le_abs_self D)
    rw [norm_mul, norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_natCast, mul_pow]
    calc ‖t‖ ^ m / m ! * (‖evR f x‖ ^ m * ‖evR h x‖)
        ≤ ‖t‖ ^ m / m ! * (|B| ^ m * |D|) := by gcongr
      _ = _ := by ring
  · exact ae_of_all _ fun x => (Real.summable_pow_div_factorial _).mul_right _
  · exact integrable_const _
  · refine ae_of_all _ fun x => ?_
    have h1 := (NormedSpace.expSeries_div_hasSum_exp (t * evR f x)).mul_right (evR h x)
    rw [← Complex.exp_eq_exp_ℂ] at h1
    convert h1 using 2 with m
    rw [mul_pow]; ring

/-- `Σ_m M_m t^m / m!` converges absolutely to `Σ_i ∫ exp(t f_i) h_i` for every `t`. -/
theorem ev_expSeries (t : ℂ) : Ev (expSeries f h) t (expFun f h t) := by
  obtain ⟨C, R, hC, hR, hb⟩ := polyMoment_bound f h
  constructor
  · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
      ((Real.summable_pow_div_factorial (R * ‖t‖)).mul_left C)
    rw [expSeries, PowerSeries.coeff_mk, norm_mul, norm_div, norm_pow, Complex.norm_natCast,
      mul_pow]
    calc ‖polyMoment f h m‖ / m ! * ‖t‖ ^ m ≤ C * R ^ m / m ! * ‖t‖ ^ m := by gcongr; exact hb m
      _ = _ := by ring
  · have h1 := hasSum_sum (s := Finset.univ) fun i _ => hasSum_exp_one (f i) (h i) t
    refine h1.congr_fun fun m => ?_
    simp only [expSeries, PowerSeries.coeff_mk, polyMoment, integral_const_mul, ← Finset.mul_sum]
    ring

/-- `𝓔(t) = Σ_m M_m t^m / m!` for all `t ∈ ℂ`. -/
theorem expFun_hasSum (t : ℂ) :
    HasSum (fun m : ℕ => polyMoment f h m / (m ! : ℂ) * t ^ m)
      (∑ i, ∫ x in Icc (0 : Fin (n i) → ℝ) 1, Complex.exp (t * evR (f i) x) * evR (h i) x) := by
  have := (ev_expSeries f h t).2
  simpa only [expSeries, PowerSeries.coeff_mk, expFun] using this

/-- **Transcendence part of the corollary on E-functions**: if no `f_i` is constant and `M_m ≠ 0`
for some `m`, then `𝓔(t) = Σ_m M_m t^m / m!` is transcendental over `ℂ(t)`. -/
theorem theorem_exp_transcendental (hf : ∀ i c, f i ≠ MvPolynomial.C c)
    (hne : ∃ m, polyMoment f h m ≠ 0) :
    ¬ IsAlgebraic (Polynomial ℂ) (PowerSeries.mk fun m => polyMoment f h m / (m ! : ℂ)) := by
  intro halg
  obtain ⟨m₀, h0⟩ := coeff_eventually_zero (ev_expSeries f h) halg
  obtain ⟨m, hm⟩ := hne
  refine hm (theorem_poly_i f h (fun i h => hf i 0 (by rw [h, map_zero])) ⟨m₀, fun k hk => ?_⟩ m)
  have h1 := h0 k hk
  rw [expSeries, PowerSeries.coeff_mk, div_eq_zero_iff] at h1
  exact h1.resolve_right (by exact_mod_cast k.factorial_ne_zero)

end

end SemialgMoments

end
