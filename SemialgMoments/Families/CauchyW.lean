module

public import SemialgMoments.Families.RaysAbs
public import SemialgMoments.New.Stieltjes

/-!
# The Cauchy transform of a complex measure `(f₀)_*(g μ)`

For a finite measure `μ`, a bounded measurable weight `g : α → ℂ` and a bounded real observable
`f₀`, the measure `ν = (f₀)_*(g μ)` is an arbitrary finite complex measure (polar decomposition).
Its Cauchy transform is `cTw μ g f₀ s = ∫ g(z)/(s - f₀(z)) dμ(z)`.

* `analyticAt_cTw`: analytic off the real axis.
* `seriesSum_eq_cTw`: the moment series is `t⁻¹ cTw(1/t)` near `0`.
* `stieltjes_testW`: Stieltjes inversion against continuous test functions.
-/

open MeasureTheory Set Filter Topology Real Asymptotics Complex Metric

@[expose] public section
noncomputable section

namespace SemialgMoments.ArithVar

variable {α : Type} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {f₀ : α → ℝ}
  {g : α → ℂ}

/-- The Cauchy transform `∫ g dμ/(s - f₀)`. -/
def cTw (μ : Measure α) (g : α → ℂ) (f₀ : α → ℝ) (s : ℂ) : ℂ := ∫ z, g z * (s - (f₀ z : ℂ))⁻¹ ∂μ

theorem integrable_kernelW (hg : Measurable g) {Bg : ℝ} (hgB : ∀ z, ‖g z‖ ≤ Bg)
    (hf₀ : Measurable f₀) {s : ℂ} (hs : s.im ≠ 0) :
    Integrable (fun z => g z * (s - (f₀ z : ℂ))⁻¹) μ :=
  Integrable.of_bound (hg.mul (measurable_const.sub (Complex.measurable_ofReal.comp hf₀)).inv
    |>.aestronglyMeasurable) (Bg * |s.im|⁻¹) (Eventually.of_forall fun z => by
      rw [norm_mul]
      exact mul_le_mul (hgB z) (norm_inv_sub_le hs (f₀ z)) (norm_nonneg _)
        ((norm_nonneg _).trans (hgB z)))

theorem differentiableAt_cTw (hg : Measurable g) {Bg : ℝ} (hgB : ∀ z, ‖g z‖ ≤ Bg)
    (hf₀ : Measurable f₀) {s₀ : ℂ} (hs : s₀.im ≠ 0) :
    DifferentiableAt ℂ (cTw μ g f₀) s₀ := by
  set ε := |s₀.im| / 2 with hε
  have hε0 : 0 < ε := by positivity
  have him : ∀ s ∈ ball s₀ ε, ε ≤ |s.im| := fun s hs' => by
    have h1 : |s.im - s₀.im| ≤ ‖s - s₀‖ := by
      rw [← Complex.sub_im]; exact Complex.abs_im_le_norm _
    rw [mem_ball, dist_eq_norm] at hs'
    have := abs_sub_abs_le_abs_sub s₀.im s.im
    rw [abs_sub_comm] at h1
    linarith [abs_sub_comm s₀.im s.im]
  have hne : ∀ s ∈ ball s₀ ε, s.im ≠ 0 := fun s hs' h => by
    have := him s hs'; rw [h, abs_zero] at this; linarith
  have hmeas : ∀ s : ℂ, AEStronglyMeasurable (fun z => g z * (s - (f₀ z : ℂ))⁻¹) μ := fun s =>
    (hg.mul (measurable_const.sub (Complex.measurable_ofReal.comp hf₀)).inv).aestronglyMeasurable
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (x₀ := s₀)
    (F := fun s z => g z * (s - (f₀ z : ℂ))⁻¹)
    (F' := fun s z => g z * (-1 / (s - (f₀ z : ℂ)) ^ 2))
    (bound := fun _ => Bg * (ε ^ 2)⁻¹) (ball_mem_nhds s₀ hε0)
    (Eventually.of_forall hmeas) (integrable_kernelW hg hgB hf₀ hs)
    ((hg.mul (measurable_const.div ((measurable_const.sub
      (Complex.measurable_ofReal.comp hf₀)).pow_const 2))).aestronglyMeasurable)
    (Eventually.of_forall fun z s hs' => by
      rw [norm_mul]
      refine mul_le_mul (hgB z) ?_ (norm_nonneg _) ((norm_nonneg _).trans (hgB z))
      rw [norm_div, norm_neg, norm_one, norm_pow, one_div]
      have h2 : ε ≤ ‖s - (f₀ z : ℂ)‖ := by
        refine (him s hs').trans ?_
        have : (s - (f₀ z : ℂ)).im = s.im := by simp
        rw [← this]; exact Complex.abs_im_le_norm _
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hε0.le h2 2))
    (integrable_const _)
    (Eventually.of_forall fun z s hs' => by
      have hsz : s - (f₀ z : ℂ) ≠ 0 := fun h => by
        have : (s - (f₀ z : ℂ)).im = 0 := by rw [h]; simp
        simp at this; exact hne s hs' this
      have := (((hasDerivAt_id s).sub_const (f₀ z : ℂ)).fun_inv hsz).const_mul (g z)
      simpa using this)
  exact key.2.differentiableAt

theorem analyticAt_cTw (hg : Measurable g) {Bg : ℝ} (hgB : ∀ z, ‖g z‖ ≤ Bg)
    (hf₀ : Measurable f₀) {s₀ : ℂ} (hs : s₀.im ≠ 0) : AnalyticAt ℂ (cTw μ g f₀) s₀ := by
  have hopen : IsOpen {s : ℂ | s.im ≠ 0} :=
    isOpen_ne_fun Complex.continuous_im continuous_const
  exact DifferentiableOn.analyticAt
    (fun s hs' => (differentiableAt_cTw hg hgB hf₀ hs').differentiableWithinAt)
    (hopen.mem_nhds hs)

/-- The moment series is `t⁻¹ cTw(1/t)` near `0`. -/
theorem seriesSum_eq_cTw (hg : Measurable g) {Bg : ℝ} (hgB : ∀ z, ‖g z‖ ≤ Bg)
    (hf₀ : Measurable f₀) {B : ℝ} (hB : ∀ x, |f₀ x| ≤ B)
    {M : ℕ → ℂ} (hM : ∀ m, M m = ∫ x, g x * (f₀ x : ℂ) ^ m ∂μ) {t : ℂ} (ht : ‖t‖ * B < 1)
    (ht0 : t ≠ 0) : BranchClaim.seriesSum M t = t⁻¹ * cTw μ g f₀ t⁻¹ := by
  set F : ℕ → α → ℂ := fun m x => g x * (t * f₀ x) ^ m with hF
  have hFb : ∀ m x, ‖F m x‖ ≤ Bg * (‖t‖ * B) ^ m := fun m x => by
    rw [hF, norm_mul, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hgB x) (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (hB x) (norm_nonneg _)) m) (by positivity)
      ((norm_nonneg _).trans (hgB x))
  have hFm : ∀ m, Measurable (F m) := fun m =>
    hg.mul ((measurable_const.mul (Complex.measurable_ofReal.comp hf₀)).pow_const m)
  have hFi : ∀ m, Integrable (F m) μ := fun m =>
    Integrable.of_bound (hFm m).aestronglyMeasurable (Bg * (‖t‖ * B) ^ m)
      (Eventually.of_forall (hFb m))
  by_cases hne : Nonempty α
  swap
  · have : IsEmpty α := not_nonempty_iff.1 hne
    have hμ : μ = 0 := Subsingleton.elim _ _
    simp [BranchClaim.seriesSum, hM, hμ, cTw]
  obtain ⟨x₀⟩ := hne
  have hB0 : 0 ≤ ‖t‖ * B := mul_nonneg (norm_nonneg _) ((abs_nonneg _).trans (hB x₀))
  have hBg0 : 0 ≤ Bg := (norm_nonneg _).trans (hgB x₀)
  have hsum : Summable fun m => ∫ x, ‖F m x‖ ∂μ := by
    refine Summable.of_nonneg_of_le (fun m => integral_nonneg fun x => norm_nonneg _)
      (fun m => ?_) (((summable_geometric_of_lt_one hB0 ht).mul_left Bg).mul_right (μ.real univ))
    calc ∫ x, ‖F m x‖ ∂μ ≤ ∫ _x, Bg * (‖t‖ * B) ^ m ∂μ :=
          integral_mono (hFi m).norm (integrable_const _) fun x => hFb m x
      _ = Bg * (‖t‖ * B) ^ m * μ.real univ := by rw [integral_const, smul_eq_mul, mul_comm]
  have hterm : ∀ m, M m * t ^ m = ∫ x, F m x ∂μ := fun m => by
    rw [hM, ← integral_mul_const]
    congr 1; funext x; simp only [hF]; rw [mul_pow]; ring
  have hgeo : ∀ x, ∑' m, F m x = t⁻¹ * (g x * (t⁻¹ - (f₀ x : ℂ))⁻¹) := fun x => by
    have hn : ‖t * (f₀ x : ℂ)‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (hB x) (norm_nonneg _)).trans_lt ht
    rw [hF, tsum_mul_left, tsum_geometric_of_norm_lt_one hn]
    have : (t⁻¹ - (f₀ x : ℂ))⁻¹ = t * (1 - t * (f₀ x : ℂ))⁻¹ := by
      rw [show t⁻¹ - (f₀ x : ℂ) = t⁻¹ * (1 - t * (f₀ x : ℂ)) by field_simp, mul_inv, inv_inv]
    rw [this]
    field_simp
  simp only [BranchClaim.seriesSum, hterm]
  rw [integral_tsum_of_summable_integral_norm hFi hsum, cTw, ← integral_const_mul]
  simp only [hgeo]

theorem cTw_diff (hg : Measurable g) {Bg : ℝ} (hgB : ∀ z, ‖g z‖ ≤ Bg) (hf₀ : Measurable f₀)
    (x : ℝ) {y : ℝ} (hy : 0 < y) :
    cTw μ g f₀ ((x : ℂ) + y * I) - cTw μ g f₀ ((x : ℂ) - y * I) =
      -2 * I * ∫ z, g z * ((y / ((x - f₀ z) ^ 2 + y ^ 2) : ℝ) : ℂ) ∂μ := by
  rw [cTw, cTw, ← integral_sub (integrable_kernelW hg hgB hf₀ (by simp [hy.ne']))
    (integrable_kernelW hg hgB hf₀ (by simp [hy.ne'])), ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  rw [← mul_sub, kernel_diff x (f₀ z) hy]
  ring

/-- **Stieltjes inversion for a complex measure, against continuous test functions.** -/
theorem stieltjes_testW (hg : Measurable g) {Bg : ℝ} (hgB : ∀ z, ‖g z‖ ≤ Bg)
    (hf₀ : Measurable f₀) {U : Set ℂ} (hU : IsOpen U) {a b : ℝ}
    (hab : ∀ x ∈ Icc a b, (x : ℂ) ∈ U) {Hp Hm : ℂ → ℂ} (hHp : ContinuousOn Hp U)
    (hHm : ContinuousOn Hm U) (hp : ∀ s ∈ U, 0 < s.im → Hp s = cTw μ g f₀ s)
    (hm : ∀ s ∈ U, s.im < 0 → Hm s = cTw μ g f₀ s) {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hφ0 : ∀ x ∉ Icc a b, φ x = 0) :
    ∫ z, g z * (φ (f₀ z) : ℂ) ∂μ =
      ∫ x in Icc a b, (φ x : ℂ) * (-(Hp x - Hm x) / (2 * π * I)) := by
  obtain ⟨B₁, hB₁⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hφ.continuousOn
  set B := max B₁ 0
  have hB : ∀ x, |φ x| ≤ B := fun x => by
    by_cases hx : x ∈ Icc a b
    · exact (hB₁ x hx).trans (le_max_left _ _)
    · rw [hφ0 x hx, abs_zero]; exact le_max_right _ _
  have hB0 : 0 ≤ B := le_max_right _ _
  have hBg0 : ∀ z, 0 ≤ Bg := fun z => (norm_nonneg _).trans (hgB z)
  set K : Set ℂ := (fun x : ℝ => (x : ℂ)) '' Icc a b
  have hKc : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  have hKU : K ⊆ U := by rintro _ ⟨x, hx, rfl⟩; exact hab x hx
  obtain ⟨δ, hδ, hδU⟩ := hKc.exists_cthickening_subset_open hU hKU
  have hKδ : IsCompact (Metric.cthickening δ K) := hKc.cthickening
  obtain ⟨Mp, hMp⟩ := hKδ.exists_bound_of_continuousOn (hHp.mono hδU)
  obtain ⟨Mm, hMm⟩ := hKδ.exists_bound_of_continuousOn (hHm.mono hδU)
  have hmem : ∀ x ∈ Icc a b, ∀ y : ℝ, |y| ≤ δ →
      (x : ℂ) + y * I ∈ Metric.cthickening δ K ∧ (x : ℂ) - y * I ∈ Metric.cthickening δ K :=
    fun x hx y hy => by
      refine ⟨Metric.mem_cthickening_of_dist_le _ (x : ℂ) δ K ⟨x, hx, rfl⟩ ?_,
        Metric.mem_cthickening_of_dist_le _ (x : ℂ) δ K ⟨x, hx, rfl⟩ ?_⟩
      · rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Complex.norm_I,
          mul_one, Real.norm_eq_abs]; exact hy
      · rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_real,
          Complex.norm_I, mul_one, Real.norm_eq_abs]; exact hy
  set F : ℝ → ℝ → ℂ := fun y x => (φ x : ℂ) * (Hp ((x : ℂ) + y * I) - Hm ((x : ℂ) - y * I))
  have hT1 : Tendsto (fun y => ∫ x in Icc a b, F y x) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ x in Icc a b, (φ x : ℂ) * (Hp x - Hm x))) := by
    have hev : ∀ᶠ y in 𝓝[>] (0 : ℝ), |y| ≤ δ := by
      filter_upwards [nhdsWithin_le_nhds (Icc_mem_nhds (by linarith : -δ < 0) hδ)] with y hy
      exact abs_le.2 hy
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => B * (max Mp 0 + max Mm 0))
      ?_ ?_ ?_ ?_
    · filter_upwards [hev] with y hy
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Icc
      refine (Complex.continuous_ofReal.comp hφ).continuousOn.mul (ContinuousOn.sub ?_ ?_)
      · exact (hHp.mono hδU).comp (by fun_prop : Continuous fun x : ℝ => (x : ℂ) + y * I).continuousOn
          fun x hx => (hmem x hx y hy).1
      · exact (hHm.mono hδU).comp (by fun_prop : Continuous fun x : ℝ => (x : ℂ) - y * I).continuousOn
          fun x hx => (hmem x hx y hy).2
    · filter_upwards [hev] with y hy
      refine (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun x hx => ?_)
      simp only [F, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul (hB x) ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) (norm_nonneg _)
        ((abs_nonneg _).trans (hB x))
      · exact (hMp _ (hmem x hx y hy).1).trans (le_max_left _ _)
      · exact (hMm _ (hmem x hx y hy).2).trans (le_max_left _ _)
    · exact integrableOn_const (measure_Icc_lt_top).ne
    · refine (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun x hx => ?_)
      have hxU := hab x hx
      have hp1 : Tendsto (fun y : ℝ => (x : ℂ) + y * I) (𝓝 (0 : ℝ)) (𝓝 (x : ℂ)) := by
        have := (by fun_prop : Continuous fun y : ℝ => (x : ℂ) + y * I).tendsto 0
        simpa using this
      have hm1 : Tendsto (fun y : ℝ => (x : ℂ) - y * I) (𝓝 (0 : ℝ)) (𝓝 (x : ℂ)) := by
        have := (by fun_prop : Continuous fun y : ℝ => (x : ℂ) - y * I).tendsto 0
        simpa using this
      exact (tendsto_const_nhds.mul ((((hHp.continuousAt (hU.mem_nhds hxU)).tendsto.comp hp1).sub
        ((hHm.continuousAt (hU.mem_nhds hxU)).tendsto.comp hm1)))).mono_left nhdsWithin_le_nhds
  set P : ℝ → ℝ → ℝ := fun y u => ∫ x, φ x * (y / ((x - u) ^ 2 + y ^ 2))
  have hT2 : ∀ᶠ y in 𝓝[>] (0 : ℝ), ∫ x in Icc a b, F y x =
      (-2 * I) * ∫ z, g z * (P y (f₀ z) : ℂ) ∂μ := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hδ)] with y hy hyδ
    have hy0 : (0 : ℝ) < y := hy
    have hyabs : |y| ≤ δ := by rw [abs_of_pos hy0]; exact le_of_lt hyδ
    have h1 : ∀ x ∈ Icc a b, F y x =
        (-2 * I) * ∫ z, (φ x : ℂ) * (g z * ((y / ((x - f₀ z) ^ 2 + y ^ 2) : ℝ) : ℂ)) ∂μ :=
      fun x hx => by
        have hpx := hp _ (hδU (hmem x hx y hyabs).1) (by simp [hy0])
        have hmx := hm _ (hδU (hmem x hx y hyabs).2) (by simp [hy0])
        simp only [F]
        rw [hpx, hmx, cTw_diff hg hgB hf₀ x hy0, integral_const_mul]
        ring
    rw [setIntegral_congr_fun measurableSet_Icc h1, integral_const_mul]
    congr 1
    have hint : Integrable (Function.uncurry fun (z : α) (x : ℝ) =>
        (φ x : ℂ) * (g z * ((y / ((x - f₀ z) ^ 2 + y ^ 2) : ℝ) : ℂ)))
        (μ.prod (volume.restrict (Icc a b))) := by
      refine Integrable.of_bound ?_ (B * (Bg * y⁻¹)) (Eventually.of_forall fun p => ?_)
      · refine Measurable.aestronglyMeasurable ?_
        refine (Complex.measurable_ofReal.comp (hφ.measurable.comp measurable_snd)).mul
          ((hg.comp measurable_fst).mul (Complex.measurable_ofReal.comp ?_))
        exact measurable_const.div
          (((measurable_snd.sub (hf₀.comp measurable_fst)).pow_const 2).add measurable_const)
      · simp only [Function.uncurry, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        refine mul_le_mul (hB _) (mul_le_mul (hgB _) ?_ (abs_nonneg _) (hBg0 p.1)) (by positivity)
          ((abs_nonneg _).trans (hB 0))
        rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
        have : y⁻¹ * ((p.2 - f₀ p.1) ^ 2 + y ^ 2) = y⁻¹ * (p.2 - f₀ p.1) ^ 2 + y := by
          field_simp
        rw [this]; nlinarith [mul_nonneg (inv_nonneg.2 hy0.le) (sq_nonneg (p.2 - f₀ p.1))]
    rw [← integral_integral_swap hint]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [P]
    rw [show (fun x => (φ x : ℂ) * (g z * ((y / ((x - f₀ z) ^ 2 + y ^ 2) : ℝ) : ℂ))) =
        fun x => g z * ((φ x * (y / ((x - f₀ z) ^ 2 + y ^ 2)) : ℝ) : ℂ) by
      funext x; push_cast; ring, integral_const_mul, integral_complex_ofReal]
    congr 2
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    rw [hφ0 x hx, zero_mul]
  have hT3 : Tendsto (fun y => ∫ z, g z * (P y (f₀ z) : ℂ) ∂μ) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ z, g z * ((π * φ (f₀ z) : ℝ) : ℂ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => Bg * (B * π)) ?_ ?_
      (integrable_const _) (Eventually.of_forall fun z => ?_)
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact (hg.mul (Complex.measurable_ofReal.comp
        ((continuous_poisson hφ hB hy).measurable.comp hf₀))).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact Eventually.of_forall fun z => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (hgB z) (abs_poisson_le hB (f₀ z) hy) (abs_nonneg _) (hBg0 z)
    · exact tendsto_const_nhds.mul ((Complex.continuous_ofReal.tendsto _).comp
        (poisson_limit hφ hB (f₀ z)))
  have hT4 : Tendsto (fun y => ∫ x in Icc a b, F y x) (𝓝[>] (0 : ℝ))
      (𝓝 ((-2 * I) * ∫ z, g z * ((π * φ (f₀ z) : ℝ) : ℂ) ∂μ)) :=
    (hT3.const_mul _).congr' (hT2.mono fun y h => h.symm)
  have hval := tendsto_nhds_unique hT1 hT4
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have e1 : (∫ x in Icc a b, (φ x : ℂ) * (-(Hp x - Hm x) / (2 * π * I))) =
      -(1 / (2 * π * I)) * ∫ x in Icc a b, (φ x : ℂ) * (Hp x - Hm x) := by
    rw [← integral_const_mul]; congr 1; funext x; ring
  have e2 : ∫ z, g z * ((π * φ (f₀ z) : ℝ) : ℂ) ∂μ = π * ∫ z, g z * (φ (f₀ z) : ℂ) ∂μ := by
    rw [← integral_const_mul]; congr 1; funext z; push_cast; ring
  rw [e1, hval, e2]
  field_simp

end SemialgMoments.ArithVar
