module

public import SemialgMoments.New.ThmCDens

/-!
# Lemma `stieltjes` of the variation manuscript

Let `H(s) = C ∫ dμ(z)/(s - f₀(z))` be the Cauchy transform of the measure `C · (f₀)_* μ`. If `H`
extends across an interval of the real axis from above and from below, by functions `H⁺` and `H⁻`
continuous on a neighbourhood `U` of the interval, then on that interval the measure has the
density `-(H⁺ - H⁻)/(2πi)`.

* `poisson_subst`, `poisson_limit`: the Poisson kernel `y/((x-u)²+y²)` is an approximate identity.
* `stieltjes_test`: the inversion formula against continuous test functions.
-/

open MeasureTheory Set Filter Topology Real Asymptotics Complex

@[expose] public section
noncomputable section

namespace SemialgMoments.ArithVar

/-! ### The Poisson kernel -/

theorem poisson_subst {φ : ℝ → ℝ} (u : ℝ) {y : ℝ} (hy : 0 < y) :
    ∫ x, φ x * (y / ((x - u) ^ 2 + y ^ 2)) = ∫ t, φ (u + y * t) * (1 + t ^ 2)⁻¹ := by
  set F : ℝ → ℝ := fun x => φ x * (y / ((x - u) ^ 2 + y ^ 2)) with hF
  have h1 : ∫ t, F (u + y * t) = |y⁻¹| * ∫ x, F x := by
    have : (∫ t, F (u + y * t)) = ∫ t, (fun x => F (u + x)) (y * t) := rfl
    rw [this, Measure.integral_comp_mul_left (fun x => F (u + x)) y, integral_add_left_eq_self F u]
    simp
  have h2 : (fun t => F (u + y * t)) = fun t => y⁻¹ * (φ (u + y * t) * (1 + t ^ 2)⁻¹) := by
    funext t
    simp only [hF]
    have : (u + y * t - u) ^ 2 + y ^ 2 = y ^ 2 * (1 + t ^ 2) := by ring
    rw [this]
    field_simp
  rw [h2, integral_const_mul, abs_of_pos (inv_pos.2 hy)] at h1
  have hy' : y⁻¹ ≠ 0 := inv_ne_zero hy.ne'
  exact (mul_left_cancel₀ hy' h1).symm

theorem integrable_poisson {φ : ℝ → ℝ} (hφ : Continuous φ) {B : ℝ} (hB : ∀ x, |φ x| ≤ B) (u y : ℝ) :
    Integrable fun t => φ (u + y * t) * (1 + t ^ 2)⁻¹ := by
  refine (integrable_inv_one_add_sq.const_mul B).mono'
    ((hφ.comp (continuous_const.add (continuous_const.mul continuous_id))).mul
      (Continuous.inv₀ (by fun_prop) fun t => by positivity : Continuous fun t : ℝ => (1 + t ^ 2)⁻¹)).aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : (0:ℝ) < (1 + t ^ 2)⁻¹)]
  exact mul_le_mul_of_nonneg_right (hB _) (by positivity)

/-- The Poisson integral is bounded by `π sup |φ|`. -/
theorem abs_poisson_le {φ : ℝ → ℝ} {B : ℝ} (hB : ∀ x, |φ x| ≤ B) (u : ℝ)
    {y : ℝ} (hy : 0 < y) : |∫ x, φ x * (y / ((x - u) ^ 2 + y ^ 2))| ≤ B * π := by
  rw [poisson_subst u hy, ← integral_univ_inv_one_add_sq, ← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
    (Eventually.of_forall fun t => abs_nonneg _) (integrable_inv_one_add_sq.const_mul B)
    (Eventually.of_forall fun t => ?_))
  simp only
  rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < (1 + t ^ 2)⁻¹)]
  exact mul_le_mul_of_nonneg_right (hB _) (by positivity)

/-- **The Poisson kernel is an approximate identity.** -/
theorem poisson_limit {φ : ℝ → ℝ} (hφ : Continuous φ) {B : ℝ} (hB : ∀ x, |φ x| ≤ B) (u : ℝ) :
    Tendsto (fun y : ℝ => ∫ x, φ x * (y / ((x - u) ^ 2 + y ^ 2))) (𝓝[>] (0 : ℝ))
      (𝓝 (π * φ u)) := by
  have hlim : Tendsto (fun y : ℝ => ∫ t, φ (u + y * t) * (1 + t ^ 2)⁻¹) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ t, φ u * (1 + t ^ 2)⁻¹)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => B * (1 + t ^ 2)⁻¹)
      (Eventually.of_forall fun y => (integrable_poisson hφ hB u y).aestronglyMeasurable)
      (Eventually.of_forall fun y => Eventually.of_forall fun t => ?_)
      (integrable_inv_one_add_sq.const_mul B) (Eventually.of_forall fun t => ?_)
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (by positivity : (0:ℝ) < (1 + t ^ 2)⁻¹)]
      exact mul_le_mul_of_nonneg_right (hB _) (by positivity)
    · have : Tendsto (fun y : ℝ => u + y * t) (𝓝 (0 : ℝ)) (𝓝 (u + 0 * t)) :=
        (continuous_const.add (continuous_id.mul continuous_const)).tendsto 0
      rw [zero_mul, add_zero] at this
      exact (((hφ.tendsto u).comp this).mul tendsto_const_nhds).mono_left nhdsWithin_le_nhds
  rw [integral_const_mul, integral_univ_inv_one_add_sq, mul_comm] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (poisson_subst u hy).symm

/-! ### The Cauchy transform -/

section Cauchy

variable {α : Type} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {f₀ : α → ℝ}

/-- The Cauchy transform `∫ dμ(z)/(s - f₀(z))`. -/
def cT (μ : Measure α) (f₀ : α → ℝ) (s : ℂ) : ℂ := ∫ z, (s - (f₀ z : ℂ))⁻¹ ∂μ

theorem kernel_diff (x u : ℝ) {y : ℝ} (hy : 0 < y) :
    ((x : ℂ) + y * I - u)⁻¹ - ((x : ℂ) - y * I - u)⁻¹ =
      -2 * I * ((y / ((x - u) ^ 2 + y ^ 2) : ℝ) : ℂ) := by
  have h1 : (x : ℂ) + y * I - u ≠ 0 := fun h => by
    have := congrArg Complex.im h; simp at this; linarith
  have h2 : (x : ℂ) - y * I - u ≠ 0 := fun h => by
    have := congrArg Complex.im h; simp at this; linarith
  have hden : ((x : ℂ) + y * I - u) * ((x : ℂ) - y * I - u) = (((x - u) ^ 2 + y ^ 2 : ℝ) : ℂ) := by
    push_cast; ring_nf; rw [I_sq]; ring
  have hpos : (((x - u) ^ 2 + y ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (x - u) ^ 2 + y ^ 2 ≠ 0)
  rw [inv_sub_inv h1 h2, hden]
  push_cast
  field_simp
  ring

theorem norm_inv_sub_le {s : ℂ} (h : s.im ≠ 0) (u : ℝ) : ‖(s - (u : ℂ))⁻¹‖ ≤ |s.im|⁻¹ := by
  rw [norm_inv]
  refine inv_anti₀ (abs_pos.2 h) ?_
  simpa using Complex.abs_im_le_norm (s - (u : ℂ))

theorem integrable_kernel (hf₀ : Measurable f₀) {s : ℂ} (hs : s.im ≠ 0) :
    Integrable (fun z => (s - (f₀ z : ℂ))⁻¹) μ :=
  Integrable.of_bound ((measurable_const.sub (Complex.measurable_ofReal.comp hf₀)).inv
    |>.aestronglyMeasurable) |s.im|⁻¹ (Eventually.of_forall fun z => norm_inv_sub_le hs (f₀ z))

theorem cT_diff (hf₀ : Measurable f₀) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    cT μ f₀ ((x : ℂ) + y * I) - cT μ f₀ ((x : ℂ) - y * I) =
      -2 * I * ((∫ z, y / ((x - f₀ z) ^ 2 + y ^ 2) ∂μ : ℝ) : ℂ) := by
  rw [cT, cT, ← integral_sub (integrable_kernel hf₀ (by simp [hy.ne'])) (integrable_kernel hf₀
    (by simp [hy.ne'])),
    ← integral_complex_ofReal, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun z => kernel_diff x (f₀ z) hy)

end Cauchy

/-! ### Stieltjes inversion against continuous test functions -/

section Inversion

variable {α : Type} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {f₀ : α → ℝ}

/-- The Poisson integral `u ↦ ∫ φ(x) y/((x-u)²+y²) dx` is continuous. -/
theorem continuous_poisson {φ : ℝ → ℝ} (hφ : Continuous φ) {B : ℝ} (hB : ∀ x, |φ x| ≤ B)
    {y : ℝ} (hy : 0 < y) : Continuous fun u : ℝ => ∫ x, φ x * (y / ((x - u) ^ 2 + y ^ 2)) := by
  have : (fun u : ℝ => ∫ x, φ x * (y / ((x - u) ^ 2 + y ^ 2))) =
      fun u : ℝ => ∫ t, φ (u + y * t) * (1 + t ^ 2)⁻¹ := funext fun u => poisson_subst u hy
  rw [this]
  refine continuous_of_dominated (bound := fun t => B * (1 + t ^ 2)⁻¹)
    (fun u => (integrable_poisson hφ hB u y).aestronglyMeasurable)
    (fun u => Eventually.of_forall fun t => ?_) (integrable_inv_one_add_sq.const_mul B)
    (Eventually.of_forall fun t => ?_)
  · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0:ℝ) < (1 + t ^ 2)⁻¹)]
    exact mul_le_mul_of_nonneg_right (hB _) (by positivity)
  · exact (hφ.comp (continuous_id.add continuous_const)).mul continuous_const

/-- **Lemma `stieltjes`, against continuous test functions.** -/
theorem stieltjes_test (hf₀ : Measurable f₀) (C : ℂ) {U : Set ℂ} (hU : IsOpen U) {a b : ℝ}
    (hab : ∀ x ∈ Icc a b, (x : ℂ) ∈ U) {Hp Hm : ℂ → ℂ} (hHp : ContinuousOn Hp U)
    (hHm : ContinuousOn Hm U) (hp : ∀ s ∈ U, 0 < s.im → Hp s = C * cT μ f₀ s)
    (hm : ∀ s ∈ U, s.im < 0 → Hm s = C * cT μ f₀ s) {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hφ0 : ∀ x ∉ Icc a b, φ x = 0) :
    C * ∫ z, (φ (f₀ z) : ℂ) ∂μ =
      ∫ x in Icc a b, (φ x : ℂ) * (-(Hp x - Hm x) / (2 * π * I)) := by
  -- bounds
  obtain ⟨B₁, hB₁⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hφ.continuousOn
  set B := max B₁ 0
  have hB : ∀ x, |φ x| ≤ B := fun x => by
    by_cases hx : x ∈ Icc a b
    · exact (hB₁ x hx).trans (le_max_left _ _)
    · rw [hφ0 x hx, abs_zero]; exact le_max_right _ _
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
  -- the limit of the boundary values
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
  -- the same integrals through the Cauchy transform
  set P : ℝ → ℝ → ℝ := fun y u => ∫ x, φ x * (y / ((x - u) ^ 2 + y ^ 2))
  have hT2 : ∀ᶠ y in 𝓝[>] (0 : ℝ), ∫ x in Icc a b, F y x =
      C * (-2 * I) * ((∫ z, P y (f₀ z) ∂μ : ℝ) : ℂ) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hδ)] with y hy hyδ
    have hy0 : (0 : ℝ) < y := hy
    have hyabs : |y| ≤ δ := by rw [abs_of_pos hy0]; exact le_of_lt hyδ
    have h1 : ∀ x ∈ Icc a b, F y x =
        C * (-2 * I) * ((φ x * ∫ z, y / ((x - f₀ z) ^ 2 + y ^ 2) ∂μ : ℝ) : ℂ) := fun x hx => by
      have hpx := hp _ (hδU (hmem x hx y hyabs).1) (by simp [hy0])
      have hmx := hm _ (hδU (hmem x hx y hyabs).2) (by simp [hy0])
      simp only [F]
      rw [hpx, hmx, ← mul_sub, cT_diff hf₀ x hy0]
      push_cast; ring
    rw [setIntegral_congr_fun measurableSet_Icc h1, integral_const_mul, integral_complex_ofReal]
    refine congrArg (fun t : ℝ => C * (-2 * I) * (t : ℂ)) ?_
    -- Fubini
    have hint : Integrable (Function.uncurry fun (z : α) (x : ℝ) =>
        φ x * (y / ((x - f₀ z) ^ 2 + y ^ 2))) (μ.prod (volume.restrict (Icc a b))) := by
      refine Integrable.of_bound ?_ (B * y⁻¹) (Eventually.of_forall fun p => ?_)
      · refine Measurable.aestronglyMeasurable ?_
        exact (hφ.measurable.comp measurable_snd).mul (measurable_const.div
          (((measurable_snd.sub (hf₀.comp measurable_fst)).pow_const 2).add measurable_const))
      · simp only [Function.uncurry, Real.norm_eq_abs, abs_mul]
        refine mul_le_mul (hB _) ?_ (abs_nonneg _) ((abs_nonneg _).trans (hB 0))
        rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
        have : y⁻¹ * ((p.2 - f₀ p.1) ^ 2 + y ^ 2) = y⁻¹ * (p.2 - f₀ p.1) ^ 2 + y := by
          field_simp
        rw [this]; nlinarith [mul_nonneg (inv_nonneg.2 hy0.le) (sq_nonneg (p.2 - f₀ p.1))]
    have hswap := integral_integral_swap hint
    rw [show (∫ x in Icc a b, φ x * ∫ z, y / ((x - f₀ z) ^ 2 + y ^ 2) ∂μ) =
        ∫ x in Icc a b, ∫ z, φ x * (y / ((x - f₀ z) ^ 2 + y ^ 2)) ∂μ by
      congr 1; funext x; rw [integral_const_mul], ← hswap]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [P]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    rw [hφ0 x hx, zero_mul]
  -- the limit through the Poisson kernel
  have hT3 : Tendsto (fun y => ∫ z, P y (f₀ z) ∂μ) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ z, π * φ (f₀ z) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => B * π) ?_ ?_
      (integrable_const _) (Eventually.of_forall fun z => poisson_limit hφ hB (f₀ z))
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact ((continuous_poisson hφ hB hy).measurable.comp hf₀).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs]; exact abs_poisson_le hB (f₀ z) hy
  have hT4 : Tendsto (fun y => ∫ x in Icc a b, F y x) (𝓝[>] (0 : ℝ))
      (𝓝 (C * (-2 * I) * ((∫ z, π * φ (f₀ z) ∂μ : ℝ) : ℂ))) :=
    (((Complex.continuous_ofReal.tendsto _).comp hT3).const_mul _).congr' (hT2.mono fun y h => h.symm)
  have hval := tendsto_nhds_unique hT1 hT4
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [integral_complex_ofReal]
  have e1 : (∫ x in Icc a b, (φ x : ℂ) * (-(Hp x - Hm x) / (2 * π * I))) =
      -(1 / (2 * π * I)) * ∫ x in Icc a b, (φ x : ℂ) * (Hp x - Hm x) := by
    rw [← integral_const_mul]; congr 1; funext x; ring
  rw [e1, hval, integral_const_mul]
  push_cast
  field_simp

end Inversion

/-! ### From test functions to intervals -/

/-- The density `(H⁻ - H⁺)/(2πi)` on the real axis. -/
def jumpDens (Hp Hm : ℂ → ℂ) (x : ℝ) : ℂ := (Hm x - Hp x) / (2 * π * I)

/-- Trapezoids approximating the indicator of `(c, d)`. -/
def trap (c d : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  max 0 (min 1 (min (((k : ℝ) + 1) * (x - c)) (((k : ℝ) + 1) * (d - x))))

theorem continuous_trap (c d : ℝ) (k : ℕ) : Continuous (trap c d k) := by
  unfold trap; fun_prop

theorem trap_nonneg (c d : ℝ) (k : ℕ) (x : ℝ) : 0 ≤ trap c d k x := le_max_left _ _

theorem trap_le_one (c d : ℝ) (k : ℕ) (x : ℝ) : trap c d k x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem abs_trap_le (c d : ℝ) (k : ℕ) (x : ℝ) : |trap c d k x| ≤ 1 := by
  rw [abs_of_nonneg (trap_nonneg c d k x)]; exact trap_le_one c d k x

theorem trap_eq_zero {c d : ℝ} (k : ℕ) {x : ℝ} (hx : x ∉ Icc c d) : trap c d k x = 0 := by
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rcases not_and_or.1 hx with h | h
  · push Not at h
    refine max_eq_left (min_le_of_right_le (min_le_of_left_le ?_))
    nlinarith
  · push Not at h
    refine max_eq_left (min_le_of_right_le (min_le_of_right_le ?_))
    nlinarith

theorem tendsto_trap (c d x : ℝ) :
    Tendsto (fun k : ℕ => trap c d k x) atTop (𝓝 ((Ioo c d).indicator 1 x)) := by
  by_cases hx : x ∈ Ioo c d
  · rw [indicator_of_mem hx, Pi.one_apply]
    obtain ⟨N, hN⟩ := exists_nat_gt (max (1 / (x - c)) (1 / (d - x)))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with k hk
    have hk' : max (1 / (x - c)) (1 / (d - x)) < (k : ℝ) + 1 := by
      have : (N : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have h1 : 1 ≤ ((k : ℝ) + 1) * (x - c) := by
      have := (le_max_left _ _).trans_lt hk'
      rw [div_lt_iff₀ (by linarith [hx.1])] at this; linarith
    have h2 : 1 ≤ ((k : ℝ) + 1) * (d - x) := by
      have := (le_max_right _ _).trans_lt hk'
      rw [div_lt_iff₀ (by linarith [hx.2])] at this; linarith
    simp only [trap]
    rw [min_eq_left (le_min h1 h2), max_eq_right zero_le_one]
  · rw [indicator_of_notMem hx]
    refine tendsto_const_nhds.congr fun k => ?_
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    symm
    rcases not_and_or.1 hx with h | h
    · push Not at h
      refine max_eq_left (min_le_of_right_le (min_le_of_left_le ?_))
      nlinarith
    · push Not at h
      refine max_eq_left (min_le_of_right_le (min_le_of_right_le ?_))
      nlinarith

section Intervals

variable {α : Type} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {f₀ : α → ℝ}

theorem continuousOn_jumpDens {U : Set ℂ} {ε : ℝ} (hεU : ∀ x ∈ Ioo 0 ε, (x : ℂ) ∈ U)
    {Hp Hm : ℂ → ℂ} (hHp : ContinuousOn Hp U) (hHm : ContinuousOn Hm U) :
    ContinuousOn (jumpDens Hp Hm) (Ioo 0 ε) := by
  unfold jumpDens
  exact ((hHm.comp Complex.continuous_ofReal.continuousOn hεU).sub
    (hHp.comp Complex.continuous_ofReal.continuousOn hεU)).div_const _

/-- **Lemma `stieltjes`, on intervals.** -/
theorem stieltjes_Ioo (hf₀ : Measurable f₀) (C : ℂ) {U : Set ℂ} (hU : IsOpen U) {ε : ℝ}
    (hεU : ∀ x ∈ Ioo 0 ε, (x : ℂ) ∈ U) {Hp Hm : ℂ → ℂ} (hHp : ContinuousOn Hp U)
    (hHm : ContinuousOn Hm U) (hp : ∀ s ∈ U, 0 < s.im → Hp s = C * cT μ f₀ s)
    (hm : ∀ s ∈ U, s.im < 0 → Hm s = C * cT μ f₀ s) {c d : ℝ} (hc : 0 < c) (hcd : c < d)
    (hd : d < ε) :
    C * ((μ (f₀ ⁻¹' Ioo c d)).toReal : ℂ) = ∫ x in Ioo c d, jumpDens Hp Hm x := by
  have hsub : Icc c d ⊆ Ioo 0 ε := fun x hx => ⟨hc.trans_le hx.1, hx.2.trans_lt hd⟩
  have hJc : ContinuousOn (jumpDens Hp Hm) (Icc c d) :=
    (continuousOn_jumpDens hεU hHp hHm).mono hsub
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hJc
  have hk : ∀ k : ℕ, C * ∫ z, (trap c d k (f₀ z) : ℂ) ∂μ =
      ∫ x in Icc c d, (trap c d k x : ℂ) * jumpDens Hp Hm x := fun k => by
    rw [stieltjes_test hf₀ C hU (fun x hx => hεU x (hsub hx)) hHp hHm hp hm (continuous_trap c d k)
      (fun x hx => trap_eq_zero k hx)]
    refine setIntegral_congr_fun measurableSet_Icc fun x _ => ?_
    simp only [jumpDens]; ring
  -- the left side
  have hL : Tendsto (fun k : ℕ => C * ∫ z, (trap c d k (f₀ z) : ℂ) ∂μ) atTop
      (𝓝 (C * ∫ z, (((Ioo c d).indicator 1 (f₀ z) : ℝ) : ℂ) ∂μ)) := by
    refine (tendsto_integral_of_dominated_convergence (fun _ => 1) (fun k => ?_)
      (integrable_const _) (fun k => Eventually.of_forall fun z => ?_)
      (Eventually.of_forall fun z => ?_)).const_mul C
    · exact (Complex.continuous_ofReal.comp (continuous_trap c d k)).measurable.comp hf₀
        |>.aestronglyMeasurable
    · rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_trap_le c d k _
    · exact (Complex.continuous_ofReal.tendsto _).comp (tendsto_trap c d (f₀ z))
  -- the right side
  have hR : Tendsto (fun k : ℕ => ∫ x in Icc c d, (trap c d k x : ℂ) * jumpDens Hp Hm x) atTop
      (𝓝 (∫ x in Icc c d, (((Ioo c d).indicator 1 x : ℝ) : ℂ) * jumpDens Hp Hm x)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => M) (fun k => ?_)
      (integrableOn_const measure_Icc_lt_top.ne) (fun k => ?_) ?_
    · exact ((Complex.continuous_ofReal.comp (continuous_trap c d k)).continuousOn.mul hJc)
        |>.aestronglyMeasurable measurableSet_Icc
    · refine (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun x hx => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |trap c d k x| * ‖jumpDens Hp Hm x‖ ≤ 1 * M :=
            mul_le_mul (abs_trap_le c d k x) (hM x hx) (norm_nonneg _) zero_le_one
        _ = M := one_mul M
    · exact Eventually.of_forall fun x =>
        ((Complex.continuous_ofReal.tendsto _).comp (tendsto_trap c d x)).mul tendsto_const_nhds
  have hval := tendsto_nhds_unique (hL.congr fun k => hk k) hR
  have e1 : ∫ z, (((Ioo c d).indicator 1 (f₀ z) : ℝ) : ℂ) ∂μ = ((μ (f₀ ⁻¹' Ioo c d)).toReal : ℂ) := by
    rw [integral_complex_ofReal]
    congr 1
    have : (fun z => (Ioo c d).indicator (1 : ℝ → ℝ) (f₀ z)) = (f₀ ⁻¹' Ioo c d).indicator 1 := by
      funext z; by_cases h : f₀ z ∈ Ioo c d
      · rw [indicator_of_mem h, indicator_of_mem (show z ∈ f₀ ⁻¹' Ioo c d from h)]; rfl
      · rw [indicator_of_notMem h, indicator_of_notMem (show z ∉ f₀ ⁻¹' Ioo c d from h)]
    rw [this, integral_indicator_one (hf₀ measurableSet_Ioo), measureReal_def]
  have e2 : ∫ x in Icc c d, (((Ioo c d).indicator 1 x : ℝ) : ℂ) * jumpDens Hp Hm x =
      ∫ x in Ioo c d, jumpDens Hp Hm x := by
    have : (fun x => (((Ioo c d).indicator 1 x : ℝ) : ℂ) * jumpDens Hp Hm x) =
        (Ioo c d).indicator (jumpDens Hp Hm) := by
      funext x; by_cases h : x ∈ Ioo c d
      · rw [indicator_of_mem h, indicator_of_mem h, Pi.one_apply, Complex.ofReal_one, one_mul]
      · rw [indicator_of_notMem h, indicator_of_notMem h, Complex.ofReal_zero, zero_mul]
    rw [this, setIntegral_indicator measurableSet_Ioo, inter_eq_right.2 Ioo_subset_Icc_self]
  rw [← e1, hval, e2]

end Intervals

/-! ### From intervals to the density -/

/-- A function continuous on `(0, ε)` whose integrals over all subintervals vanish is zero there. -/
theorem eq_zero_of_integral_Ioo {ε : ℝ} {g : ℝ → ℂ} (hg : ContinuousOn g (Ioo 0 ε))
    (h : ∀ c d, 0 < c → c < d → d < ε → ∫ x in Ioo c d, g x = 0) : ∀ x ∈ Ioo 0 ε, g x = 0 := by
  intro x hx
  have hc : 0 < x / 2 := by linarith [hx.1]
  have hcx : x / 2 < x := by linarith [hx.1]
  have hii : IntervalIntegrable g volume (x / 2) x := by
    refine (hg.mono fun y hy => ?_).intervalIntegrable
    rw [uIcc_of_le hcx.le] at hy
    exact ⟨hc.trans_le hy.1, hy.2.trans_lt hx.2⟩
  have hd := intervalIntegral.integral_hasDerivAt_right hii
    (hg.stronglyMeasurableAtFilter isOpen_Ioo x hx) (hg.continuousAt (isOpen_Ioo.mem_nhds hx))
  have hz : (fun u => ∫ t in (x / 2)..u, g t) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds (show x ∈ Ioo (x / 2) ε from ⟨hcx, hx.2⟩)] with u hu
    rw [intervalIntegral.integral_of_le hu.1.le, integral_Ioc_eq_integral_Ioo]
    exact h _ u hc hu.1 hu.2
  exact hd.unique ((hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq hz)

/-- **Corollary `rays`(2) on the ray `s = r`, with Proposition `continuation`**, as a hypothesis.
If the moments of `C · (f₀)_* μ` have a presentation of dimension at most `n`, then its Cauchy
transform `H = C ∫ dμ/(s - f₀)` continues across an interval `(0, ε)` from above and from below,
by `H⁺` and `H⁻` continuous on a neighbourhood `U`, and the difference of the two branches satisfies
`(H⁻ - H⁺)/(2πi) ∈ ℐ_{n-1}` (and `H⁺ = H⁻` there if `n = 0`). -/
def RaysHyp (n : ℕ) : Prop :=
  ∀ (P : SemialgPair), (∀ i, P.N i ≤ n) →
    ∀ {α : Type} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ] (f₀ : α → ℝ) (C : ℂ),
      Measurable f₀ → (∀ᵐ x ∂μ, 0 < f₀ x) → (∃ B, ∀ x, |f₀ x| ≤ B) →
      (∀ m, P.moment m = C * ∫ x, (f₀ x : ℂ) ^ m ∂μ) →
      ∃ ε : ℝ, 0 < ε ∧ ∃ (U : Set ℂ) (Hp Hm : ℂ → ℂ), IsOpen U ∧
        (∀ x ∈ Ioo 0 ε, (x : ℂ) ∈ U) ∧ ContinuousOn Hp U ∧ ContinuousOn Hm U ∧
        (∀ s ∈ U, 0 < s.im → Hp s = C * cT μ f₀ s) ∧ (∀ s ∈ U, s.im < 0 → Hm s = C * cT μ f₀ s) ∧
        (n = 0 → ∀ x ∈ Ioo 0 ε, Hp x = Hm x) ∧ (∀ q, n = q + 1 → InI q (jumpDens Hp Hm))

/-- **Lemma `stieltjes` proves `DensHyp` from `RaysHyp`.** -/
theorem densHyp_of_raysHyp {n : ℕ} (hR : RaysHyp n) : DensHyp n := by
  intro P hN α _ μ _ f₀ C hf₀ hpos hbd hmom
  obtain ⟨ε, hε, U, Hp, Hm, hU, hεU, hHp, hHm, hp, hm, hn0, hq⟩ :=
    hR P hN μ f₀ C hf₀ hpos hbd hmom
  set J := jumpDens Hp Hm with hJdef
  have hJc : ContinuousOn J (Ioo 0 ε) := continuousOn_jumpDens hεU hHp hHm
  set ν : Measure ℝ := μ.map f₀ with hν
  have hI : ∀ c d, 0 < c → c < d → d < ε → C * ((ν (Ioo c d)).toReal : ℂ) = ∫ x in Ioo c d, J x :=
    fun c d hc hcd hd => by
      rw [hν, Measure.map_apply hf₀ measurableSet_Ioo]
      exact stieltjes_Ioo hf₀ C hU hεU hHp hHm hp hm hc hcd hd
  have hJint : ∀ c d, 0 < c → d < ε → IntegrableOn J (Ioo c d) := fun c d hc hd =>
    ((hJc.mono fun x hx => ⟨hc.trans_le hx.1, hx.2.trans_lt hd⟩).integrableOn_Icc).mono_set
      Ioo_subset_Icc_self
  refine ⟨ε, hε, J, fun h0 x hx => ?_, fun q hnq => hq q hnq, ?_⟩
  · simp only [hJdef, jumpDens, hn0 h0 x hx, sub_self, zero_div]
  by_cases hC : C = 0
  · -- no mass: `J = 0` on `(0, ε)`
    have hJ0 := eq_zero_of_integral_Ioo hJc fun c d hc hcd hd => by
      rw [← hI c d hc hcd hd, hC, zero_mul]
    refine ⟨integrableOn_zero.congr_fun (fun x hx => (hJ0 x hx).symm) measurableSet_Ioo,
      fun φ _ _ => ?_⟩
    rw [hC, zero_mul, setIntegral_congr_fun measurableSet_Ioo (g := fun _ => (0 : ℂ))
      fun x hx => by simp only; rw [hJ0 x hx, mul_zero]]
    simp
  -- `J/C` is real and nonnegative
  have hq' : ∀ c d, 0 < c → c < d → d < ε →
      ∫ x in Ioo c d, J x / C = ((ν (Ioo c d)).toReal : ℂ) := fun c d hc hcd hd => by
    rw [integral_div, ← hI c d hc hcd hd]; field_simp
  have hre_int : ∀ c d, 0 < c → c < d → d < ε →
      ∫ x in Ioo c d, (J x / C).re = (ν (Ioo c d)).toReal := fun c d hc hcd hd => by
    have := integral_re (𝕜 := ℂ) ((hJint c d hc hd).div_const C)
    simp only [RCLike.re_to_complex] at this
    rw [this, hq' c d hc hcd hd, Complex.ofReal_re]
  have him : ∀ x ∈ Ioo 0 ε, (J x / C).im = 0 := by
    have hcont : ContinuousOn (fun x => (((J x / C).im : ℝ) : ℂ)) (Ioo 0 ε) :=
      Complex.continuous_ofReal.comp_continuousOn
        (Complex.continuous_im.comp_continuousOn (hJc.div_const C))
    have := eq_zero_of_integral_Ioo hcont fun c d hc hcd hd => by
      have h2 := integral_im (𝕜 := ℂ) ((hJint c d hc hd).div_const C)
      simp only [RCLike.im_to_complex] at h2
      rw [integral_complex_ofReal, h2, hq' c d hc hcd hd, Complex.ofReal_im, Complex.ofReal_zero]
    intro x hx
    exact_mod_cast this x hx
  have hre : ∀ x ∈ Ioo 0 ε, 0 ≤ (J x / C).re := by
    intro x hx
    by_contra hneg
    push Not at hneg
    have hcont : ContinuousAt (fun y => (J y / C).re) x :=
      Complex.continuous_re.continuousAt.comp
        ((hJc.continuousAt (isOpen_Ioo.mem_nhds hx)).div_const C)
    have hev : ∀ᶠ y in 𝓝 x, (J y / C).re < 0 ∧ y ∈ Ioo 0 ε :=
      (hcont.eventually (gt_mem_nhds hneg)).and (isOpen_Ioo.mem_nhds hx)
    obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 hev
    have hball' : ∀ y ∈ Icc x (x + η / 2), (J y / C).re < 0 ∧ y ∈ Ioo 0 ε := fun y hy =>
      hball (by rw [Real.dist_eq, abs_of_nonneg (by linarith [hy.1])]; linarith [hy.2])
    have hd := (hball' (x + η / 2) ⟨by linarith, le_rfl⟩).2
    have hcont' : ContinuousOn (fun y => -(J y / C).re) (uIcc x (x + η / 2)) := by
      rw [uIcc_of_le (by linarith)]
      exact (Complex.continuous_re.comp_continuousOn
        ((hJc.mono fun y hy => (hball' y hy).2).div_const C)).neg
    have hpos := intervalIntegral.intervalIntegral_pos_of_pos_on hcont'.intervalIntegrable
      (fun y hy => by linarith [(hball' y ⟨hy.1.le, hy.2.le⟩).1]) (by linarith : x < x + η / 2)
    rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo, integral_neg,
      hre_int x _ hx.1 (by linarith) hd.2] at hpos
    linarith [ENNReal.toReal_nonneg (a := ν (Ioo x (x + η / 2)))]
  -- the real density
  classical
  set r : ℝ → ℝ := (Ioo 0 ε).indicator fun x => (J x / C).re with hr
  have hr0 : ∀ x, 0 ≤ r x := fun x => by
    by_cases hx : x ∈ Ioo 0 ε
    · rw [hr, indicator_of_mem hx]; exact hre x hx
    · rw [hr, indicator_of_notMem hx]
  have hrm : Measurable r := by
    have h1 : ContinuousOn (fun x => (J x / C).re) (Ioo 0 ε) :=
      Complex.continuous_re.comp_continuousOn (hJc.div_const C)
    have := h1.measurable_piecewise (g := fun _ => (0 : ℝ)) continuousOn_const measurableSet_Ioo
    convert this using 1
    funext x; by_cases hx : x ∈ Ioo 0 ε <;> simp [hr, hx, Set.piecewise]
  have hrJ : ∀ x ∈ Ioo 0 ε, J x = C * (r x : ℂ) := fun x hx => by
    have h1 : J x / C = ((J x / C).re : ℂ) := Complex.ext (by simp) (by simp [him x hx])
    rw [hr, indicator_of_mem hx, ← h1]; field_simp
  have hrcd : ∀ c d, 0 < c → c < d → d < ε → ∫ x in Ioo c d, r x = (ν (Ioo c d)).toReal :=
    fun c d hc hcd hd => by
      rw [← hre_int c d hc hcd hd]
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
      rw [hr, indicator_of_mem (show x ∈ Ioo 0 ε from ⟨hc.trans hx.1, hx.2.trans hd⟩)]
  set dens : ℝ → ENNReal := fun x => ENNReal.ofReal (r x) with hdens
  set m₂ : Measure ℝ := volume.withDensity dens with hm₂
  have hm₂cd : ∀ c d, 0 < c → c < d → d < ε → m₂ (Ioo c d) = ν (Ioo c d) := fun c d hc hcd hd => by
    have hri : IntegrableOn r (Ioo c d) := by
      refine IntegrableOn.congr_fun (show IntegrableOn (fun x => (J x / C).re) (Ioo c d) volume from
        ((hJint c d hc hd).div_const C).re) (fun x hx => ?_) measurableSet_Ioo
      rw [hr, indicator_of_mem (show x ∈ Ioo 0 ε from ⟨hc.trans hx.1, hx.2.trans hd⟩)]
    rw [hm₂, withDensity_apply _ measurableSet_Ioo, hdens,
      ← ofReal_integral_eq_lintegral_ofReal hri (Eventually.of_forall hr0),
      hrcd c d hc hcd hd, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hL : ∀ c d, 0 ≤ c → c < d → d ≤ ε → ν (Ioo c d) = m₂ (Ioo c d) := by
    intro c d hc hcd hd
    set s : ℕ → Set ℝ := fun k => Ioo (c + (d - c) / (k + 3)) (d - (d - c) / (k + 3)) with hs
    have hδ : ∀ k : ℕ, 0 < (d - c) / ((k : ℝ) + 3) := fun k => div_pos (by linarith) (by positivity)
    have hδ2 : ∀ k : ℕ, 2 * ((d - c) / ((k : ℝ) + 3)) < d - c := fun k => by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith [k.cast_nonneg (α := ℝ)]
    have hmono : Monotone s := fun k l hkl => by
      have : (d - c) / ((l : ℝ) + 3) ≤ (d - c) / ((k : ℝ) + 3) :=
        div_le_div_of_nonneg_left (by linarith) (by positivity) (by exact_mod_cast (by omega : k + 3 ≤ l + 3))
      exact Ioo_subset_Ioo (by linarith) (by linarith)
    have hUn : (⋃ k, s k) = Ioo c d := by
      ext x
      simp only [mem_iUnion, hs, mem_Ioo]
      constructor
      · rintro ⟨k, h1, h2⟩; exact ⟨by linarith [hδ k], by linarith [hδ k]⟩
      · rintro ⟨h1, h2⟩
        obtain ⟨k, hk⟩ := exists_nat_gt ((d - c) / min (x - c) (d - x))
        have hmin : 0 < min (x - c) (d - x) := lt_min (by linarith) (by linarith)
        have hk' : (d - c) / ((k : ℝ) + 3) < min (x - c) (d - x) := by
          rw [div_lt_iff₀ (by positivity)]
          rw [div_lt_iff₀ hmin] at hk
          nlinarith [min_le_left (x - c) (d - x)]
        exact ⟨k, by linarith [min_le_left (x - c) (d - x)], by linarith [min_le_right (x - c) (d - x)]⟩
    have heqk : ∀ k, ν (s k) = m₂ (s k) := fun k =>
      (hm₂cd _ _ (by linarith [hδ k]) (by linarith [hδ2 k]) (by linarith [hδ k])).symm
    have h1 := tendsto_measure_iUnion_atTop (μ := ν) hmono
    have h2 := tendsto_measure_iUnion_atTop (μ := m₂) hmono
    rw [hUn] at h1 h2
    exact tendsto_nhds_unique h1 (h2.congr fun k => (heqk k).symm)
  have hdens_ind : dens = (Ioo 0 ε).indicator dens := by
    funext x; by_cases hx : x ∈ Ioo 0 ε
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, hdens]; simp [hr, hx]
  have hconc : ∀ S, MeasurableSet S → m₂ S = m₂ (S ∩ Ioo 0 ε) := fun S hS => by
    rw [hm₂, withDensity_apply _ hS, withDensity_apply _ (hS.inter measurableSet_Ioo), hdens_ind,
      lintegral_indicator measurableSet_Ioo, lintegral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo]
    congr 2
    ext x; simp only [mem_inter_iff]; tauto
  have heq : ν.restrict (Ioo 0 ε) = m₂ := by
    refine ext_of_generate_finite _ (BorelSpace.measurable_eq.trans borel_eq_generateFrom_Ioo_rat)
      isPiSystem_Ioo_rat ?_ ?_
    · intro S hS
      simp only [mem_iUnion, mem_singleton_iff] at hS
      obtain ⟨a, b, -, rfl⟩ := hS
      rw [Measure.restrict_apply measurableSet_Ioo, hconc _ measurableSet_Ioo, Ioo_inter_Ioo]
      by_cases hlt : (a : ℝ) ⊔ 0 < (b : ℝ) ⊓ ε
      · exact hL _ _ (le_max_right _ _) hlt (min_le_right _ _)
      · rw [Ioo_eq_empty hlt, measure_empty, measure_empty]
    · rw [Measure.restrict_apply_univ, hconc _ MeasurableSet.univ, univ_inter]
      exact hL 0 ε le_rfl hε le_rfl
  -- integrability
  have hrint : IntegrableOn r (Ioo 0 ε) := by
    refine ⟨hrm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall hr0)).2 ?_⟩
    have : m₂ (Ioo 0 ε) < ⊤ := by rw [← hL 0 ε le_rfl hε le_rfl]; exact measure_lt_top _ _
    rwa [hm₂, withDensity_apply _ measurableSet_Ioo] at this
  refine ⟨IntegrableOn.congr_fun (show IntegrableOn (fun x => C * ((r x : ℝ) : ℂ)) (Ioo 0 ε) volume from
      hrint.ofReal.const_mul C) (fun x hx => (hrJ x hx).symm) measurableSet_Ioo,
    fun φ hφ _ => ?_⟩
  have hcore : ∫ z, (Ioo 0 ε).indicator φ (f₀ z) ∂μ = ∫ x in Ioo 0 ε, φ x * r x := by
    calc ∫ z, (Ioo 0 ε).indicator φ (f₀ z) ∂μ = ∫ x, (Ioo 0 ε).indicator φ x ∂ν :=
          (integral_map hf₀.aemeasurable (hφ.indicator measurableSet_Ioo).aestronglyMeasurable).symm
      _ = ∫ x in Ioo 0 ε, φ x ∂ν := integral_indicator measurableSet_Ioo
      _ = ∫ x, φ x ∂m₂ := by rw [heq]
      _ = ∫ x, (dens x).toReal • φ x :=
          integral_withDensity_eq_integral_toReal_smul hrm.ennreal_ofReal
            (Eventually.of_forall fun x => ENNReal.ofReal_lt_top) φ
      _ = ∫ x in Ioo 0 ε, φ x * r x := by
          rw [← integral_indicator measurableSet_Ioo]
          congr 1; funext x
          by_cases hx : x ∈ Ioo 0 ε
          · rw [indicator_of_mem hx, hdens, ENNReal.toReal_ofReal (hr0 x), smul_eq_mul, mul_comm]
          · rw [indicator_of_notMem hx, hdens]; simp [hr, hx]
  rw [integral_complex_ofReal, hcore,
    setIntegral_congr_fun measurableSet_Ioo (g := fun x => C * ((φ x * r x : ℝ) : ℂ))
      fun x hx => by simp only; rw [hrJ x hx]; push_cast; ring,
    integral_const_mul, integral_complex_ofReal]

end SemialgMoments.ArithVar
