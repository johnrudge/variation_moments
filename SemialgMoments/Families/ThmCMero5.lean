module

public import SemialgMoments.Families.ThmCMero4
public import SemialgMoments.Families.ThmCDensC

/-!
# Theorem C, step 5: the tail is entire, and the density against complex test functions

* `differentiable_tail`: `w ↦ ∫ 1_{f₀ ≥ ε} f₀^w dμ` is entire, if `f₀` is bounded.
* `dens_complex`: the density relation of `DensHypC` for bounded measurable complex test
  functions.
-/

open MeasureTheory Set Filter Topology Asymptotics Complex

@[expose] public section
noncomputable section

namespace SemialgMoments.ThmCMero

variable {α : Type} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {f₀ : α → ℝ}

theorem norm_cpow_le_exp {u M : ℝ} (hu : 0 < u) (hM : |Real.log u| ≤ M) (w : ℂ) :
    ‖(u : ℂ) ^ w‖ ≤ Real.exp (M * ‖w‖) := by
  rw [norm_cpow_eq_rpow_re_of_pos hu, Real.rpow_def_of_pos hu]
  refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
  rw [abs_mul]
  exact mul_le_mul hM (abs_re_le_norm w) (abs_nonneg _) ((abs_nonneg _).trans hM)

theorem abs_log_le {ε₁ B₀ u : ℝ} (hε₁ : 0 < ε₁) (hu1 : ε₁ ≤ u) (hu2 : u ≤ B₀) :
    |Real.log u| ≤ |Real.log ε₁| + |Real.log B₀| := by
  have hu : 0 < u := hε₁.trans_le hu1
  have h1 := Real.log_le_log hε₁ hu1
  have h2 := Real.log_le_log hu hu2
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (Real.log ε₁), abs_nonneg (Real.log B₀)]
  · linarith [le_abs_self (Real.log B₀), abs_nonneg (Real.log ε₁)]

theorem measurable_cpow_const (w : ℂ) : Measurable fun u : ℝ => (u : ℂ) ^ w :=
  Complex.measurable_ofReal.pow_const w

/-- The tail function. -/
def tailF (μ : Measure α) (f₀ : α → ℝ) (ε₁ : ℝ) (w : ℂ) : ℂ :=
  ∫ x, (Ici ε₁).indicator (fun u : ℝ => (u : ℂ) ^ w) (f₀ x) ∂μ

theorem tail_bound {ε₁ B₀ : ℝ} (hε₁ : 0 < ε₁) (hb : ∀ x, |f₀ x| ≤ B₀) (w : ℂ) (x : α) :
    ‖(Ici ε₁).indicator (fun u : ℝ => (u : ℂ) ^ w) (f₀ x)‖ ≤
      Real.exp ((|Real.log ε₁| + |Real.log B₀|) * ‖w‖) := by
  by_cases hx : f₀ x ∈ Ici ε₁
  · rw [indicator_of_mem hx]
    exact norm_cpow_le_exp (hε₁.trans_le hx) (abs_log_le hε₁ hx ((le_abs_self _).trans (hb x))) w
  · rw [indicator_of_notMem hx, norm_zero]; exact (Real.exp_pos _).le

theorem integrable_tail (hf₀ : Measurable f₀) {ε₁ B₀ : ℝ} (hε₁ : 0 < ε₁)
    (hb : ∀ x, |f₀ x| ≤ B₀) (w : ℂ) :
    Integrable (fun x => (Ici ε₁).indicator (fun u : ℝ => (u : ℂ) ^ w) (f₀ x)) μ :=
  Integrable.of_bound ((((measurable_cpow_const w).indicator measurableSet_Ici).comp hf₀)
    |>.aestronglyMeasurable) _ (Eventually.of_forall (tail_bound hε₁ hb w))

/-- **The tail is entire.** -/
theorem differentiable_tail (hf₀ : Measurable f₀) {ε₁ B₀ : ℝ} (hε₁ : 0 < ε₁)
    (hb : ∀ x, |f₀ x| ≤ B₀) : Differentiable ℂ (tailF μ f₀ ε₁) := by
  intro w₀
  set M := |Real.log ε₁| + |Real.log B₀| with hM
  have hM0 : 0 ≤ M := add_nonneg (abs_nonneg _) (abs_nonneg _)
  set F' : ℂ → α → ℂ := fun w x =>
    (Ici ε₁).indicator (fun u : ℝ => (u : ℂ) ^ w * Complex.log u) (f₀ x) with hF'
  have hmeas' : ∀ w, AEStronglyMeasurable (F' w) μ := fun w =>
    ((((measurable_cpow_const w).mul (Complex.measurable_log.comp Complex.measurable_ofReal)).indicator
      measurableSet_Ici).comp hf₀).aestronglyMeasurable
  have hlog : ∀ u : ℝ, u ∈ Ici ε₁ → u ≤ B₀ → ‖Complex.log (u : ℂ)‖ ≤ M := fun u hu hu2 => by
    have hu0 : 0 < u := hε₁.trans_le hu
    rw [← Complex.ofReal_log hu0.le, Complex.norm_real, Real.norm_eq_abs]
    exact abs_log_le hε₁ hu hu2
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (x₀ := w₀)
    (F := fun w x => (Ici ε₁).indicator (fun u : ℝ => (u : ℂ) ^ w) (f₀ x)) (F' := F')
    (bound := fun _ => Real.exp (M * (‖w₀‖ + 1)) * M) (Metric.ball_mem_nhds w₀ one_pos)
    (Eventually.of_forall fun w => (integrable_tail hf₀ hε₁ hb w).aestronglyMeasurable)
    (integrable_tail hf₀ hε₁ hb w₀) (hmeas' w₀)
    (Eventually.of_forall fun x w hw => ?_) (integrable_const _)
    (Eventually.of_forall fun x w _ => ?_)
  · exact hd.2.differentiableAt
  · -- the bound
    by_cases hx : f₀ x ∈ Ici ε₁
    · simp only [hF', indicator_of_mem hx, norm_mul]
      have hx2 : f₀ x ≤ B₀ := (le_abs_self _).trans (hb x)
      refine mul_le_mul ((norm_cpow_le_exp (hε₁.trans_le hx)
        (abs_log_le hε₁ hx hx2) w).trans (Real.exp_le_exp.2 ?_)) (hlog _ hx hx2) (norm_nonneg _)
        (Real.exp_pos _).le
      refine mul_le_mul_of_nonneg_left ?_ hM0
      have := norm_sub_norm_le w w₀
      rw [Metric.mem_ball, dist_eq_norm] at hw
      linarith
    · simp only [hF', indicator_of_notMem hx, norm_zero]
      exact mul_nonneg (Real.exp_pos _).le hM0
  · -- the derivative
    by_cases hx : f₀ x ∈ Ici ε₁
    · simp only [hF', indicator_of_mem hx]
      have hne : ((f₀ x : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (hε₁.trans_le hx).ne'
      exact (hasStrictDerivAt_const_cpow (Or.inl hne)).hasDerivAt
    · simp only [hF', indicator_of_notMem hx]
      exact hasDerivAt_const _ _

theorem integrable_ofReal_bdd {g : α → ℝ} (hg : Measurable g) {B : ℝ} (hB : ∀ x, |g x| ≤ B) :
    Integrable (fun x => (g x : ℂ)) μ :=
  Integrable.of_bound (Complex.measurable_ofReal.comp hg).aestronglyMeasurable B
    (Eventually.of_forall fun x => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hB x)

/-- **The density relation for complex test functions.** -/
theorem dens_complex {ε : ℝ} {C : ℂ} {Pd : ℝ → ℂ} (hf₀ : Measurable f₀)
    (hPdi : IntegrableOn Pd (Ioo (0 : ℝ) ε))
    (hrel : ∀ φ : ℝ → ℝ, Measurable φ → (∃ B, ∀ x, |φ x| ≤ B) →
      C * ∫ x, (((Ioo (0 : ℝ) ε).indicator φ (f₀ x) : ℝ) : ℂ) ∂μ =
        ∫ r in Ioo (0 : ℝ) ε, (φ r : ℂ) * Pd r)
    {ψ : ℝ → ℂ} (hψ : Measurable ψ) {B : ℝ} (hB : ∀ x, ‖ψ x‖ ≤ B) :
    C * ∫ x, (Ioo (0 : ℝ) ε).indicator ψ (f₀ x) ∂μ = ∫ r in Ioo (0 : ℝ) ε, ψ r * Pd r := by
  set φ₁ : ℝ → ℝ := fun r => (ψ r).re
  set φ₂ : ℝ → ℝ := fun r => (ψ r).im
  have hm₁ : Measurable φ₁ := Complex.measurable_re.comp hψ
  have hm₂ : Measurable φ₂ := Complex.measurable_im.comp hψ
  have hb₁ : ∀ x, |φ₁ x| ≤ B := fun x => (abs_re_le_norm _).trans (hB x)
  have hb₂ : ∀ x, |φ₂ x| ≤ B := fun x => (abs_im_le_norm _).trans (hB x)
  have h1 := hrel φ₁ hm₁ ⟨B, hb₁⟩
  have h2 := hrel φ₂ hm₂ ⟨B, hb₂⟩
  have hind : ∀ (φ : ℝ → ℝ), Measurable φ → (∀ x, |φ x| ≤ B) →
      Integrable (fun x => (((Ioo (0 : ℝ) ε).indicator φ (f₀ x) : ℝ) : ℂ)) μ := fun φ hφ hb =>
    integrable_ofReal_bdd ((hφ.indicator measurableSet_Ioo).comp hf₀) fun x => by
      by_cases hx : f₀ x ∈ Ioo (0 : ℝ) ε
      · rw [indicator_of_mem hx]; exact hb _
      · rw [indicator_of_notMem hx, abs_zero]; exact (abs_nonneg _).trans (hb 0)
  have hpd : ∀ (φ : ℝ → ℝ), Measurable φ → (∀ x, |φ x| ≤ B) →
      IntegrableOn (fun r => (φ r : ℂ) * Pd r) (Ioo (0 : ℝ) ε) := fun φ hφ hb =>
    hPdi.bdd_mul (Complex.measurable_ofReal.comp hφ).aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hb x)
  have hL : (fun x => (Ioo (0 : ℝ) ε).indicator ψ (f₀ x)) = fun x =>
      (((Ioo (0 : ℝ) ε).indicator φ₁ (f₀ x) : ℝ) : ℂ) +
        I * (((Ioo (0 : ℝ) ε).indicator φ₂ (f₀ x) : ℝ) : ℂ) := by
    funext x
    by_cases hx : f₀ x ∈ Ioo (0 : ℝ) ε
    · simp only [indicator_of_mem hx, φ₁, φ₂]
      exact (Complex.re_add_im (ψ (f₀ x))).symm.trans (by ring)
    · simp [indicator_of_notMem hx]
  have hR : (fun r => ψ r * Pd r) = fun r => (φ₁ r : ℂ) * Pd r + I * ((φ₂ r : ℂ) * Pd r) := by
    funext r
    simp only [φ₁, φ₂]
    conv_lhs => rw [← Complex.re_add_im (ψ r)]
    ring
  rw [hL, hR, integral_add (hind φ₁ hm₁ hb₁) ((hind φ₂ hm₂ hb₂).const_mul I),
    integral_add (hpd φ₁ hm₁ hb₁) ((hpd φ₂ hm₂ hb₂).const_mul I), integral_const_mul,
    integral_const_mul, ← h1, ← h2]
  ring

end SemialgMoments.ThmCMero
