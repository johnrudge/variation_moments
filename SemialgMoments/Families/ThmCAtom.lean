module

public import SemialgMoments.Families.ThmCW
public import Mathlib.Analysis.Meromorphic.NormalForm

/-!
# Theorem C with an atom at `0`

`thmC_complex` assumes `f₀ > 0` a.e., so that `ν = (f₀)_*(g μ)` has no atom at `0`. Here the
general case `f₀ ≥ 0` is reduced to it: the moments `M_{m+1}` are those of `u ν`, which has no atom
at `0` and has a presentation of the same dimension, and `𝓜_ν(w) = 𝓜_{uν}(w-1)`.
The Mellin transform is `∫_{(0,c]} u^w dν(u) = ∫_{f₀ > 0} g f₀^w dμ`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Asymptotics Complex

namespace SemialgMoments.ThmCMero

variable {α : Type} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]

/-- The integrand of the Mellin transform on `{f₀ > 0}`. -/
def mInt (g : α → ℂ) (f₀ : α → ℝ) (w : ℂ) (x : α) : ℂ :=
  if 0 < f₀ x then g x * (f₀ x : ℂ) ^ w else 0

/-- The Mellin transform `∫_{f₀ > 0} g f₀^w dμ`. -/
def mI (g : α → ℂ) (f₀ : α → ℝ) (w : ℂ) : ℂ := ∫ x, mInt g f₀ w x ∂μ

section Lemmas

variable {μ} {g : α → ℂ} {f₀ : α → ℝ} (hf₀ : Measurable f₀) (hg : Measurable g) {B₀ Bg : ℝ}
  (hb : ∀ x, |f₀ x| ≤ B₀) (hgB : ∀ z, ‖g z‖ ≤ Bg)
include hf₀ hg in
theorem measurable_mInt (w : ℂ) : Measurable (mInt g f₀ w) :=
  Measurable.ite (measurableSet_lt measurable_const hf₀)
    (hg.mul ((Complex.measurable_ofReal.comp hf₀).pow_const w)) measurable_const

include hb hgB in
theorem norm_mInt_le {w : ℂ} (h0 : 0 ≤ w.re) {R : ℝ} (hR : w.re ≤ R) (x : α) :
    ‖mInt g f₀ w x‖ ≤ |Bg| * (max B₀ 1) ^ R := by
  unfold mInt
  split_ifs with hx
  · rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx]
    have h1 : f₀ x ^ w.re ≤ (max B₀ 1) ^ w.re :=
      Real.rpow_le_rpow hx.le (((le_abs_self _).trans (hb x)).trans (le_max_left _ _)) h0
    have h2 : (max B₀ 1) ^ w.re ≤ (max B₀ 1) ^ R :=
      Real.rpow_le_rpow_of_exponent_le (le_max_right _ _) hR
    have h3 : ‖g x‖ ≤ |Bg| := (hgB x).trans (le_abs_self _)
    exact mul_le_mul h3 (h1.trans h2) (by positivity) (abs_nonneg _)
  · rw [norm_zero]
    have : (0 : ℝ) < max B₀ 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    positivity

include hf₀ hg hb hgB in
theorem integrable_mInt {w : ℂ} (h0 : 0 ≤ w.re) : Integrable (mInt g f₀ w) μ :=
  (integrable_const (|Bg| * (max B₀ 1) ^ w.re)).mono'
    (measurable_mInt hf₀ hg w).aestronglyMeasurable
    (ae_of_all _ fun x => norm_mInt_le hb hgB h0 le_rfl x)

include hf₀ hg hb hgB in
theorem continuousWithinAt_mI {w₀ : ℂ} (h0 : 0 ≤ w₀.re) :
    ContinuousWithinAt (mI μ g f₀) {w | 0 ≤ w.re} w₀ := by
  set R := w₀.re + 1 with hR
  have hc : ContinuousOn (fun w => ∫ x, mInt g f₀ w x ∂μ) {w : ℂ | 0 ≤ w.re ∧ w.re ≤ R} := by
    refine continuousOn_of_dominated (bound := fun _ => |Bg| * (max B₀ 1) ^ R)
      (fun w _ => (measurable_mInt hf₀ hg w).aestronglyMeasurable)
      (fun w hw => ae_of_all _ fun x => norm_mInt_le hb hgB hw.1 hw.2 x) (integrable_const _)
      (ae_of_all _ fun x => ?_)
    unfold mInt
    split_ifs with hx
    · exact (continuous_const.mul (continuous_id.const_cpow
        (Or.inl (by exact_mod_cast hx.ne')))).continuousOn
    · exact continuousOn_const
  refine (hc w₀ ⟨h0, by linarith⟩).mono_of_mem_nhdsWithin ?_
  have hopen : {w : ℂ | w.re < R} ∈ 𝓝 w₀ :=
    (continuous_re.isOpen_preimage _ isOpen_Iio).mem_nhds (by simp [hR])
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hopen] with w hw1 hw2
  exact ⟨hw1, le_of_lt hw2⟩

include hf₀ hg hb hgB in
theorem differentiableAt_mI {w₀ : ℂ} (h0 : 0 < w₀.re) : DifferentiableAt ℂ (mI μ g f₀) w₀ := by
  set a := w₀.re / 2 with ha_def
  have ha : 0 < a := by rw [ha_def]; linarith
  set b := 2 * w₀.re + 1 with hb_def
  set B := max B₀ 1 with hBdef
  have hB1 : 1 ≤ B := le_max_right _ _
  have hlogB : 0 ≤ Real.log B := Real.log_nonneg hB1
  set K := |Bg| * (1 / a + B ^ b * Real.log B) with hK
  set F' : ℂ → α → ℂ := fun w x =>
    if 0 < f₀ x then g x * ((f₀ x : ℂ) ^ w * Complex.log (f₀ x)) else 0 with hF'
  have hre : ∀ w ∈ Metric.ball w₀ a, a < w.re ∧ w.re ≤ b := by
    intro w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have := abs_re_le_norm (w - w₀)
    rw [sub_re] at this
    constructor
    · have := neg_abs_le (w.re - w₀.re); rw [ha_def] at hw ⊢; linarith
    · have := le_abs_self (w.re - w₀.re); rw [ha_def] at hw; rw [hb_def]; linarith
  have hmeas' : Measurable (F' w₀) :=
    Measurable.ite (measurableSet_lt measurable_const hf₀)
      (hg.mul (((Complex.measurable_ofReal.comp hf₀).pow_const w₀).mul
        (Complex.measurable_log.comp (Complex.measurable_ofReal.comp hf₀)))) measurable_const
  have hbound : ∀ x, ∀ w ∈ Metric.ball w₀ a, ‖F' w x‖ ≤ K := by
    intro x w hw
    obtain ⟨hw1, hw2⟩ := hre w hw
    simp only [hF']
    split_ifs with hx
    · rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, ← Complex.ofReal_log hx.le,
        Complex.norm_real, Real.norm_eq_abs]
      have hg' : ‖g x‖ ≤ |Bg| := (hgB x).trans (le_abs_self _)
      have hfB : f₀ x ≤ B := ((le_abs_self _).trans (hb x)).trans (le_max_left _ _)
      have hin : f₀ x ^ w.re * |Real.log (f₀ x)| ≤ 1 / a + B ^ b * Real.log B := by
        rcases le_or_gt (f₀ x) 1 with h1 | h1
        · have e1 : f₀ x ^ w.re ≤ f₀ x ^ a := Real.rpow_le_rpow_of_exponent_ge hx h1 hw1.le
          have e2 := Real.abs_log_mul_self_rpow_lt (f₀ x) a hx h1 ha
          rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx a)] at e2
          have : 0 ≤ B ^ b * Real.log B := mul_nonneg (by positivity) hlogB
          calc f₀ x ^ w.re * |Real.log (f₀ x)| ≤ f₀ x ^ a * |Real.log (f₀ x)| :=
                mul_le_mul_of_nonneg_right e1 (abs_nonneg _)
            _ ≤ 1 / a := by linarith
            _ ≤ _ := by linarith
        · have e1 : f₀ x ^ w.re ≤ B ^ b :=
            (Real.rpow_le_rpow hx.le hfB (by linarith)).trans
              (Real.rpow_le_rpow_of_exponent_le hB1 hw2)
          have e2 : |Real.log (f₀ x)| ≤ Real.log B := by
            rw [abs_of_nonneg (Real.log_nonneg h1.le)]; exact Real.log_le_log hx hfB
          have : 0 ≤ 1 / a := by positivity
          calc f₀ x ^ w.re * |Real.log (f₀ x)| ≤ B ^ b * Real.log B :=
                mul_le_mul e1 e2 (abs_nonneg _) (by positivity)
            _ ≤ _ := by linarith
      calc ‖g x‖ * (f₀ x ^ w.re * |Real.log (f₀ x)|) ≤ |Bg| * (1 / a + B ^ b * Real.log B) :=
            mul_le_mul hg' hin (by positivity) (abs_nonneg _)
        _ = K := rfl
    · rw [norm_zero]
      have : 0 ≤ B ^ b * Real.log B := mul_nonneg (by positivity) hlogB
      have : 0 ≤ 1 / a := by positivity
      rw [hK]; positivity
  have hderiv : ∀ x, ∀ w ∈ Metric.ball w₀ a, HasDerivAt (fun w => mInt g f₀ w x) (F' w x) w := by
    intro x w _
    by_cases hx : 0 < f₀ x
    · have e : (fun w => mInt g f₀ w x) = fun w => g x * (f₀ x : ℂ) ^ w :=
        funext fun w => ite_eq_left hx
      rw [e]
      simp only [hF', ite_eq_left hx]
      have hne : ((f₀ x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
      exact (hasStrictDerivAt_const_cpow (Or.inl hne)).hasDerivAt.const_mul (g x)
    · have e : (fun w => mInt g f₀ w x) = fun _ => 0 := funext fun w => ite_eq_right hx
      rw [e]
      simp only [hF', ite_eq_right hx]
      exact hasDerivAt_const _ _
  have := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun w x => mInt g f₀ w x) (F' := F') (x₀ := w₀) (bound := fun _ => K)
    (Metric.ball_mem_nhds w₀ ha)
    (Eventually.of_forall fun w => (measurable_mInt hf₀ hg w).aestronglyMeasurable)
    (integrable_mInt hf₀ hg hb hgB h0.le) hmeas'.aestronglyMeasurable
    (ae_of_all _ fun x w hw => hbound x w hw) (integrable_const K)
    (ae_of_all _ fun x w hw => hderiv x w hw)
  exact this.2.differentiableAt

end Lemmas

/-- `u ν`: the pair with densities `f_i g_i`; its moments are `M_{m+1}`. -/
def pairMul (P : SemialgPair) : SemialgPair where
  r := P.r
  N := P.N
  f := P.f
  g := fun i x => P.f i x * P.g i x
  semialg_f := P.semialg_f
  semialg_g := fun i => by
    have h1 := semialgFun_iff.1 (P.semialg_f i)
    have h2 := semialgFun_iff.1 (P.semialg_g i)
    exact semialgFun_iff.2 (by sadef)
  integrable := fun i m => by
    have : (fun x => P.f i x ^ m * (P.f i x * P.g i x)) = fun x => P.f i x ^ (m + 1) * P.g i x := by
      funext x; ring
    rw [this]; exact P.integrable i (m + 1)

theorem pairMul_moment (P : SemialgPair) (m : ℕ) : (pairMul P).moment m = P.moment (m + 1) := by
  simp only [SemialgPair.moment, pairMul]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1; funext x; ring

/-- A direction into `{Re > 0, Im ≠ 0}` from `w`. -/
def dirOf (w : ℂ) : ℂ := if 0 ≤ w.im then 1 + I else 1 - I

theorem re_add_dirOf (w : ℂ) (t : ℝ) : (w + t * dirOf w).re = w.re + t := by
  unfold dirOf; split_ifs <;> simp

theorem im_add_dirOf_ne (w : ℂ) {t : ℝ} (ht : 0 < t) : (w + t * dirOf w).im ≠ 0 := by
  unfold dirOf; split_ifs with h <;> simp <;> intro h' <;> [linarith; linarith [not_le.1 h]]

theorem tendsto_add_dirOf (w : ℂ) :
    Tendsto (fun t : ℝ => w + t * dirOf w) (𝓝[>] 0) (𝓝 w) := by
  have : Tendsto (fun t : ℝ => w + t * dirOf w) (𝓝 0) (𝓝 (w + ((0 : ℝ) : ℂ) * dirOf w)) :=
    (continuous_const.add (continuous_ofReal.mul continuous_const)).tendsto 0
  simpa using this.mono_left nhdsWithin_le_nhds

/-- **Theorem C** for an arbitrary finite complex measure `ν = (f₀)_*(g μ)` on `[0, c]`, atoms at
`0` allowed (`f₀ ≥ 0`); the Mellin transform is `∫_{(0,c]} u^w dν = ∫_{f₀ > 0} g f₀^w dμ`. -/
theorem thmC_atom {n : ℕ} (P : SemialgPair) (hN : ∀ i, P.N i ≤ n) {α : Type}
    [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ] {f₀ : α → ℝ} (hf₀ : Measurable f₀)
    (hnn : ∀ᵐ x ∂μ, 0 ≤ f₀ x) {B₀ : ℝ} (hb : ∀ x, |f₀ x| ≤ B₀) {g : α → ℂ}
    (hg : Measurable g) {Bg : ℝ} (hgB : ∀ z, ‖g z‖ ≤ Bg)
    (hmom : ∀ m, P.moment m = ∫ x, g x * (f₀ x : ℂ) ^ m ∂μ) :
    ∃ (e : ℕ) (F : ℂ → ℂ), 0 < e ∧
      (∀ w : ℂ, 0 ≤ w.re → F w = ∫ x in {x | 0 < f₀ x}, g x * (f₀ x : ℂ) ^ w ∂μ) ∧
      (∀ w : ℂ, (∀ m : ℕ, 0 < m → w ≠ -((m : ℂ) / (e : ℂ))) → AnalyticAt ℂ F w) ∧
      MeromorphicOn F univ ∧
      ∀ w₀ : ℂ, ∃ (Jo : ℕ) (A : ℕ → ℂ) (G : ℂ → ℂ), AnalyticAt ℂ G w₀ ∧
        (∀ h, A h ∈ saSpan (n - h)) ∧ (∀ h, n < h → A h = 0) ∧
        ∀ᶠ w in 𝓝 w₀, F w = (∑ j ∈ Finset.range Jo, A (j + 1) / (w - w₀) ^ (j + 1)) + G w := by
  classical
  -- the measure `u ν`
  set f₁ : α → ℝ := fun x => if 0 < f₀ x then f₀ x else 1 with hf₁def
  set g₁ : α → ℂ := fun x => if 0 < f₀ x then g x * (f₀ x : ℂ) else 0 with hg₁def
  have hS : MeasurableSet {x | 0 < f₀ x} := measurableSet_lt measurable_const hf₀
  have hf₁ : Measurable f₁ := Measurable.ite hS hf₀ measurable_const
  have hg₁ : Measurable g₁ := Measurable.ite hS (hg.mul (Complex.measurable_ofReal.comp hf₀))
    measurable_const
  have hpos₁ : ∀ᵐ x ∂μ, 0 < f₁ x := ae_of_all _ fun x => by
    simp only [hf₁def]; split_ifs with h; exacts [h, one_pos]
  have hb₁ : ∀ x, |f₁ x| ≤ max B₀ 1 := fun x => by
    simp only [hf₁def]; split_ifs
    · exact (hb x).trans (le_max_left _ _)
    · rw [abs_one]; exact le_max_right _ _
  have hgB₁ : ∀ z, ‖g₁ z‖ ≤ |Bg| * |B₀| := fun z => by
    simp only [hg₁def]; split_ifs
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul ((hgB z).trans (le_abs_self _)) ((hb z).trans (le_abs_self _))
        (abs_nonneg _) (abs_nonneg _)
    · rw [norm_zero]; positivity
  have hmom₁ : ∀ m, (pairMul P).moment m = ∫ x, g₁ x * (f₁ x : ℂ) ^ m ∂μ := by
    intro m
    rw [pairMul_moment, hmom]
    refine integral_congr_ae ?_
    filter_upwards [hnn] with x hx
    simp only [hf₁def, hg₁def]
    split_ifs with h
    · ring
    · have : f₀ x = 0 := le_antisymm (not_lt.1 h) hx
      simp [this]
  obtain ⟨e, F', he, hF'int, hF'an, hF'mero, hF'laur⟩ :=
    thmC_complex (pairMul P) hN μ hf₁ hpos₁ hb₁ hg₁ hgB₁ hmom₁
  -- `F'(u) = 𝓜(u + 1)`
  have hrel : ∀ u : ℂ, 0 ≤ u.re → F' u = mI μ g f₀ (u + 1) := by
    intro u hu
    rw [hF'int u hu, mI]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [hf₁def, hg₁def, mInt]
    split_ifs with h
    · have hne : ((f₀ x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h.ne'
      rw [cpow_add _ _ hne, cpow_one]; ring
    · simp
  set H : ℂ → ℂ := fun w => F' (w - 1) with hHdef
  have hsub1 : ∀ w : ℂ, AnalyticAt ℂ (fun z : ℂ => z - 1) w := fun w => by fun_prop
  have hreal : ∀ x : ℝ, ((x : ℂ)).re = x := fun x => ofReal_re x
  have hnegre : ∀ m : ℕ, 0 < m → (-((m : ℂ) / (e : ℂ))).re < 0 := by
    intro m hm
    have : -((m : ℂ) / (e : ℂ)) = ((-((m : ℝ) / e) : ℝ) : ℂ) := by push_cast; ring
    rw [this, hreal]
    have : (0 : ℝ) < m := by exact_mod_cast hm
    have : (0 : ℝ) < e := by exact_mod_cast he
    have : 0 < (m : ℝ) / e := by positivity
    linarith
  have hIan : ∀ w : ℂ, 0 < w.re → AnalyticAt ℂ (mI μ g f₀) w := by
    intro w hw
    have hopen : IsOpen {z : ℂ | 0 < z.re} := continuous_re.isOpen_preimage _ isOpen_Ioi
    exact DifferentiableOn.analyticAt (fun z hz => (differentiableAt_mI hf₀ hg hb hgB hz)
      |>.differentiableWithinAt) (hopen.mem_nhds hw)
  have hHan_nonreal : ∀ w : ℂ, w.im ≠ 0 → AnalyticAt ℂ H w := by
    intro w hw
    refine (hF'an (w - 1) fun m _ h => hw ?_).comp (x := w) (hsub1 w)
    have := congrArg Complex.im h
    simp only [sub_im, one_im, sub_zero] at this
    rw [this]; simp [Complex.div_im]
  -- `H = 𝓜` on `{Re > 0, Im ≠ 0}`
  have hE1 : ∀ w : ℂ, 0 < w.re → w.im ≠ 0 → H w = mI μ g f₀ w := by
    have key : ∀ s : ℝ, s ≠ 0 → EqOn H (mI μ g f₀) {z : ℂ | 0 < z.re ∧ 0 < s * z.im} := by
      intro s hs
      set U := {z : ℂ | 0 < z.re ∧ 0 < s * z.im}
      have hUo : IsOpen U := (continuous_re.isOpen_preimage _ isOpen_Ioi).inter
        ((continuous_const.mul continuous_im).isOpen_preimage _ isOpen_Ioi)
      have hUc : Convex ℝ U := by
        refine (convex_halfSpace_re_gt 0).inter ?_
        intro x hx y hy a b ha hb hab
        have hx' : 0 < s * x.im := hx
        have hy' : 0 < s * y.im := hy
        show 0 < s * (a • x + b • y).im
        rw [add_im, Complex.smul_im, Complex.smul_im, smul_eq_mul, smul_eq_mul]
        rcases ha.eq_or_lt with rfl | ha'
        · rw [zero_add] at hab; subst hab; nlinarith
        · nlinarith [mul_pos ha' hx', mul_nonneg hb hy'.le]
      set z₀ : ℂ := 2 + (s : ℂ) * I
      have hz₀ : z₀ ∈ U := by
        show 0 < z₀.re ∧ 0 < s * z₀.im
        simp only [z₀, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]
        exact ⟨by norm_num, by have := mul_self_pos.2 hs; simpa using this⟩
      refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
        (fun z hz => hHan_nonreal z (fun h => by simp [U, h] at hz))
        (fun z hz => hIan z hz.1) hUc.isPreconnected hz₀ ?_
      have hopen : {z : ℂ | 1 < z.re} ∈ 𝓝 z₀ :=
        (continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by norm_num [z₀])
      filter_upwards [hopen] with z hz
      show F' (z - 1) = _
      have hz' : 1 < z.re := hz
      rw [hrel (z - 1) (by rw [sub_re, one_re]; linarith), sub_add_cancel]
    intro w hw him
    rcases lt_or_gt_of_ne him with h | h
    · exact key (-1) (by norm_num) ⟨hw, by linarith⟩
    · exact key 1 one_ne_zero ⟨hw, by linarith⟩
  -- the continuation
  set F : ℂ → ℂ := fun w => if 0 ≤ w.re then mI μ g f₀ w else H w with hFdef
  have hbdd : ∀ w : ℂ, 0 ≤ w.re → w.re ≤ 1 →
      ‖mI μ g f₀ w‖ ≤ |Bg| * (max B₀ 1) ^ (1 : ℝ) * μ.real univ := fun w h0 h1 =>
    norm_integral_le_of_norm_le_const (ae_of_all _ fun x => norm_mInt_le hb hgB h0 h1 x)
  -- on the imaginary axis
  have hA : ∀ w₀ : ℂ, w₀.re = 0 → AnalyticAt ℂ F w₀ := by
    intro w₀ hw₀
    have hm : MeromorphicAt H w₀ :=
      (hF'mero (w₀ - 1) trivial).comp_analyticAt (x := w₀) (hsub1 w₀)
    have hord : 0 ≤ meromorphicOrderAt H w₀ := by
      by_contra hlt
      have ht := tendsto_cobounded_of_meromorphicOrderAt_neg (not_le.1 hlt)
      have hpath : Tendsto (fun t : ℝ => w₀ + t * dirOf w₀) (𝓝[>] 0) (𝓝[≠] w₀) := by
        refine tendsto_nhdsWithin_iff.2 ⟨tendsto_add_dirOf w₀, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        intro h
        have := congrArg Complex.re h
        rw [re_add_dirOf] at this; linarith
      have h1 := (tendsto_norm_cobounded_atTop.comp (ht.comp hpath)).eventually
        (eventually_gt_atTop (|Bg| * (max B₀ 1) ^ (1 : ℝ) * μ.real univ))
      have h2 : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 := by
        filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht; exact ht.2
      obtain ⟨t, ht1, ht2, ht3⟩ := (h1.and (h2.and self_mem_nhdsWithin)).exists
      have hre : (w₀ + t * dirOf w₀).re = t := by rw [re_add_dirOf, hw₀, zero_add]
      simp only [Function.comp_apply] at ht1
      rw [hE1 _ (by rw [hre]; exact ht3) (im_add_dirOf_ne w₀ ht3)] at ht1
      have := hbdd _ (by rw [hre]; exact ht3.le) (by rw [hre]; exact ht2.le)
      linarith
    set h := toMeromorphicNFAt H w₀
    have hh : AnalyticAt ℂ h w₀ := hm.meromorphicOrderAt_nonneg_iff_analyticAt_toMeromorphicNFAt.1 hord
    have hHh : H =ᶠ[𝓝[≠] w₀] h := hm.eq_nhdsNE_toMeromorphicNFAt
    refine hh.congr ?_
    -- `h = F` near `w₀`
    have hV : ∀ᶠ y in 𝓝 w₀, ∀ᶠ x in 𝓝 y, x ≠ w₀ → H x = h x :=
      (eventually_nhdsWithin_iff.1 hHh).eventually_nhds
    filter_upwards [hV, hh.eventually_analyticAt] with w hwV hwan
    simp only [hFdef]
    split_ifs with hre
    · -- approach from `{Re > 0, Im ≠ 0}`
      have hl1 : Tendsto (fun t : ℝ => mI μ g f₀ (w + t * dirOf w)) (𝓝[>] 0) (𝓝 (mI μ g f₀ w)) := by
        refine (continuousWithinAt_mI hf₀ hg hb hgB hre).tendsto.comp
          (tendsto_nhdsWithin_iff.2 ⟨tendsto_add_dirOf w, ?_⟩)
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        show 0 ≤ (w + t * dirOf w).re
        rw [re_add_dirOf]; linarith
      have hl2 : Tendsto (fun t : ℝ => h (w + t * dirOf w)) (𝓝[>] 0) (𝓝 (h w)) :=
        hwan.continuousAt.tendsto.comp (tendsto_add_dirOf w)
      refine tendsto_nhds_unique hl2 (hl1.congr' ?_)
      filter_upwards [(tendsto_add_dirOf w).eventually hwV, self_mem_nhdsWithin] with t h1 (ht : 0 < t)
      have hre' : 0 < (w + t * dirOf w).re := by rw [re_add_dirOf]; linarith
      rw [← hE1 _ hre' (im_add_dirOf_ne w ht)]
      exact h1 (fun h' => by rw [h', hw₀] at hre'; exact lt_irrefl _ hre')
    · refine (hwV.self_of_nhds fun h' => ?_).symm
      rw [h', hw₀] at hre; exact hre le_rfl
  have hFan : ∀ w : ℂ, (∀ m : ℕ, 0 < m → w ≠ -((m : ℂ) / (e : ℂ))) → AnalyticAt ℂ F w := by
    intro w hw
    rcases lt_trichotomy w.re 0 with hlt | heq | hgt
    · have hopen : {z : ℂ | z.re < 0} ∈ 𝓝 w :=
        (continuous_re.isOpen_preimage _ isOpen_Iio).mem_nhds hlt
      have hHw : AnalyticAt ℂ H w := by
        refine (hF'an (w - 1) fun m hm h => ?_).comp (x := w) (hsub1 w)
        have hw' : w = ((e : ℂ) - m) / e := by
          have he' : (e : ℂ) ≠ 0 := by exact_mod_cast he.ne'
          rw [eq_div_iff he']; rw [sub_eq_iff_eq_add] at h; rw [h]; field_simp; ring
        have hme : e < m := by
          have e1 : ((e : ℂ) - m) / e = ((((e : ℝ) - m) / e : ℝ) : ℂ) := by push_cast; ring
          rw [hw', e1, hreal] at hlt
          have he' : (0 : ℝ) < e := by exact_mod_cast he
          by_contra hc
          have : (m : ℝ) ≤ e := by exact_mod_cast not_lt.1 hc
          have : 0 ≤ ((e : ℝ) - m) / e := div_nonneg (by linarith) he'.le
          linarith
        refine hw (m - e) (by omega) ?_
        rw [hw']; push_cast [Nat.cast_sub hme.le]
        have he' : (e : ℂ) ≠ 0 := by exact_mod_cast he.ne'
        field_simp; ring
      refine hHw.congr ?_
      filter_upwards [hopen] with z hz
      simp only [hFdef, ite_eq_right (not_le.2 (show z.re < 0 from hz))]
    · exact hA w heq
    · have hopen : {z : ℂ | 0 < z.re} ∈ 𝓝 w :=
        (continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds hgt
      refine (hIan w hgt).congr ?_
      filter_upwards [hopen] with z hz
      simp only [hFdef, ite_eq_left (le_of_lt (show 0 < z.re from hz))]
  refine ⟨e, F, he, fun w hw => ?_, hFan, fun w _ => ?_, fun w₀ => ?_⟩
  · simp only [hFdef, ite_eq_left hw, mI]
    rw [← integral_indicator hS]
    congr 1
  · rcases lt_or_ge w.re 0 with hlt | hge
    · have hopen : {z : ℂ | z.re < 0} ∈ 𝓝 w :=
        (continuous_re.isOpen_preimage _ isOpen_Iio).mem_nhds hlt
      refine ((hF'mero (w - 1) trivial).comp_analyticAt (x := w) (hsub1 w)).congr ?_
      filter_upwards [nhdsWithin_le_nhds hopen] with z hz
      simp only [hFdef, ite_eq_right (not_le.2 (show z.re < 0 from hz))]; rfl
    · rcases hge.eq_or_lt with h | h
      · exact (hA w h.symm).meromorphicAt
      · exact (hFan w fun m hm h' => by
          have := hnegre m hm; rw [← h'] at this; linarith).meromorphicAt
  · rcases lt_or_ge w₀.re 0 with hlt | hge
    · obtain ⟨Jo, A, G, hG, hA1, hA2, hev⟩ := hF'laur (w₀ - 1)
      refine ⟨Jo, A, fun w => G (w - 1), hG.comp (x := w₀) (hsub1 w₀), hA1, hA2, ?_⟩
      have hopen : {z : ℂ | z.re < 0} ∈ 𝓝 w₀ :=
        (continuous_re.isOpen_preimage _ isOpen_Iio).mem_nhds hlt
      have hev' := ((continuous_sub_right (1 : ℂ)).tendsto w₀).eventually hev
      filter_upwards [hopen, hev'] with w hw hw'
      simp only [hFdef, ite_eq_right (not_le.2 (show w.re < 0 from hw)), hHdef]
      rw [hw']
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 2; ring
    · have hanF : AnalyticAt ℂ F w₀ := by
        rcases hge.eq_or_lt with h | h
        · exact hA w₀ h.symm
        · exact hFan w₀ fun m hm h' => by
            have := hnegre m hm; rw [← h'] at this; linarith
      refine ⟨0, fun _ => 0, F, hanF, fun _ => Submodule.zero_mem _, fun _ _ => rfl, ?_⟩
      filter_upwards with w
      simp


end SemialgMoments.ThmCMero

end
