module

public import SemialgMoments.Families.ThmCMero6
public import SemialgMoments.Families.StieltjesW

/-!
# Theorem C for an arbitrary finite complex measure

`thmC_complex`: the statement of Theorem C for `ν = (f₀)_*(g μ)`, with `μ` a finite measure, `g` a
bounded measurable complex weight and `f₀ > 0` a.e. bounded. Every finite complex Borel measure on
`(0, c]` has this form (polar decomposition `dν = g d|ν|`, `|g| = 1`), so this is the manuscript's
generality. The moments are `M_m = ∫ g f₀^m dμ`, and the Mellin transform is `∫ g f₀^w dμ`.

The proof is that of `thmC_mero`, with `raysAbs` for the Cauchy transform `cTw` and the weighted
Stieltjes lemmas (`stieltjes_zeroW`, `integrableOn_jumpW`) in place of `densHypC_all`.
-/

open MeasureTheory Set Filter Topology Asymptotics Complex
open SemialgMoments.ArithVar

@[expose] public section
noncomputable section

namespace SemialgMoments.ThmCMero

variable {α : Type} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {f₀ : α → ℝ}

/-- The weighted tail function. -/
def tailFw (μ : Measure α) (g : α → ℂ) (f₀ : α → ℝ) (ε₁ : ℝ) (w : ℂ) : ℂ :=
  ∫ x, g x * (Ici ε₁).indicator (fun u : ℝ => (u : ℂ) ^ w) (f₀ x) ∂μ

theorem integrable_tailW {g : α → ℂ} (hg : Measurable g) {Bg : ℝ} (hgB : ∀ z, ‖g z‖ ≤ Bg)
    (hf₀ : Measurable f₀) {ε₁ B₀ : ℝ} (hε₁ : 0 < ε₁) (hb : ∀ x, |f₀ x| ≤ B₀) (w : ℂ) :
    Integrable (fun x => g x * (Ici ε₁).indicator (fun u : ℝ => (u : ℂ) ^ w) (f₀ x)) μ :=
  Integrable.of_bound (hg.mul (((measurable_cpow_const w).indicator measurableSet_Ici).comp hf₀)
    |>.aestronglyMeasurable) (Bg * Real.exp ((|Real.log ε₁| + |Real.log B₀|) * ‖w‖))
    (Eventually.of_forall fun x => by
      rw [norm_mul]
      exact mul_le_mul (hgB x) (tail_bound hε₁ hb w x) (norm_nonneg _)
        ((norm_nonneg _).trans (hgB x)))

/-- **The weighted tail is entire.** -/
theorem differentiable_tailW {g : α → ℂ} (hg : Measurable g) {Bg : ℝ} (hgB : ∀ z, ‖g z‖ ≤ Bg)
    (hBg0 : 0 ≤ Bg) (hf₀ : Measurable f₀) {ε₁ B₀ : ℝ} (hε₁ : 0 < ε₁)
    (hb : ∀ x, |f₀ x| ≤ B₀) : Differentiable ℂ (tailFw μ g f₀ ε₁) := by
  intro w₀
  set M := |Real.log ε₁| + |Real.log B₀| with hM
  have hM0 : 0 ≤ M := add_nonneg (abs_nonneg _) (abs_nonneg _)
  set F' : ℂ → α → ℂ := fun w x =>
    g x * (Ici ε₁).indicator (fun u : ℝ => (u : ℂ) ^ w * Complex.log u) (f₀ x) with hF'
  have hmeas' : ∀ w, AEStronglyMeasurable (F' w) μ := fun w =>
    (hg.mul ((((measurable_cpow_const w).mul (Complex.measurable_log.comp
      Complex.measurable_ofReal)).indicator measurableSet_Ici).comp hf₀)).aestronglyMeasurable
  have hlog : ∀ u : ℝ, u ∈ Ici ε₁ → u ≤ B₀ → ‖Complex.log (u : ℂ)‖ ≤ M := fun u hu hu2 => by
    have hu0 : 0 < u := hε₁.trans_le hu
    rw [← Complex.ofReal_log hu0.le, Complex.norm_real, Real.norm_eq_abs]
    exact abs_log_le hε₁ hu hu2
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (x₀ := w₀)
    (F := fun w x => g x * (Ici ε₁).indicator (fun u : ℝ => (u : ℂ) ^ w) (f₀ x)) (F' := F')
    (bound := fun _ => Bg * (Real.exp (M * (‖w₀‖ + 1)) * M)) (Metric.ball_mem_nhds w₀ one_pos)
    (Eventually.of_forall fun w => (integrable_tailW hg hgB hf₀ hε₁ hb w).aestronglyMeasurable)
    (integrable_tailW hg hgB hf₀ hε₁ hb w₀) (hmeas' w₀)
    (Eventually.of_forall fun x w hw => ?_) (integrable_const _)
    (Eventually.of_forall fun x w _ => ?_)
  · exact hd.2.differentiableAt
  · simp only [hF', norm_mul]
    refine mul_le_mul (hgB x) ?_ (norm_nonneg _) hBg0
    by_cases hx : f₀ x ∈ Ici ε₁
    · simp only [indicator_of_mem hx, norm_mul]
      have hx2 : f₀ x ≤ B₀ := (le_abs_self _).trans (hb x)
      refine mul_le_mul ((norm_cpow_le_exp (hε₁.trans_le hx)
        (abs_log_le hε₁ hx hx2) w).trans (Real.exp_le_exp.2 ?_)) (hlog _ hx hx2) (norm_nonneg _)
        (Real.exp_pos _).le
      refine mul_le_mul_of_nonneg_left ?_ hM0
      have := norm_sub_norm_le w w₀
      rw [Metric.mem_ball, dist_eq_norm] at hw
      linarith
    · simp only [indicator_of_notMem hx, norm_zero]
      exact mul_nonneg (Real.exp_pos _).le hM0
  · by_cases hx : f₀ x ∈ Ici ε₁
    · simp only [hF', indicator_of_mem hx]
      have hne : ((f₀ x : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (hε₁.trans_le hx).ne'
      exact (hasStrictDerivAt_const_cpow (Or.inl hne)).hasDerivAt.const_mul (g x)
    · simp only [hF', indicator_of_notMem hx, mul_zero]
      exact hasDerivAt_const _ _

/-- **Theorem C for an arbitrary finite complex measure `(f₀)_*(g μ)`.** -/
theorem thmC_complex {n : ℕ} (P : SemialgPair) (hN : ∀ i, P.N i ≤ n) {α : Type}
    [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ] {f₀ : α → ℝ} (hf₀ : Measurable f₀)
    (hpos : ∀ᵐ x ∂μ, 0 < f₀ x) {B₀ : ℝ} (hb : ∀ x, |f₀ x| ≤ B₀) {g : α → ℂ}
    (hg : Measurable g) {Bg : ℝ} (hgB : ∀ z, ‖g z‖ ≤ Bg)
    (hmom : ∀ m, P.moment m = ∫ x, g x * (f₀ x : ℂ) ^ m ∂μ) :
    ∃ (e : ℕ) (F : ℂ → ℂ), 0 < e ∧
      (∀ w : ℂ, 0 ≤ w.re → F w = ∫ x, g x * (f₀ x : ℂ) ^ w ∂μ) ∧
      (∀ w : ℂ, (∀ m : ℕ, 0 < m → w ≠ -((m : ℂ) / (e : ℂ))) → AnalyticAt ℂ F w) ∧
      MeromorphicOn F univ ∧
      ∀ w₀ : ℂ, ∃ (Jo : ℕ) (A : ℕ → ℂ) (G : ℂ → ℂ), AnalyticAt ℂ G w₀ ∧
        (∀ h, A h ∈ saSpan (n - h)) ∧ (∀ h, n < h → A h = 0) ∧
        ∀ᶠ w in 𝓝 w₀, F w = (∑ j ∈ Finset.range Jo, A (j + 1) / (w - w₀) ^ (j + 1)) + G w := by
  set Bg' := max Bg 0 with hBg'
  have hgB' : ∀ z, ‖g z‖ ≤ Bg' := fun z => (hgB z).trans (le_max_left _ _)
  have hBg0 : 0 ≤ Bg' := le_max_right _ _
  set ρ0 : ℝ := (|B₀| + 1)⁻¹ with hρ0
  have hρ0p : 0 < ρ0 := by positivity
  obtain ⟨ε, hε, U, Hp, Hm, hU, hεU, hHp, hHm, hp, hm, hn0, hq⟩ :=
    VarN.raysAbs n P hN (cTw μ g f₀) (fun s hs => analyticAt_cTw hg hgB hf₀ hs) hρ0p
      (fun t ht hti => by
        have ht0 : t ≠ 0 := fun h => by rw [h, Complex.zero_im] at hti; exact hti rfl
        refine seriesSum_eq_cTw hg hgB hf₀ hb hmom ?_ ht0
        have hpos' : (0 : ℝ) < |B₀| + 1 := by positivity
        have h1 : ‖t‖ * (|B₀| + 1) < 1 := by
          have := mul_lt_mul_of_pos_right ht hpos'
          rwa [hρ0, inv_mul_cancel₀ hpos'.ne'] at this
        nlinarith [norm_nonneg t, le_abs_self B₀])
  set Pd := jumpDens Hp Hm with hPddef
  have hPc : ContinuousOn Pd (Ioo 0 ε) := continuousOn_jumpDens hεU hHp hHm
  have h0 : n = 0 → ∀ r ∈ Ioo (0 : ℝ) ε, Pd r = 0 := fun h r hr => by
    simp only [hPddef, jumpDens, hn0 h r hr, sub_self, zero_div]
  -- the expansion of the density and its coefficients
  have hexp : ∃ (e : ℕ) (k₀ : ℤ) (J : ℕ) (c : ℤ → ℕ → ℂ), PLExp' Pd e k₀ J c ∧
      ∀ k, k₀ ≤ k → ∀ j ≤ J, c k j ∈ saSpan (n - (j + 1)) ∧ (n < j + 1 → c k j = 0) := by
    rcases n with _ | q
    · refine ⟨1, 0, 0, fun _ _ => 0, ⟨one_pos, fun K => ?_⟩,
        fun k _ j _ => ⟨zero_mem _, fun _ => rfl⟩⟩
      refine (isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
      filter_upwards [Ioo_mem_nhdsGT hε] with r hr
      simp [plPartial, h0 rfl r hr]
    · obtain ⟨K, hK⟩ := hq q rfl
      obtain ⟨e, k₀, J, gg, hgg⟩ :=
        expHypC_of_coreG (coreG_of_coreM (coreM_holds (q + 1))) K Pd hK ⟨ε, hε, hPc⟩
      refine ⟨e, k₀, J, convCoeff gg k₀, hgg.plExp', fun k hk j hj => ?_⟩
      have := prop_moving hK (massHyp q K Pd hK) hgg.plExp' k hk j hj
      rw [show q + 1 - (j + 1) = q - j by omega]
      exact ⟨this.1, fun h => this.2 (by omega)⟩
  obtain ⟨e, k₀, J, c, hP, hc⟩ := hexp
  set ε₁ := min (ε / 2) 1 with hε₁def
  have hε₁ : 0 < ε₁ := lt_min (by linarith) one_pos
  have hε₁1 : ε₁ ≤ 1 := min_le_right _ _
  have hε₁ε : ε₁ < ε := (min_le_left _ _).trans_lt (by linarith)
  have hPdi : IntegrableOn Pd (Ioo 0 ε₁) :=
    integrableOn_jumpW hg hgB' hf₀ hU hεU hHp hHm hp hm hBg0 hε₁ hε₁ε
  have hPi : IntegrableOn Pd (Ioc 0 ε₁) := (integrableOn_Ioc_iff_integrableOn_Ioo).2 hPdi
  obtain ⟨Fm, hFm1, hFm2, hFm3⟩ := mellin_mero hε₁ hε₁1 hPi hP
  have he : (e : ℂ) ≠ 0 := by exact_mod_cast hP.pos.ne'
  have hT := differentiable_tailW (μ := μ) hg hgB' hBg0 hf₀ hε₁ hb
  set F : ℂ → ℂ := fun w => Fm (w + 1) + tailFw μ g f₀ ε₁ w with hFdef
  have hanF : ∀ w, (∀ k : ℤ, k₀ ≤ k → -(e : ℤ) < k → (w + 1) + (k : ℂ) / (e : ℂ) ≠ 0) →
      AnalyticAt ℂ F w := fun w hw => by
    have h1 : AnalyticAt ℂ (fun w => Fm (w + 1)) w :=
      (hFm2 (w + 1) hw).comp (f := fun z => z + 1) (analyticAt_id.add analyticAt_const)
    exact h1.add (hT.analyticAt w)
  -- agreement with the Mellin transform
  have hagree : ∀ w : ℂ, 0 ≤ w.re → F w = ∫ x, g x * (f₀ x : ℂ) ^ w ∂μ := by
    intro w hw
    have hs : 1 ≤ (w + 1).re := by simp; linarith
    set ψ0 : ℝ → ℂ := fun r => (r : ℂ) ^ w with hψ0
    have hψ0c : ContinuousOn ψ0 (Ioi 0) := fun x hx =>
      (continuousAt_ofReal_cpow_const x w (Or.inr (ne_of_gt hx))).continuousWithinAt
    have hψ0b : ∀ x ∈ Ioo 0 ε₁, ‖ψ0 x‖ ≤ 1 := fun x hx => by
      simp only [hψ0]
      rw [norm_cpow_eq_rpow_re_of_pos hx.1]
      exact Real.rpow_le_one hx.1.le (hx.2.le.trans hε₁1) hw
    have hd := stieltjes_zeroW hg hgB' hf₀ hU hεU hHp hHm hp hm hBg0 hε₁ hε₁ε hψ0c hψ0b
    have hM : mellin ((Ioc 0 ε₁).indicator Pd) (w + 1) = ∫ r in Ioo 0 ε₁, ψ0 r * Pd r := by
      unfold mellin
      rw [show (fun t : ℝ => (t : ℂ) ^ (w + 1 - 1) • (Ioc 0 ε₁).indicator Pd t) =
          (Ioc 0 ε₁).indicator (fun t => ψ0 t * Pd t) by
        funext t; by_cases ht : t ∈ Ioc 0 ε₁ <;> simp [ht, hψ0]]
      rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.2 Ioc_subset_Ioi_self,
        integral_Ioc_eq_integral_Ioo]
    have hint1 : Integrable (fun x => g x * (Ioo 0 ε₁).indicator ψ0 (f₀ x)) μ := by
      refine Integrable.of_bound (hg.mul (((measurable_cpow_const w).indicator
        measurableSet_Ioo).comp hf₀)).aestronglyMeasurable Bg' (Eventually.of_forall fun x => ?_)
      rw [norm_mul]
      have hi : ‖(Ioo 0 ε₁).indicator ψ0 (f₀ x)‖ ≤ 1 := by
        by_cases hx : f₀ x ∈ Ioo 0 ε₁
        · rw [indicator_of_mem hx]; exact hψ0b _ hx
        · rw [indicator_of_notMem hx, norm_zero]; exact zero_le_one
      calc ‖g x‖ * ‖(Ioo 0 ε₁).indicator ψ0 (f₀ x)‖ ≤ Bg' * 1 :=
            mul_le_mul (hgB' x) hi (norm_nonneg _) hBg0
        _ = Bg' := mul_one _
    have hsplit : ∫ x, g x * (f₀ x : ℂ) ^ w ∂μ =
        ∫ x, g x * (Ioo 0 ε₁).indicator ψ0 (f₀ x) ∂μ + tailFw μ g f₀ ε₁ w := by
      unfold tailFw
      rw [← integral_add hint1 (integrable_tailW hg hgB' hf₀ hε₁ hb w)]
      refine integral_congr_ae (hpos.mono fun x hx => ?_)
      beta_reduce
      by_cases h1 : f₀ x < ε₁
      · rw [indicator_of_mem (show f₀ x ∈ Ioo 0 ε₁ from ⟨hx, h1⟩),
          indicator_of_notMem (show f₀ x ∉ Ici ε₁ from fun h => absurd h (not_le.2 h1)),
          mul_zero, add_zero]
      · rw [indicator_of_notMem (show f₀ x ∉ Ioo 0 ε₁ from fun h => h1 h.2),
          indicator_of_mem (show f₀ x ∈ Ici ε₁ from not_lt.1 h1), mul_zero, zero_add]
    simp only [hFdef]
    rw [hFm1 (w + 1) hs, hM, ← hd, hsplit]
  -- principal parts
  have hlaur : ∀ w₀ : ℂ, ∃ (Jo : ℕ) (A : ℕ → ℂ) (G : ℂ → ℂ), AnalyticAt ℂ G w₀ ∧
      (∀ h, A h ∈ saSpan (n - h)) ∧ (∀ h, n < h → A h = 0) ∧
      ∀ᶠ w in 𝓝 w₀, F w = (∑ j ∈ Finset.range Jo, A (j + 1) / (w - w₀) ^ (j + 1)) + G w := by
    intro w₀
    by_cases hex : ∃ k : ℤ, k₀ ≤ k ∧ w₀ + 1 = -((k : ℂ) / (e : ℂ))
    · obtain ⟨k, hk, hw₀⟩ := hex
      obtain ⟨G, hG, hev⟩ := hFm3 k hk
      rw [← hw₀] at hG hev
      refine ⟨J + 1, coeffA J c k, fun w => G (w + 1) + tailFw μ g f₀ ε₁ w, ?_, ?_, ?_, ?_⟩
      · exact (hG.comp (f := fun z => z + 1) (analyticAt_id.add analyticAt_const)).add
          (hT.analyticAt w₀)
      · intro h
        rcases h with _ | j
        · exact zero_mem _
        · simp only [coeffA]
          split_ifs with hj
          · rw [mul_comm]
            exact qbar_mul_mem_saSpan (mul_mem (pow_mem (neg_mem (one_mem _)) _)
              (natCast_mem _ _)) (hc k hk j hj).1
          · exact zero_mem _
      · intro h hh
        rcases h with _ | j
        · rfl
        · simp only [coeffA]
          split_ifs with hj
          · rw [(hc k hk j hj).2 hh, zero_mul]
          · rfl
      · have hcont : Tendsto (fun w : ℂ => w + 1) (𝓝 w₀) (𝓝 (w₀ + 1)) :=
          (continuous_id.add continuous_const).tendsto w₀
        filter_upwards [hcont.eventually hev] with w hw
        simp only [hFdef]
        rw [hw]
        unfold polarAt
        have hsum : ∑ j ∈ Finset.range (J + 1), c k j * ((-1) ^ j * (j.factorial : ℂ)) /
            (w + 1 + (k : ℂ) / (e : ℂ)) ^ (j + 1) =
            ∑ j ∈ Finset.range (J + 1), coeffA J c k (j + 1) / (w - w₀) ^ (j + 1) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj' : j ≤ J := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
          simp only [coeffA, ite_eq_left hj']
          rw [show w + 1 + (k : ℂ) / (e : ℂ) = w - w₀ by linear_combination hw₀]
        rw [hsum]
        ring
    · refine ⟨0, fun _ => 0, F, hanF w₀ fun k hk _ h => hex ⟨k, hk, by linear_combination h⟩,
        fun _ => zero_mem _, fun _ _ => rfl, Eventually.of_forall fun w => by simp⟩
  refine ⟨e, F, hP.pos, hagree, fun w hw => hanF w fun k hk hke h => ?_, fun w₀ _ => ?_, hlaur⟩
  · have hm : (((k + e).toNat : ℕ) : ℂ) = (k : ℂ) + (e : ℂ) := by
      have : (((k + e).toNat : ℕ) : ℤ) = k + e := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    refine hw (k + e).toNat (by omega) ?_
    rw [hm, eq_neg_iff_add_eq_zero, add_div, div_self he]
    linear_combination h
  · obtain ⟨Jo, A, G, hG, -, -, hev⟩ := hlaur w₀
    have hpol : MeromorphicAt (fun w => (∑ j ∈ Finset.range Jo, A (j + 1) / (w - w₀) ^ (j + 1)) +
        G w) w₀ := by
      refine MeromorphicAt.add ?_ hG.meromorphicAt
      refine MeromorphicAt.fun_sum fun j _ => ?_
      exact (MeromorphicAt.const _ _).div
        ((analyticAt_id.sub analyticAt_const).pow _).meromorphicAt
    exact hpol.congr ((eventually_nhdsWithin_of_eventually_nhds hev).mono fun w h => h.symm)

end SemialgMoments.ThmCMero
