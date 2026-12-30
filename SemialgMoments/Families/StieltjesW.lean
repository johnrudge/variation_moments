module

public import SemialgMoments.Families.CauchyW

/-!
# Lemma `stieltjes` for a complex measure

For `ν = (f₀)_*(g μ)` whose Cauchy transform continues across `(0, ε)` from both sides, with jump
density `J = (H⁻ - H⁺)/(2πi)`:

* `stieltjes_IooW`: `∫ g · (1_{(c,d)} ψ)(f₀) dμ = ∫_c^d ψ J` for `0 < c < d < ε` and `ψ` continuous
  on `(0, ∞)`.
* `integrableOn_jumpW`: `J` is integrable on `(0, d)`, `d < ε` (no positivity is needed:
  `∫_c^d |J| ≤ sup|g| · μ(α)`).
* `stieltjes_zeroW`: the identity on `(0, d)` for `ψ` continuous on `(0, ∞)` and bounded on `(0, d)`.
-/

open MeasureTheory Set Filter Topology Real Asymptotics Complex Metric

@[expose] public section
noncomputable section

namespace SemialgMoments.ArithVar

variable {α : Type} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {f₀ : α → ℝ}
  {g : α → ℂ}

theorem measurable_indicator_of_continuousOn {ψ : ℝ → ℂ} {S : Set ℝ} (hS : MeasurableSet S)
    (hψ : ContinuousOn ψ S) : Measurable (S.indicator ψ) := by
  classical
  have := hψ.measurable_piecewise (g := fun _ => (0 : ℂ)) continuousOn_const hS
  convert this using 1
  funext x; by_cases hx : x ∈ S <;> simp [hx, Set.piecewise]

/-- Stieltjes inversion against a complex continuous test function. -/
theorem stieltjes_testWc (hg : Measurable g) {Bg : ℝ} (hgB : ∀ z, ‖g z‖ ≤ Bg)
    (hf₀ : Measurable f₀) {U : Set ℂ} (hU : IsOpen U) {a b : ℝ}
    (hab : ∀ x ∈ Icc a b, (x : ℂ) ∈ U) {Hp Hm : ℂ → ℂ} (hHp : ContinuousOn Hp U)
    (hHm : ContinuousOn Hm U) (hp : ∀ s ∈ U, 0 < s.im → Hp s = cTw μ g f₀ s)
    (hm : ∀ s ∈ U, s.im < 0 → Hm s = cTw μ g f₀ s) {φ : ℝ → ℂ} (hφ : Continuous φ)
    (hφ0 : ∀ x ∉ Icc a b, φ x = 0) :
    ∫ z, g z * φ (f₀ z) ∂μ = ∫ x in Icc a b, φ x * jumpDens Hp Hm x := by
  have h1 := stieltjes_testW hg hgB hf₀ hU hab hHp hHm hp hm (φ := fun x => (φ x).re)
    (Complex.continuous_re.comp hφ) (fun x hx => by simp [hφ0 x hx])
  have h2 := stieltjes_testW hg hgB hf₀ hU hab hHp hHm hp hm (φ := fun x => (φ x).im)
    (Complex.continuous_im.comp hφ) (fun x hx => by simp [hφ0 x hx])
  have hJ : ∀ x : ℝ, -(Hp (x : ℂ) - Hm (x : ℂ)) / (2 * π * I) = jumpDens Hp Hm x := fun x => by
    simp only [jumpDens]; ring
  simp only [hJ] at h1 h2
  have hsplit : ∀ w : ℂ, w = (w.re : ℂ) + I * (w.im : ℂ) := fun w => by
    conv_lhs => rw [← Complex.re_add_im w]
    ring
  have hint1 : Integrable (fun z => g z * ((φ (f₀ z)).re : ℂ)) μ := by
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hφ.continuousOn
    refine Integrable.of_bound (hg.mul (Complex.measurable_ofReal.comp
      (Complex.measurable_re.comp (hφ.measurable.comp hf₀)))).aestronglyMeasurable
      (Bg * max B 0) (Eventually.of_forall fun z => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul (hgB z) ((abs_re_le_norm _).trans ?_) (abs_nonneg _)
      ((norm_nonneg _).trans (hgB z))
    by_cases hx : f₀ z ∈ Icc a b
    · exact (hB _ hx).trans (le_max_left _ _)
    · rw [hφ0 _ hx, norm_zero]; exact le_max_right _ _
  have hint2 : Integrable (fun z => g z * ((φ (f₀ z)).im : ℂ)) μ := by
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hφ.continuousOn
    refine Integrable.of_bound (hg.mul (Complex.measurable_ofReal.comp
      (Complex.measurable_im.comp (hφ.measurable.comp hf₀)))).aestronglyMeasurable
      (Bg * max B 0) (Eventually.of_forall fun z => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul (hgB z) ((abs_im_le_norm _).trans ?_) (abs_nonneg _)
      ((norm_nonneg _).trans (hgB z))
    by_cases hx : f₀ z ∈ Icc a b
    · exact (hB _ hx).trans (le_max_left _ _)
    · rw [hφ0 _ hx, norm_zero]; exact le_max_right _ _
  have hJc : ∀ (ψ : ℝ → ℝ), Continuous ψ →
      IntegrableOn (fun x => (ψ x : ℂ) * jumpDens Hp Hm x) (Icc a b) := fun ψ hψ => by
    refine ContinuousOn.integrableOn_Icc ((Complex.continuous_ofReal.comp hψ).continuousOn.mul ?_)
    have hc : ContinuousOn (fun x : ℝ => ((Hm x - Hp x) / (2 * π * I))) (Icc a b) := by
      refine ContinuousOn.div_const (ContinuousOn.sub ?_ ?_) _
      · exact hHm.comp Complex.continuous_ofReal.continuousOn hab
      · exact hHp.comp Complex.continuous_ofReal.continuousOn hab
    exact hc
  calc ∫ z, g z * φ (f₀ z) ∂μ
      = ∫ z, (g z * ((φ (f₀ z)).re : ℂ) + I * (g z * ((φ (f₀ z)).im : ℂ))) ∂μ := by
        congr 1; funext z; conv_lhs => rw [← Complex.re_add_im (φ (f₀ z))]
        ring
    _ = ∫ x in Icc a b, (((φ x).re : ℂ) * jumpDens Hp Hm x +
          I * (((φ x).im : ℂ) * jumpDens Hp Hm x)) := by
        rw [integral_add hint1 (hint2.const_mul I), integral_const_mul, h1, h2,
          integral_add (hJc (fun x => (φ x).re) (Complex.continuous_re.comp hφ))
            ((hJc (fun x => (φ x).im) (Complex.continuous_im.comp hφ)).const_mul I),
          integral_const_mul]
    _ = ∫ x in Icc a b, φ x * jumpDens Hp Hm x := by
        congr 1; funext x; conv_rhs => rw [← Complex.re_add_im (φ x)]
        ring

theorem tendsto_cut {d : ℝ} (hd0 : 0 < d) :
    Tendsto (fun k : ℕ => d / ((k : ℝ) + 2)) atTop (𝓝 0) :=
  (tendsto_const_nhds (x := d)).div_atTop
    (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)

theorem cut_pos {d : ℝ} (hd0 : 0 < d) (k : ℕ) : 0 < d / ((k : ℝ) + 2) := by positivity

theorem cut_lt {d : ℝ} (hd0 : 0 < d) (k : ℕ) : d / ((k : ℝ) + 2) < d := by
  rw [div_lt_iff₀ (by positivity)]; nlinarith [k.cast_nonneg (α := ℝ)]

theorem iUnion_cut {d : ℝ} (hd0 : 0 < d) : (⋃ k : ℕ, Ioo (d / ((k : ℝ) + 2)) d) = Ioo 0 d := by
  ext x
  simp only [mem_iUnion, mem_Ioo]
  constructor
  · rintro ⟨k, h1, h2⟩; exact ⟨(cut_pos hd0 k).trans h1, h2⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨k, hk⟩ := ((tendsto_order.1 (tendsto_cut hd0)).2 x h1).exists
    exact ⟨k, hk, h2⟩

theorem monotone_cut {d : ℝ} (hd0 : 0 < d) :
    Monotone fun k : ℕ => Ioo (d / ((k : ℝ) + 2)) d := fun k l hkl =>
  Ioo_subset_Ioo_left (div_le_div_of_nonneg_left hd0.le (by positivity)
    (by exact_mod_cast (by omega : k + 2 ≤ l + 2)))

section Hyp

variable (hg : Measurable g) {Bg : ℝ} (hgB : ∀ z, ‖g z‖ ≤ Bg) (hf₀ : Measurable f₀)
  {U : Set ℂ} (hU : IsOpen U) {ε : ℝ} (hεU : ∀ x ∈ Ioo 0 ε, (x : ℂ) ∈ U) {Hp Hm : ℂ → ℂ}
  (hHp : ContinuousOn Hp U) (hHm : ContinuousOn Hm U)
  (hp : ∀ s ∈ U, 0 < s.im → Hp s = cTw μ g f₀ s) (hm : ∀ s ∈ U, s.im < 0 → Hm s = cTw μ g f₀ s)
include hg hgB hf₀ hU hεU hHp hHm hp hm

/-- **The interval identity.** -/
theorem stieltjes_IooW {ψ : ℝ → ℂ} (hψ : ContinuousOn ψ (Ioi 0)) {c d : ℝ} (hc : 0 < c)
    (hcd : c < d) (hd : d < ε) :
    ∫ z, g z * (Ioo c d).indicator ψ (f₀ z) ∂μ = ∫ x in Ioo c d, ψ x * jumpDens Hp Hm x := by
  have hsub : Icc c d ⊆ Ioo 0 ε := fun x hx => ⟨hc.trans_le hx.1, hx.2.trans_lt hd⟩
  have hab : ∀ x ∈ Icc c d, (x : ℂ) ∈ U := fun x hx => hεU x (hsub hx)
  set ψc : ℝ → ℂ := fun x => ψ (max x c) with hψc
  have hψcc : Continuous ψc :=
    hψ.comp_continuous (continuous_id.max continuous_const) fun x => hc.trans_le (le_max_right _ _)
  have hJc : ContinuousOn (jumpDens Hp Hm) (Icc c d) := (continuousOn_jumpDens hεU hHp hHm).mono hsub
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hJc
  obtain ⟨Mψ, hMψ⟩ := (isCompact_Icc (a := c) (b := d)).exists_bound_of_continuousOn
    hψcc.continuousOn
  have hBg0 : ∀ z, 0 ≤ Bg := fun z => (norm_nonneg _).trans (hgB z)
  set φ : ℕ → ℝ → ℂ := fun k x => (trap c d k x : ℂ) * ψc x with hφ
  have hφb : ∀ k x, ‖φ k x‖ ≤ max Mψ 0 := fun k x => by
    simp only [hφ, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    by_cases hx : x ∈ Icc c d
    · exact (mul_le_of_le_one_left (norm_nonneg _) (abs_trap_le c d k x)).trans
        ((hMψ x hx).trans (le_max_left _ _))
    · rw [trap_eq_zero k hx, abs_zero, zero_mul]; exact le_max_right _ _
  have hk : ∀ k, ∫ z, g z * φ k (f₀ z) ∂μ = ∫ x in Icc c d, φ k x * jumpDens Hp Hm x := fun k =>
    stieltjes_testWc hg hgB hf₀ hU hab hHp hHm hp hm
      ((Complex.continuous_ofReal.comp (continuous_trap c d k)).mul hψcc)
      (fun x hx => by simp [hφ, trap_eq_zero k hx])
  have hlim : ∀ x, Tendsto (fun k => φ k x) atTop (𝓝 ((Ioo c d).indicator ψ x)) := fun x => by
    have h1 := ((Complex.continuous_ofReal.tendsto _).comp (tendsto_trap c d x)).mul
      (tendsto_const_nhds (x := ψc x))
    have e : (Ioo c d).indicator ψ x = (((Ioo c d).indicator 1 x : ℝ) : ℂ) * ψc x := by
      by_cases hx : x ∈ Ioo c d
      · simp [indicator_of_mem hx, hψc, max_eq_left hx.1.le]
      · simp [indicator_of_notMem hx]
    rw [e]
    exact h1
  have hL : Tendsto (fun k => ∫ z, g z * φ k (f₀ z) ∂μ) atTop
      (𝓝 (∫ z, g z * (Ioo c d).indicator ψ (f₀ z) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => Bg * max Mψ 0) (fun k => ?_)
      (integrable_const _) (fun k => Eventually.of_forall fun z => ?_)
      (Eventually.of_forall fun z => tendsto_const_nhds.mul (hlim (f₀ z)))
    · exact (hg.mul (((Complex.continuous_ofReal.comp (continuous_trap c d k)).mul
        hψcc).measurable.comp hf₀)).aestronglyMeasurable
    · rw [norm_mul]; exact mul_le_mul (hgB z) (hφb k _) (norm_nonneg _) (hBg0 z)
  have hR : Tendsto (fun k => ∫ x in Icc c d, φ k x * jumpDens Hp Hm x) atTop
      (𝓝 (∫ x in Icc c d, (Ioo c d).indicator ψ x * jumpDens Hp Hm x)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => max Mψ 0 * M) (fun k => ?_)
      (integrableOn_const measure_Icc_lt_top.ne) (fun k => ?_)
      (Eventually.of_forall fun x => (hlim x).mul tendsto_const_nhds)
    · exact (((Complex.continuous_ofReal.comp (continuous_trap c d k)).mul hψcc).continuousOn.mul
        hJc).aestronglyMeasurable measurableSet_Icc
    · refine (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun x hx => ?_)
      rw [norm_mul]
      exact mul_le_mul (hφb k x) (hM x hx) (norm_nonneg _) (le_max_right _ _)
  rw [tendsto_nhds_unique (hL.congr hk) hR]
  have : (fun x => (Ioo c d).indicator ψ x * jumpDens Hp Hm x) =
      (Ioo c d).indicator (fun x => ψ x * jumpDens Hp Hm x) := by
    funext x; by_cases hx : x ∈ Ioo c d <;> simp [hx]
  rw [this, setIntegral_indicator measurableSet_Ioo, inter_eq_right.2 Ioo_subset_Icc_self]

theorem integral_norm_jump_le (hBg0 : 0 ≤ Bg) {c d : ℝ} (hc : 0 < c) (hcd : c < d) (hd : d < ε) :
    ∫ x in Ioo c d, ‖jumpDens Hp Hm x‖ ≤ Bg * μ.real univ := by
  have hsub : Icc c d ⊆ Ioo 0 ε := fun x hx => ⟨hc.trans_le hx.1, hx.2.trans_lt hd⟩
  set J := jumpDens Hp Hm with hJdef
  have hJc : ContinuousOn J (Ioo 0 ε) := continuousOn_jumpDens hεU hHp hHm
  set Jt : ℝ → ℂ := fun x => J (min (max x c) d) with hJt
  have hJtc : Continuous Jt := hJc.comp_continuous
    ((continuous_id.max continuous_const).min continuous_const) fun x =>
      hsub ⟨le_min (le_max_right _ _) hcd.le, min_le_right _ _⟩
  have hJt_eq : ∀ x ∈ Ioo c d, Jt x = J x := fun x hx => by
    simp only [hJt, max_eq_left hx.1.le, min_eq_left hx.2.le]
  have hint : IntegrableOn (fun x => ‖J x‖) (Ioo c d) :=
    ((hJc.mono hsub).norm.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have key : ∀ η : ℝ, 0 < η → ∫ x in Ioo c d, ‖J x‖ ≤ Bg * μ.real univ + η * (d - c) := by
    intro η hη
    set ψ : ℝ → ℂ := fun x => (starRingEnd ℂ (Jt x)) / (max ‖Jt x‖ η : ℝ) with hψ
    have hmax : ∀ x, 0 < max ‖Jt x‖ η := fun x => lt_max_of_lt_right hη
    have hψc : Continuous ψ := by
      refine (Complex.continuous_conj.comp hJtc).div
        (Complex.continuous_ofReal.comp (hJtc.norm.max continuous_const)) fun x => ?_
      exact_mod_cast (hmax x).ne'
    have hψb : ∀ x, ‖ψ x‖ ≤ 1 := fun x => by
      simp only [hψ, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hmax x),
        Complex.norm_conj]
      exact div_le_one_of_le₀ (le_max_left _ _) (hmax x).le
    have hid := stieltjes_IooW hg hgB hf₀ hU hεU hHp hHm hp hm hψc.continuousOn hc hcd hd
    have hL : ‖∫ z, g z * (Ioo c d).indicator ψ (f₀ z) ∂μ‖ ≤ Bg * μ.real univ := by
      refine norm_integral_le_of_norm_le_const (Eventually.of_forall fun z => ?_)
      rw [norm_mul]
      have hi : ‖(Ioo c d).indicator ψ (f₀ z)‖ ≤ 1 := by
        by_cases hx : f₀ z ∈ Ioo c d
        · rw [indicator_of_mem hx]; exact hψb _
        · rw [indicator_of_notMem hx, norm_zero]; exact zero_le_one
      calc ‖g z‖ * ‖(Ioo c d).indicator ψ (f₀ z)‖ ≤ Bg * 1 :=
            mul_le_mul (hgB z) hi (norm_nonneg _) hBg0
        _ = Bg := mul_one _
    have hR : ∀ x ∈ Ioo c d, ψ x * J x = ((‖J x‖ ^ 2 / max ‖J x‖ η : ℝ) : ℂ) := fun x hx => by
      simp only [hψ, hJt_eq x hx]
      rw [div_mul_eq_mul_div, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_div]
    have hpt : ∀ x ∈ Ioo c d, ‖J x‖ ≤ ‖J x‖ ^ 2 / max ‖J x‖ η + η := fun x _ => by
      rcases le_total η ‖J x‖ with h | h
      · rw [max_eq_left h, sq, mul_self_div_self]; linarith
      · have : 0 ≤ ‖J x‖ ^ 2 / max ‖J x‖ η :=
          div_nonneg (sq_nonneg _) (hη.le.trans (le_max_right _ _))
        linarith
    have hint2 : IntegrableOn (fun x => ‖J x‖ ^ 2 / max ‖J x‖ η) (Ioo c d) := by
      refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioo_subset_Icc_self
      exact ((hJc.mono hsub).norm.pow 2).div (ContinuousOn.sup (hJc.mono hsub).norm continuousOn_const)
        fun x _ => (lt_max_of_lt_right hη).ne'
    have hRval : ∫ x in Ioo c d, ψ x * J x =
        ((∫ x in Ioo c d, ‖J x‖ ^ 2 / max ‖J x‖ η : ℝ) : ℂ) := by
      rw [setIntegral_congr_fun measurableSet_Ioo hR, integral_complex_ofReal]
    rw [hid, hRval, Complex.norm_real, Real.norm_eq_abs] at hL
    calc ∫ x in Ioo c d, ‖J x‖ ≤ ∫ x in Ioo c d, (‖J x‖ ^ 2 / max ‖J x‖ η + η) :=
          setIntegral_mono_on hint (hint2.add (integrableOn_const measure_Ioo_lt_top.ne))
            measurableSet_Ioo hpt
      _ = (∫ x in Ioo c d, ‖J x‖ ^ 2 / max ‖J x‖ η) + η * (d - c) := by
          rw [integral_add hint2 (integrableOn_const measure_Ioo_lt_top.ne), setIntegral_const,
            Real.volume_real_Ioo_of_le hcd.le, smul_eq_mul, mul_comm]
      _ ≤ Bg * μ.real univ + η * (d - c) := by
          have := (le_abs_self _).trans hL
          linarith
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have := key (δ / (d - c)) (div_pos hδ (by linarith))
  rwa [div_mul_cancel₀ _ (by linarith : d - c ≠ 0)] at this

/-- **The jump density is integrable near `0`.** -/
theorem integrableOn_jumpW (hBg0 : 0 ≤ Bg) {d : ℝ} (hd0 : 0 < d) (hd : d < ε) :
    IntegrableOn (jumpDens Hp Hm) (Ioo 0 d) := by
  have hJc : ContinuousOn (jumpDens Hp Hm) (Ioo 0 ε) := continuousOn_jumpDens hεU hHp hHm
  have h := integrableOn_Ioc_of_intervalIntegral_norm_bounded (l := atTop)
    (a := fun k : ℕ => d / ((k : ℝ) + 2)) (b := fun _ => d) (I := Bg * μ.real univ)
    (fun k => ((hJc.mono fun x hx => ⟨(cut_pos hd0 k).trans_le hx.1, hx.2.trans_lt hd⟩)
      |>.integrableOn_Icc).mono_set Ioc_subset_Icc_self)
    (tendsto_cut hd0) tendsto_const_nhds (Eventually.of_forall fun k => by
      rw [integral_Ioc_eq_integral_Ioo]
      exact integral_norm_jump_le hg hgB hf₀ hU hεU hHp hHm hp hm hBg0 (cut_pos hd0 k)
        (cut_lt hd0 k) hd)
  exact h.mono_set Ioo_subset_Ioc_self

/-- **Lemma `stieltjes` on `(0, d)` for a complex measure.** -/
theorem stieltjes_zeroW (hBg0 : 0 ≤ Bg) {d : ℝ} (hd0 : 0 < d) (hd : d < ε) {ψ : ℝ → ℂ}
    (hψ : ContinuousOn ψ (Ioi 0)) {Bψ : ℝ} (hψb : ∀ x ∈ Ioo 0 d, ‖ψ x‖ ≤ Bψ) :
    ∫ z, g z * (Ioo 0 d).indicator ψ (f₀ z) ∂μ = ∫ x in Ioo 0 d, ψ x * jumpDens Hp Hm x := by
  set c : ℕ → ℝ := fun k => d / ((k : ℝ) + 2) with hc
  have hk : ∀ k, ∫ z, g z * (Ioo (c k) d).indicator ψ (f₀ z) ∂μ =
      ∫ x in Ioo (c k) d, ψ x * jumpDens Hp Hm x := fun k =>
    stieltjes_IooW hg hgB hf₀ hU hεU hHp hHm hp hm hψ (cut_pos hd0 k) (cut_lt hd0 k) hd
  have hBψ : ∀ k x, ‖(Ioo (c k) d).indicator ψ x‖ ≤ max Bψ 0 := fun k x => by
    by_cases hx : x ∈ Ioo (c k) d
    · rw [indicator_of_mem hx]
      exact (hψb x ⟨(cut_pos hd0 k).trans hx.1, hx.2⟩).trans (le_max_left _ _)
    · rw [indicator_of_notMem hx, norm_zero]; exact le_max_right _ _
  have hL : Tendsto (fun k => ∫ z, g z * (Ioo (c k) d).indicator ψ (f₀ z) ∂μ) atTop
      (𝓝 (∫ z, g z * (Ioo 0 d).indicator ψ (f₀ z) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => Bg * max Bψ 0) (fun k => ?_)
      (integrable_const _) (fun k => Eventually.of_forall fun z => ?_)
      (Eventually.of_forall fun z => tendsto_const_nhds.mul ?_)
    · exact (hg.mul ((measurable_indicator_of_continuousOn measurableSet_Ioo
        (hψ.mono fun x hx => (cut_pos hd0 k).trans hx.1)).comp hf₀)).aestronglyMeasurable
    · rw [norm_mul]; exact mul_le_mul (hgB z) (hBψ k _) (norm_nonneg _) hBg0
    · by_cases hu : f₀ z ∈ Ioo 0 d
      · rw [indicator_of_mem hu]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [(tendsto_order.1 (tendsto_cut hd0)).2 _ hu.1] with k hk
        rw [indicator_of_mem (show f₀ z ∈ Ioo (c k) d from ⟨hk, hu.2⟩)]
      · rw [indicator_of_notMem hu]
        refine tendsto_const_nhds.congr fun k => ?_
        rw [indicator_of_notMem fun h => hu ⟨(cut_pos hd0 k).trans h.1, h.2⟩]
  have hint : IntegrableOn (fun x => ψ x * jumpDens Hp Hm x) (Ioo 0 d) := by
    refine (integrableOn_jumpW hg hgB hf₀ hU hεU hHp hHm hp hm hBg0 hd0 hd).bdd_mul
      ((hψ.mono fun x hx => hx.1).aestronglyMeasurable measurableSet_Ioo)
      ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall hψb))
  have hR := tendsto_setIntegral_of_monotone₀ (μ := volume)
    (fun k => measurableSet_Ioo.nullMeasurableSet) (monotone_cut hd0)
    ((iUnion_cut hd0).symm ▸ hint)
  rw [iUnion_cut hd0] at hR
  exact tendsto_nhds_unique (hL.congr hk) hR

end Hyp

end SemialgMoments.ArithVar
