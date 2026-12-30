module

public import SemialgMoments.New.PathFamily
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# The mixed moments of the disc-to-square family are analytic in the parameter

This supplies the last input of survey Proposition 7.6 ("All mixed moments vary analytically for
`0 ≤ u < 1`") and concludes the proposition (`analyticPathStatement`).

For `u < 1` the vertical stretch `y ↦ y (1 - u x²)^{-1/2}` maps the unit disc onto
`pathDomain u`, so by Fubini and a one-dimensional change of variable

  `∫_{pathDomain u} x^i y^j = ∫_{-1}^{1} (1 - u x²)^{-(j+1)/2} w_{ij}(x) dx`

with a weight `w_{ij}` independent of `u` (`domTable_eq_weighted`).  The right-hand side extends
to a holomorphic function of `u` on the half-plane `Re u < 1`, by differentiation under the
integral sign (`hasDerivAt_Phi`); a holomorphic function is analytic, and its restriction to the
real axis is real-analytic (`analyticOnNhd_domTable`).
-/

@[expose] public section
noncomputable section

namespace SemialgMoments.Path

open MeasureTheory Filter Topology Set

/-- `pathDomain u` in real coordinates. -/
def pathRegion (u : ℝ) : Set (ℝ × ℝ) :=
  {p | |p.1| < 1 ∧ p.2 ^ 2 * (1 - u * p.1 ^ 2) < 1 - p.1 ^ 2}

/-- The monomial `x^i y^j` in real coordinates. -/
def monoRR (i j : ℕ) (p : ℝ × ℝ) : ℂ := (p.1 : ℂ) ^ i * (p.2 : ℂ) ^ j

theorem measurableSet_pathRegion (u : ℝ) : MeasurableSet (pathRegion u) := by
  have h1 : IsOpen {p : ℝ × ℝ | |p.1| < 1} := isOpen_lt (by fun_prop) (by fun_prop)
  have h2 : IsOpen {p : ℝ × ℝ | p.2 ^ 2 * (1 - u * p.1 ^ 2) < 1 - p.1 ^ 2} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  exact (h1.inter h2).measurableSet

theorem integrable_indicator_region {u : ℝ} (hu : u ≤ 1) (i j : ℕ) :
    Integrable ((pathRegion u).indicator (monoRR i j)) (volume : Measure (ℝ × ℝ)) := by
  rw [integrable_indicator_iff (measurableSet_pathRegion u)]
  have hc : Continuous (monoRR i j) := by unfold monoRR; fun_prop
  have hK : IsCompact (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  refine (hc.continuousOn.integrableOn_compact hK).mono_set ?_
  rintro p ⟨hx, h⟩
  have hx2 : p.1 ^ 2 < 1 := by rw [← sq_abs]; exact (sq_lt_one_iff₀ (abs_nonneg _)).2 hx
  have hy2 : p.2 ^ 2 < 1 := by
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg p.2) (sq_nonneg p.1)) (sub_nonneg.2 hu)]
  have hy : |p.2| < 1 := by rw [← sq_lt_one_iff₀ (abs_nonneg _), sq_abs]; exact hy2
  exact ⟨⟨(abs_lt.1 hx).1.le, (abs_lt.1 hx).2.le⟩, ⟨(abs_lt.1 hy).1.le, (abs_lt.1 hy).2.le⟩⟩

theorem domTable_eq_region (u : ℝ) (s : Fin 2 →₀ ℕ) :
    domTable (pathDomain u) s = ∫ p in pathRegion u, monoRR (s 0) (s 1) p := by
  have he := Complex.volume_preserving_equiv_real_prod
  exact he.setIntegral_preimage_emb Complex.measurableEquivRealProd.measurableEmbedding
    (monoRR (s 0) (s 1)) (pathRegion u)

/-- The weight: the `y`-integral of `x^i y^j` over the vertical section of the unit disc. -/
def wgt (i j : ℕ) (x : ℝ) : ℂ := ∫ y, (pathRegion 0).indicator (monoRR i j) (x, y)

theorem integrable_wgt (i j : ℕ) : Integrable (wgt i j) := by
  have h := integrable_indicator_region zero_le_one i j
  rw [Measure.volume_eq_prod] at h
  exact h.integral_prod_left

theorem wgt_eq_zero {i j : ℕ} {x : ℝ} (hx : ¬ |x| < 1) : wgt i j x = 0 := by
  have : ∀ y, (pathRegion 0).indicator (monoRR i j) (x, y) = 0 := fun y =>
    indicator_of_notMem (fun h => hx h.1) _
  simp [wgt, this]

/-- The vertical stretch factor `(1 - u x²)^{-1/2}`. -/
def kfac (u x : ℝ) : ℝ := (1 - u * x ^ 2) ^ (-(1 / 2) : ℝ)

theorem base_pos {u x : ℝ} (hu : u < 1) (hx : |x| < 1) : 0 < 1 - u * x ^ 2 := by
  have hx2 : x ^ 2 < 1 := by rw [← sq_abs]; exact (sq_lt_one_iff₀ (abs_nonneg _)).2 hx
  rcases le_or_gt u 0 with h | h
  · nlinarith [sq_nonneg x, mul_nonneg (neg_nonneg.2 h) (sq_nonneg x)]
  · nlinarith [sq_nonneg x]

theorem inner_integral {u : ℝ} (hu : u < 1) (i j : ℕ) (x : ℝ) :
    ∫ y, (pathRegion u).indicator (monoRR i j) (x, y)
      = (kfac u x : ℂ) ^ (j + 1) * wgt i j x := by
  by_cases hx : |x| < 1
  · have hb : 0 < 1 - u * x ^ 2 := base_pos hu hx
    set k := kfac u x with hkdef
    have hk : 0 < k := Real.rpow_pos_of_pos hb _
    have hk2 : k ^ 2 * (1 - u * x ^ 2) = 1 := by
      rw [hkdef, kfac, ← Real.rpow_natCast, ← Real.rpow_mul hb.le]
      norm_num
      rw [Real.rpow_neg_one]
      exact inv_mul_cancel₀ hb.ne'
    have key := Measure.integral_comp_mul_left
      (fun y => (pathRegion u).indicator (monoRR i j) (x, y)) k
    have hpt : ∀ y, (pathRegion u).indicator (monoRR i j) (x, k * y)
        = (k : ℂ) ^ j * (pathRegion 0).indicator (monoRR i j) (x, y) := by
      intro y
      have hmem : (x, k * y) ∈ pathRegion u ↔ (x, y) ∈ pathRegion 0 := by
        simp only [pathRegion, mem_ofPred_eq, zero_mul, sub_zero, mul_one]
        refine and_congr_right fun _ => ?_
        have : (k * y) ^ 2 * (1 - u * x ^ 2) = y ^ 2 := by
          rw [mul_pow, mul_right_comm, hk2, one_mul]
        rw [this]
      by_cases h : (x, y) ∈ pathRegion 0
      · rw [indicator_of_mem (hmem.2 h), indicator_of_mem h]
        simp only [monoRR, Complex.ofReal_mul]
        ring
      · rw [indicator_of_notMem (fun h' => h (hmem.1 h')), indicator_of_notMem h, mul_zero]
    simp_rw [hpt] at key
    rw [integral_const_mul] at key
    have hk' : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hk.ne'
    have h2 : ∫ y, (pathRegion u).indicator (monoRR i j) (x, y)
        = (k : ℂ) * ((k : ℂ) ^ j * wgt i j x) := by
      rw [wgt, key, abs_of_pos (inv_pos.2 hk), Complex.real_smul, ← mul_assoc, Complex.ofReal_inv,
        mul_inv_cancel₀ hk', one_mul]
    rw [h2, pow_succ]
    ring
  · have : ∀ y, (pathRegion u).indicator (monoRR i j) (x, y) = 0 := fun y =>
      indicator_of_notMem (fun h => hx h.1) _
    simp [this, wgt_eq_zero hx]

/-- **Reduction to a fixed domain.**  For `u < 1` the mixed moment of `pathDomain u` is a
weighted integral over `(-1,1)` in which `u` enters only through `(1 - u x²)^{-(j+1)/2}`. -/
theorem domTable_eq_weighted {u : ℝ} (hu : u < 1) (s : Fin 2 →₀ ℕ) :
    domTable (pathDomain u) s
      = ∫ x in Ioo (-1 : ℝ) 1, (kfac u x : ℂ) ^ (s 1 + 1) * wgt (s 0) (s 1) x := by
  rw [domTable_eq_region, ← integral_indicator (measurableSet_pathRegion u),
    Measure.volume_eq_prod, integral_prod _ (by
      have h := integrable_indicator_region hu.le (s 0) (s 1)
      rwa [Measure.volume_eq_prod] at h)]
  simp_rw [inner_integral hu]
  symm
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
  rw [wgt_eq_zero (fun h => hx (abs_lt.1 h)), mul_zero]

/-! ### Holomorphic dependence on a complex parameter -/

/-- The stretch factor for a complex parameter. -/
def cfac (w : ℂ) (x : ℝ) : ℂ := (1 - w * (x : ℂ) ^ 2) ^ ((-(1 / 2) : ℝ) : ℂ)

theorem cfac_ofReal {u x : ℝ} (hb : 0 ≤ 1 - u * x ^ 2) : cfac (u : ℂ) x = (kfac u x : ℂ) := by
  rw [kfac, Complex.ofReal_cpow hb, cfac]
  push_cast
  rfl

/-- The moment as a function of a complex parameter. -/
def Phi (i j : ℕ) (w : ℂ) : ℂ := ∫ x in Ioo (-1 : ℝ) 1, cfac w x ^ (j + 1) * wgt i j x

theorem re_base_ge {w₀ w : ℂ} {ε : ℝ} (hε : w₀.re + 2 * ε ≤ 1) (hw : w ∈ Metric.ball w₀ ε)
    {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) : min 1 ε ≤ (1 - w * (x : ℂ) ^ 2).re := by
  have hre : (1 - w * (x : ℂ) ^ 2).re = 1 - w.re * x ^ 2 := by
    simp [← Complex.ofReal_pow]
  have hx2 : x ^ 2 < 1 := by
    rw [← sq_abs]; exact (sq_lt_one_iff₀ (abs_nonneg _)).2 (abs_lt.2 hx)
  have hwre : w.re < w₀.re + ε := by
    have h1 : |(w - w₀).re| ≤ ‖w - w₀‖ := Complex.abs_re_le_norm _
    have h2 : ‖w - w₀‖ < ε := by rwa [Metric.mem_ball, dist_eq_norm] at hw
    have h3 := (abs_le.1 h1).2
    rw [Complex.sub_re] at h3
    linarith
  rw [hre]
  rcases le_or_gt w.re 0 with h | h
  · exact (min_le_left _ _).trans (by nlinarith [sq_nonneg x, mul_nonneg (neg_nonneg.2 h) (sq_nonneg x)])
  · exact (min_le_right _ _).trans (by nlinarith [sq_nonneg x])

theorem hasDerivAt_Phi (i j : ℕ) {w₀ : ℂ} (hw₀ : w₀.re < 1) :
    ∃ D : ℂ, HasDerivAt (Phi i j) D w₀ := by
  set ε : ℝ := (1 - w₀.re) / 2 with hεdef
  have hε : 0 < ε := by rw [hεdef]; linarith
  have hε2 : w₀.re + 2 * ε ≤ 1 := by rw [hεdef]; linarith
  set δ : ℝ := min 1 ε with hδdef
  have hδ : 0 < δ := lt_min one_pos hε
  set μ : Measure ℝ := volume.restrict (Ioo (-1 : ℝ) 1) with hμ
  set c : ℂ := ((-(1 / 2) : ℝ) : ℂ) with hc
  have hc1 : c - 1 = ((-(3 / 2) : ℝ) : ℂ) := by rw [hc]; push_cast; ring
  set F : ℂ → ℝ → ℂ := fun w x => cfac w x ^ (j + 1) * wgt i j x with hF
  set F' : ℂ → ℝ → ℂ := fun w x => (((j + 1 : ℕ) : ℂ) * cfac w x ^ j
    * (c * (1 - w * (x : ℂ) ^ 2) ^ (c - 1) * (-(x : ℂ) ^ 2))) * wgt i j x with hF'
  set A : ℝ := δ ^ (-(1 / 2) : ℝ) with hA
  set B : ℝ := δ ^ (-(3 / 2) : ℝ) with hB
  have hA0 : 0 ≤ A := Real.rpow_nonneg hδ.le _
  have hwgt : Integrable (wgt i j) μ := (integrable_wgt i j).mono_measure Measure.restrict_le_self
  -- pointwise estimates
  have hnorm : ∀ w ∈ Metric.ball w₀ ε, ∀ x ∈ Ioo (-1 : ℝ) 1, δ ≤ ‖1 - w * (x : ℂ) ^ 2‖ :=
    fun w hw x hx => (re_base_ge hε2 hw hx).trans (Complex.re_le_norm _)
  have hcfac : ∀ w ∈ Metric.ball w₀ ε, ∀ x ∈ Ioo (-1 : ℝ) 1, ‖cfac w x‖ ≤ A := by
    intro w hw x hx
    rw [cfac, Complex.norm_cpow_real, hA]
    exact Real.rpow_le_rpow_of_nonpos hδ (hnorm w hw x hx) (by norm_num)
  have hcpow : ∀ w ∈ Metric.ball w₀ ε, ∀ x ∈ Ioo (-1 : ℝ) 1,
      ‖(1 - w * (x : ℂ) ^ 2) ^ (c - 1)‖ ≤ B := by
    intro w hw x hx
    rw [hc1, Complex.norm_cpow_real, hB]
    exact Real.rpow_le_rpow_of_nonpos hδ (hnorm w hw x hx) (by norm_num)
  have hmeasc : ∀ w : ℂ, Measurable fun x : ℝ => cfac w x := by
    intro w; unfold cfac; fun_prop
  have hFmeas : ∀ w, AEStronglyMeasurable (F w) μ := fun w =>
    (((hmeasc w).pow_const _).aestronglyMeasurable).mul hwgt.aestronglyMeasurable
  have hF'meas : AEStronglyMeasurable (F' w₀) μ := by
    refine AEStronglyMeasurable.mul ?_ hwgt.aestronglyMeasurable
    refine Measurable.aestronglyMeasurable ?_
    have := hmeasc w₀
    fun_prop
  have hFint : Integrable (F w₀) μ := by
    refine (hwgt.norm.const_mul (A ^ (j + 1))).mono' (hFmeas w₀) ?_
    refine (ae_restrict_mem measurableSet_Ioo).mono fun x hx => ?_
    simp only [hF, norm_mul, norm_pow]
    gcongr
    exact hcfac w₀ (Metric.mem_ball_self hε) x hx
  have hbound : ∀ᵐ x ∂μ, ∀ w ∈ Metric.ball w₀ ε,
      ‖F' w x‖ ≤ ((j + 1 : ℕ) * A ^ j * (‖c‖ * B * 1)) * ‖wgt i j x‖ := by
    refine (ae_restrict_mem measurableSet_Ioo).mono fun x hx w hw => ?_
    simp only [hF', norm_mul, norm_pow, norm_neg, Complex.norm_natCast, Complex.norm_real]
    have h1 := hcfac w hw x hx
    have h2 := hcpow w hw x hx
    have h3 : ‖x‖ ^ 2 ≤ 1 := by
      rw [Real.norm_eq_abs, sq_abs]
      have : x ^ 2 < 1 := by
        rw [← sq_abs]; exact (sq_lt_one_iff₀ (abs_nonneg _)).2 (abs_lt.2 hx)
      exact this.le
    gcongr
  have hdiff : ∀ᵐ x ∂μ, ∀ w ∈ Metric.ball w₀ ε, HasDerivAt (fun w => F w x) (F' w x) w := by
    refine (ae_restrict_mem measurableSet_Ioo).mono fun x hx w hw => ?_
    have hslit : 1 - w * (x : ℂ) ^ 2 ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.2 (Or.inl (hδ.trans_le (re_base_ge hε2 hw hx)))
    have hbase : HasDerivAt (fun w : ℂ => 1 - w * (x : ℂ) ^ 2) (-(x : ℂ) ^ 2) w := by
      simpa using ((hasDerivAt_id w).mul_const ((x : ℂ) ^ 2)).const_sub 1
    have h1 := hbase.cpow_const (c := c) hslit
    have h2 := (h1.pow (j + 1)).mul_const (wgt i j x)
    exact h2
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds w₀ hε)
    (Eventually.of_forall hFmeas) hFint hF'meas hbound (hwgt.norm.const_mul _) hdiff
  exact ⟨_, key.2⟩

/-- **Analyticity of the moments.**  Every mixed moment of `pathDomain u` is a real-analytic
function of `u` on `[0,1)` (indeed on `(-∞,1)`). -/
theorem analyticOnNhd_domTable (s : Fin 2 →₀ ℕ) :
    AnalyticOnNhd ℝ (fun u => domTable (pathDomain u) s) (Ico (0 : ℝ) 1) := by
  intro u hu
  have hopen : IsOpen {w : ℂ | w.re < 1} := isOpen_lt Complex.continuous_re continuous_const
  have hdiff : DifferentiableOn ℂ (Phi (s 0) (s 1)) {w : ℂ | w.re < 1} := fun w hw => by
    obtain ⟨D, hD⟩ := hasDerivAt_Phi (s 0) (s 1) hw
    exact hD.differentiableAt.differentiableWithinAt
  have hΦ : AnalyticAt ℂ (Phi (s 0) (s 1)) (u : ℂ) :=
    hdiff.analyticOnNhd hopen (u : ℂ) (by simpa using hu.2)
  have h1 : AnalyticAt ℝ (fun t : ℝ => Phi (s 0) (s 1) (t : ℂ)) u :=
    hΦ.restrictScalars.comp (Complex.ofRealCLM.analyticAt u)
  refine h1.congr ?_
  filter_upwards [Iio_mem_nhds hu.2] with t ht
  rw [domTable_eq_weighted ht, Phi]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  rw [cfac_ofReal (base_pos ht (abs_lt.2 hx)).le]

/-! ### Survey Proposition 7.6 -/

/-- **Survey Proposition 7.6, formal-series form.**  In the disc-to-square family, outside a
countable set of parameters `u ∈ [0,1)`, every nonzero polynomial without constant term has a
moment series `Σ_m (∫_{pathDomain u} f^m) t^m` that is transcendental over `ℂ(t)`. -/
theorem analytic_path_series :
    ∃ E : Set ℝ, E.Countable ∧ ∀ u ∈ Ico (0 : ℝ) 1, u ∉ E →
      ∀ f : MvPolynomial (Fin 2) ℂ, f ≠ 0 → AddMonoidAlgebra.coeff f 0 = 0 →
        ¬ IsAlgebraic (Polynomial ℂ)
          (PowerSeries.mk fun m => ∫ z in pathDomain u, evC f z ^ m) := by
  obtain ⟨E, hE, h⟩ := analytic_path_family analyticOnNhd_domTable
  refine ⟨E, hE, fun u hu hnot f hf hf0 => ?_⟩
  rw [← momSeries_domTable (isBounded_pathDomain hu.2.le)]
  exact h u hu hnot f hf hf0

/-- **Survey Proposition 7.6 (analytic path argument).**  In the disc-to-square family, outside
a countable set of parameters, every nonconstant complex polynomial has a transcendental moment
series, and the same holds after rescaling each domain. -/
theorem analyticPathStatement : AnalyticPathStatement :=
  analyticPathStatement_of_analytic_moments analyticOnNhd_domTable

open scoped Pointwise in
/-- The rescaling clause of `AnalyticPathStatement` covers the survey's "after scaling each
domain to area `π`": each member of the family has a rescaling of area exactly `π`. -/
theorem exists_scale_area_pi {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) :
    ∃ c : ℝ, c ≠ 0 ∧ volume (c • pathDomain u) = ENNReal.ofReal Real.pi := by
  have hpos : 0 < volume (pathDomain u) :=
    (isOpen_pathDomain u).measure_pos volume ⟨0, by simp [pathDomain]⟩
  have hfin : volume (pathDomain u) ≠ ⊤ := (isBounded_pathDomain hu.2.le).measure_lt_top.ne
  set V : ℝ := (volume (pathDomain u)).toReal with hV
  have hVpos : 0 < V := ENNReal.toReal_pos hpos.ne' hfin
  refine ⟨Real.sqrt (Real.pi / V), (Real.sqrt_pos.2 (div_pos Real.pi_pos hVpos)).ne', ?_⟩
  rw [Measure.addHaar_smul, Complex.finrank_real_complex, Real.sq_sqrt (div_pos Real.pi_pos hVpos).le,
    abs_of_pos (div_pos Real.pi_pos hVpos), ← ENNReal.ofReal_toReal hfin, ← hV,
    ← ENNReal.ofReal_mul (div_pos Real.pi_pos hVpos).le, div_mul_cancel₀ _ hVpos.ne']

end SemialgMoments.Path

end
end
