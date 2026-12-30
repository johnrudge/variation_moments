module

public import SemialgMoments.Families.ThmARealise

/-!
# Lemma cauchy

For rationals `0 < a < b`, `K` semialgebraic and absolutely integrable on `[a,b] × ℝ^q`, and
`P(u) = ∫ K(u,x) dx` equal a.e. on `[a,b]` to a function `Pc` holomorphic near `[a,b]`, the Cauchy
integral `G(t) = -∫_a^b Pc(u)/(u-t) du`, `|t| < a`, is the generating function of the single term
with observable `x₁/a` on the slab `0 ≤ x₁ ≤ 1` (density `-K(a/y,x)/y` on `a/b ≤ y ≤ 1`), and its
continuation along every small positive circuit about `a` changes it by `2πi Pc` (`lemma_cauchy`).
-/

@[expose] public section
noncomputable section

open Set Filter Topology MeasureTheory Complex Problem26
open OAI.NumberTheory.Transcendence

namespace SemialgMoments.ArithVar

variable {q : ℕ}

theorem re_integral' {K : (Fin (q + 1) → ℝ) → ℂ} {R : ℝ}
    {a b : ℚ} (hn : Nice (reF (q := q) a b) (reG a b K) R) (ha : 0 < a) (hab : a ≤ b) {P : ℝ → ℂ}
    (hP : ∀ᵐ u ∂(volume.restrict (Icc (a : ℝ) b)), P u = ∫ x, fib K u x) {t : ℂ}
    (ht : ‖t‖ < a) :
    ∫ y, (1 - t * reF (q := q) a b y)⁻¹ * reG a b K y
      = -∫ u in (a : ℝ)..b, P u / ((u : ℂ) - t) := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  set H : ℝ × (Fin q → ℝ) → ℂ := fun z =>
    if (a : ℝ) ≤ z.1 ∧ z.1 ≤ (b : ℝ) then -(K (Fin.cons z.1 z.2) / ((z.1 : ℂ) - t)) else 0 with hH
  have hne : ∀ u : ℝ, (a : ℝ) ≤ u → (u : ℂ) - t ≠ 0 := by
    intro u hu h
    have : ‖t‖ = |u| := by rw [← sub_eq_zero.1 h, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos (ha'.trans_le hu)] at this
    linarith
  have hfun : (fun y => (1 - t * reF (q := q) a b y)⁻¹ * reG a b K y) =
      H ∘ (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (q + 1) => ℝ) 0) := by
    funext y
    simp only [Function.comp_apply, MeasurableEquiv.piFinSuccAbove_apply,
      Fin.insertNthEquiv_zero, Fin.consEquiv_symm_apply, hH, reF, reG, Fin.cons_self_tail]
    split_ifs with h
    · have hy : (y 0 : ℂ) ≠ 0 := by exact_mod_cast (ha'.trans_le h.1).ne'
      have h2 := hne (y 0) h.1
      have h3 : 1 - t * (((y 0)⁻¹ : ℝ) : ℂ) = ((y 0 : ℂ) - t) / (y 0 : ℂ) := by
        push_cast; field_simp
      rw [h3]; push_cast; field_simp
    · simp
  have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (q + 1) => ℝ) 0
  have hbd : ∀ y, ‖(1 - t * reF (q := q) a b y)⁻¹‖ ≤ (1 - (a : ℝ)⁻¹ * ‖t‖)⁻¹ := by
    intro y
    have h1 : (a : ℝ)⁻¹ * ‖t‖ < 1 := by rw [inv_mul_lt_iff₀ ha']; simpa using ht
    have h2 : ‖t * reF (q := q) a b y‖ ≤ (a : ℝ)⁻¹ * ‖t‖ := by
      rw [norm_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      unfold reF
      split_ifs with h
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos (ha'.trans_le h.1)]
        exact inv_anti₀ ha' h.1
      · simpa using (inv_pos.2 ha').le
    rw [norm_inv]
    refine inv_anti₀ (by linarith) ?_
    calc 1 - (a : ℝ)⁻¹ * ‖t‖ ≤ ‖(1 : ℂ)‖ - ‖t * reF (q := q) a b y‖ := by rw [norm_one]; linarith
      _ ≤ ‖1 - t * reF (q := q) a b y‖ := norm_sub_norm_le _ _
  have hI : Integrable (fun y => (1 - t * reF (q := q) a b y)⁻¹ * reG a b K y) := by
    refine hn.int_g.bdd_mul ?_ (ae_of_all _ hbd)
    exact ((measurable_const.sub (measurable_const.mul hn.meas_f)).inv).aestronglyMeasurable
  have hHI : Integrable H ((volume : Measure ℝ).prod volume) := by
    rw [hfun] at hI
    exact (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).1 hI
  rw [hfun]
  simp only [Function.comp_def]
  rw [hmp.integral_comp' (f := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (q + 1) => ℝ) 0) H,
    show (volume : Measure (ℝ × (Fin q → ℝ))) = (volume : Measure ℝ).prod volume from rfl,
    integral_prod _ hHI, intervalIntegral.integral_of_le hab', ← integral_Icc_eq_integral_Ioc,
    ← integral_neg, ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).1 hP] with u hu
  simp only [hH, indicator, mem_Icc]
  split_ifs with h
  · rw [integral_neg, integral_div, hu h]; rfl
  · simp


theorem re_nice' {K : (Fin (q + 1) → ℝ) → ℂ} (hK : Geo.SA ∅ K) {a b : ℚ} (ha : 0 < a)
    (hKi : Integrable (fun y : Fin (q + 1) → ℝ => if (a : ℝ) ≤ y 0 ∧ y 0 ≤ b then K y else 0)) :
    Nice (reF (q := q) a b) (reG a b K) ((a : ℝ)⁻¹) := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  refine ⟨by unfold reF; sadef, by unfold reG; sadef, fun y => ?_, ?_⟩
  · unfold reF
    split_ifs with h
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos (ha'.trans_le h.1)]
      exact inv_anti₀ ha' h.1
    · simpa using (inv_pos.2 ha').le
  · have hmeas : Measurable (reG a b K) := measurable_of_sa (by unfold reG; sadef)
    refine (hKi.norm.const_mul ((a : ℝ)⁻¹)).mono' hmeas.aestronglyMeasurable
      (ae_of_all _ fun y => ?_)
    unfold reG
    split_ifs with h1
    · have hy : 0 < y 0 := ha'.trans_le h1.1
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos hy]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ ha' h1.1) (norm_nonneg _)
    · simp

/-- **Lemma cauchy.** -/
theorem lemma_cauchy {a b : ℚ} (ha : 0 < a) (hab : a < b) {K : (Fin (q + 1) → ℝ) → ℂ}
    (hK : Geo.SA ∅ K)
    (hKi : Integrable (fun y : Fin (q + 1) → ℝ => if (a : ℝ) ≤ y 0 ∧ y 0 ≤ b then K y else 0))
    {Pc : ℂ → ℂ} (hPc : ∀ u ∈ Icc (a : ℝ) b, AnalyticAt ℂ Pc (u : ℂ))
    (hP : ∀ᵐ u : ℝ ∂(volume.restrict (Icc (a : ℝ) b)), Pc (u : ℂ) = ∫ x, K (Fin.cons u x)) :
    ∃ hn : Nice (cubeObs (q := q) ((a : ℝ)⁻¹)) (cubeG a b K) ((a : ℝ)⁻¹),
      hn.pair.r = 1 ∧ (∀ y, cubeG a b K y ≠ 0 → 0 ≤ y 0 ∧ y 0 ≤ 1) ∧
      (∀ t : ℂ, ‖t‖ < a → HasSum (fun m => hn.pair.moment m * t ^ m) (cauJ Pc a b t)) ∧
      ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ F : unitInterval → ℂ → ℂ,
        Monodromy.IsContinuation (circA a r) F ∧ F 0 = cauJ Pc a b ∧
        F 1 = fun t => cauJ Pc a b t + 2 * Real.pi * I * Pc t := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hab' : (a : ℝ) < b := by exact_mod_cast hab
  have hre := re_nice' hK ha hKi
  have hn := cube_nice ha hab.le hK hre
  refine ⟨hn, rfl, fun y hy => ?_, fun t ht => ?_, ?_⟩
  · have := cubeG_supp ha (ha.trans hab) hy
    exact ⟨(div_pos ha' (ha'.trans hab')).le.trans this.1, this.2⟩
  · have ht' : (a : ℝ)⁻¹ * ‖t‖ < 1 := by rw [inv_mul_lt_iff₀ ha']; simpa using ht
    have h := BranchClaim.hasSum_nice hre ht'
    rw [re_integral' hre ha hab.le (P := fun u => Pc (u : ℂ)) hP ht] at h
    have hm : ∀ m, hn.pair.moment m = mom (reF (q := q) a b) (reG a b K) m := fun m => by
      rw [Nice.pair_moment, cube_mom ha hab.le K m]
    simp only [hm]
    exact h
  · obtain ⟨U, hU, hUa⟩ := (Metric.eventually_nhds_iff.1 (hPc a ⟨le_rfl, hab'.le⟩).eventually_analyticAt)
    have hlt : 0 < min U ((b : ℝ) - a) := lt_min hU (by linarith)
    filter_upwards [Ioo_mem_nhdsGT hlt] with r hr
    refine exists_cauJ_continuation hab' hr.1 (hr.2.trans_le (min_le_right _ _)) hPc
      fun z hz => hUa ?_
    rw [Complex.dist_eq, hz]
    exact hr.2.trans_le (min_le_left _ _)

end SemialgMoments.ArithVar

end
