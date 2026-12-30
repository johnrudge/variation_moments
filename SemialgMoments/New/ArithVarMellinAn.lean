module

public import SemialgMoments.New.ArithVarDefs
public import SemialgMoments.New.FiltVarMellinRep
public import Mathlib.Analysis.MellinTransform

/-!
# Arithmetic variation: the analytic half of Proposition 3.2

The truncated Mellin transform of a function with a finite log-power approximant at `0+`
continues to `H / D₂` on `(0, ∞)` and its polar part at `w = 0` reads off the coefficients at
exponent `β` (`mellinSide_of_expansion`).
-/

@[expose] public section
noncomputable section

namespace SemialgMoments.ArithVar

open Complex Filter Topology Set MeasureTheory Asymptotics
open SemialgMoments.FiltVar

/-! ## The numerators `N_l(s) = s^{l+1} ∫_0^ε r^{s-1} (log r)^l dr` -/

/-- `mel_N ε l s = s^{l+1} ∫_0^ε r^{s-1} (log r)^l dr` for `s > 0`, defined (and analytic) for all
real `s`. -/
def mel_N (ε : ℝ) : ℕ → ℝ → ℝ
  | 0, s => Real.exp (Real.log ε * s)
  | l + 1, s => Real.exp (Real.log ε * s) * Real.log ε ^ (l + 1) * s ^ (l + 1)
      - ((l : ℝ) + 1) * mel_N ε l s

theorem mel_N_analytic (ε : ℝ) : ∀ (l : ℕ) (s : ℝ), AnalyticAt ℝ (mel_N ε l) s
  | 0, s => by
    show AnalyticAt ℝ (fun s : ℝ => Real.exp (Real.log ε * s)) s
    exact analyticAt_rexp.comp (analyticAt_const.mul analyticAt_id)
  | l + 1, s => by
    show AnalyticAt ℝ (fun s : ℝ => Real.exp (Real.log ε * s) * Real.log ε ^ (l + 1) * s ^ (l + 1)
      - ((l : ℝ) + 1) * mel_N ε l s) s
    exact (((analyticAt_rexp.comp (analyticAt_const.mul analyticAt_id)).mul analyticAt_const).mul
      (analyticAt_id.pow _)).sub (analyticAt_const.mul (mel_N_analytic ε l s))

theorem mel_N_eq {ε : ℝ} (hε : 0 < ε) : ∀ (l : ℕ) {s : ℝ}, 0 < s →
    s ^ (l + 1) * mellinJ ε s l = mel_N ε l s
  | 0, s, hs => by
    rw [mellinJ_zero hs, mel_N, Real.rpow_def_of_pos hε]
    field_simp
    ring
  | l + 1, s, hs => by
    rw [mellinJ_succ hε hs, mel_N, ← mel_N_eq hε l hs, Real.rpow_def_of_pos hε]
    field_simp
    ring

theorem mel_mellinJ_one : ∀ (l : ℕ) {w : ℝ}, 0 < w →
    mellinJ 1 w l = (-1) ^ l * (l.factorial : ℝ) / w ^ (l + 1)
  | 0, w, hw => by simp [mellinJ_zero hw]
  | l + 1, w, hw => by
    rw [mellinJ_succ one_pos hw, mel_mellinJ_one l hw, Nat.factorial_succ]
    push_cast
    simp only [Real.log_one, Real.one_rpow]
    field_simp
    ring

theorem mel_polar_bound {ε : ℝ} (hε : 0 < ε) (l : ℕ) :
    (fun w : ℝ => ((mellinJ ε w l : ℝ) : ℂ) - (-1) ^ l * (l.factorial : ℂ) / (w : ℂ) ^ (l + 1))
      =O[𝓝[>] (0 : ℝ)] fun _ : ℝ => (1 : ℝ) := by
  set m := min 1 ε with hm
  set M := max 1 ε with hM
  have hm0 : 0 < m := lt_min one_pos hε
  set B := |Real.log m| + |Real.log M| with hB
  refine IsBigO.of_bound (m⁻¹ * B ^ l * |ε - 1|) ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with w hw
  have h1 : ((mellinJ ε w l : ℝ) : ℂ) - (-1) ^ l * (l.factorial : ℂ) / (w : ℂ) ^ (l + 1)
      = ((mellinJ ε w l - mellinJ 1 w l : ℝ) : ℂ) := by
    rw [mel_mellinJ_one l hw.1]; push_cast; ring
  have h2 : mellinJ ε w l - mellinJ 1 w l = ∫ t in (1 : ℝ)..ε, t ^ (w - 1) * Real.log t ^ l := by
    unfold mellinJ
    exact intervalIntegral.integral_interval_sub_left (intervalIntegrable_mellin hε.le hw.1 l)
      (intervalIntegrable_mellin zero_le_one hw.1 l)
  rw [h1, Complex.norm_real, h2, norm_one, mul_one]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
  rw [uIoc, ← hm, ← hM] at ht
  have ht0 : 0 < t := hm0.trans ht.1
  have hlog : |Real.log t| ≤ B := by
    have h3 : Real.log m ≤ Real.log t := Real.log_le_log hm0 ht.1.le
    have h4 : Real.log t ≤ Real.log M := Real.log_le_log ht0 ht.2
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (Real.log m), abs_nonneg (Real.log M)]
    · linarith [le_abs_self (Real.log M), abs_nonneg (Real.log m)]
  have hpow : t ^ (w - 1) ≤ m⁻¹ := by
    have hm1 : (1 : ℝ) ≤ m⁻¹ := (one_le_inv₀ hm0).2 (min_le_left _ _)
    rcases le_total t 1 with h | h
    · calc t ^ (w - 1) ≤ t ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge ht0 h (by linarith [hw.1])
        _ = t⁻¹ := Real.rpow_neg_one t
        _ ≤ m⁻¹ := inv_anti₀ hm0 ht.1.le
    · exact (Real.rpow_le_one_of_one_le_of_nonpos h (by linarith [hw.2])).trans hm1
  rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos ht0 _)]
  exact mul_le_mul hpow (pow_le_pow_left₀ (abs_nonneg _) hlog l) (by positivity)
    (inv_nonneg.2 hm0.le)

/-! ## The remainder -/

theorem mel_rem (R : ℝ → ℂ) (β' : ℝ) {η : ℝ} (ε : ℝ)
    (hloc : LocallyIntegrableOn
      ((Ioo (0 : ℝ) ε).indicator fun r : ℝ => ((r ^ (-β') : ℝ) : ℂ) * R r) (Ioi 0))
    (hR : R =O[𝓝[>] (0 : ℝ)] fun r : ℝ => r ^ (β' + η)) :
    ∃ Rem : ℝ → ℂ, (∀ w : ℝ, -η < w → AnalyticAt ℝ Rem w) ∧ ∀ w : ℝ, -η < w →
      IntegrableOn (fun r : ℝ => ((r ^ (w - β' - 1) : ℝ) : ℂ) * R r) (Ioo (0 : ℝ) ε) ∧
      Rem w = ∫ r in Ioo (0 : ℝ) ε, ((r ^ (w - β' - 1) : ℝ) : ℂ) * R r := by
  set g : ℝ → ℂ := fun r : ℝ => ((r ^ (-β') : ℝ) : ℂ) * R r with hg
  set f : ℝ → ℂ := (Ioo (0 : ℝ) ε).indicator g with hf
  have hbot : f =O[𝓝[>] (0 : ℝ)] (· ^ (-(-η))) := by
    have h0 : (fun r : ℝ => ((r ^ (-β') : ℝ) : ℂ)) =O[𝓝[>] (0 : ℝ)] fun r : ℝ => r ^ (-β') :=
      isBigO_of_le _ fun r => by rw [Complex.norm_real]
    have h1 := h0.mul hR
    have h2 : f =O[𝓝[>] (0 : ℝ)] g := by
      refine isBigO_of_le _ fun r => ?_
      rw [hf]
      by_cases hr : r ∈ Ioo (0 : ℝ) ε
      · rw [indicator_of_mem hr]
      · rw [indicator_of_notMem hr, norm_zero]; exact norm_nonneg _
    refine (h2.trans h1).congr' EventuallyEq.rfl ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [← Real.rpow_add hr]
    congr 1; ring
  have htop : ∀ a : ℝ, f =O[atTop] (· ^ (-a)) := by
    intro a
    have : f =ᶠ[atTop] fun _ => (0 : ℂ) := by
      filter_upwards [eventually_gt_atTop ε] with r hr
      exact indicator_of_notMem (fun h => absurd h.2 (not_lt.2 hr.le)) _
    exact this.trans_isBigO (isBigO_zero _ _)
  have hdiff : ∀ s : ℂ, -η < s.re → DifferentiableAt ℂ (mellin f) s := fun s hs =>
    mellin_differentiableAt_of_isBigO_rpow hloc (htop (s.re + 1)) (lt_add_one _) hbot hs
  have hopen : IsOpen {s : ℂ | -η < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hdo : DifferentiableOn ℂ (mellin f) {s : ℂ | -η < s.re} := fun s hs =>
    (hdiff s hs).differentiableWithinAt
  have hpt : ∀ (w : ℝ) (t : ℝ), t ∈ Ioo (0 : ℝ) ε →
      (t : ℂ) ^ ((w : ℂ) - 1) • f t = ((t ^ (w - β' - 1) : ℝ) : ℂ) * R t := by
    intro w t ht
    rw [hf, indicator_of_mem ht, hg, smul_eq_mul]
    have e1 : (t : ℂ) ^ ((w : ℂ) - 1) = ((t ^ (w - 1) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow ht.1.le]; push_cast; rfl
    have e2 : t ^ (w - β' - 1) = t ^ (w - 1) * t ^ (-β') := by
      rw [← Real.rpow_add ht.1]; congr 1; ring
    rw [e1, e2]; push_cast; ring
  refine ⟨fun w : ℝ => mellin f (w : ℂ), fun w hw => ?_, fun w hw => ⟨?_, ?_⟩⟩
  · have hA : AnalyticAt ℂ (mellin f) (w : ℂ) :=
      hdo.analyticAt (hopen.mem_nhds (by simpa using hw))
    exact hA.restrictScalars.comp (Complex.ofRealCLM.analyticAt w)
  · have hc : MellinConvergent f (w : ℂ) :=
      mellinConvergent_of_isBigO_rpow hloc (htop (w + 1)) (by simp) hbot (by simpa using hw)
    exact (hc.mono_set Ioo_subset_Ioi_self).congr_fun (fun t ht => hpt w t ht) measurableSet_Ioo
  · show mellin f (w : ℂ) = _
    rw [mellin]
    have e : ∀ t : ℝ, (t : ℂ) ^ ((w : ℂ) - 1) • f t
        = (Ioo (0 : ℝ) ε).indicator (fun t : ℝ => ((t ^ (w - β' - 1) : ℝ) : ℂ) * R t) t := by
      intro t
      by_cases ht : t ∈ Ioo (0 : ℝ) ε
      · rw [indicator_of_mem ht, hpt w t ht]
      · rw [indicator_of_notMem ht, hf, indicator_of_notMem ht, smul_zero]
    simp_rw [e]
    rw [setIntegral_indicator measurableSet_Ioo]
    congr 2
    ext t; simp only [mem_inter_iff, mem_Ioi, mem_Ioo]; tauto

/-- The monomial `a r^{b} (log r)^l`. -/
def mel_mono (a : ℚ × ℕ → ℂ) (p : ℚ × ℕ) (r : ℝ) : ℂ :=
  a p * ((r ^ ((p.1 : ℚ) : ℝ) : ℝ) : ℂ) * ((Real.log r : ℝ) : ℂ) ^ p.2

theorem mel_mono_continuousOn (a : ℚ × ℕ → ℂ) (p : ℚ × ℕ) :
    ContinuousOn (mel_mono a p) (Ioi 0) := fun r hr => by
  have hr0 : r ≠ 0 := (show (0 : ℝ) < r from hr).ne'
  have h1 : ContinuousAt (fun r : ℝ => ((r ^ ((p.1 : ℚ) : ℝ) : ℝ) : ℂ)) r :=
    Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_rpow_const _ _ (Or.inl hr0))
  have h2 : ContinuousAt (fun r : ℝ => ((Real.log r : ℝ) : ℂ)) r :=
    Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_log hr0)
  exact ((continuousAt_const.mul h1).mul (h2.pow _)).continuousWithinAt

theorem mel_locInt (P : ℝ → ℂ) (S : ℝ → ℂ) (hS : ContinuousOn S (Ioi 0)) (β' : ℝ) (ε : ℝ) (L : ℕ)
    (hmeas : AEStronglyMeasurable P (volume.restrict (Ioo (0 : ℝ) ε)))
    (hint : IntegrableOn (fun r : ℝ => r ^ L * ‖P r‖) (Ioo (0 : ℝ) ε)) :
    LocallyIntegrableOn
      ((Ioo (0 : ℝ) ε).indicator fun r : ℝ => ((r ^ (-β') : ℝ) : ℂ) * (P r - S r)) (Ioi 0) := by
  rw [locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed]
  intro k hk hkc
  rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
    Measure.restrict_restrict measurableSet_Ioo]
  have hkm : MeasurableSet (Ioo (0 : ℝ) ε ∩ k) := measurableSet_Ioo.inter hkc.measurableSet
  have hpc : ContinuousOn (fun r : ℝ => ((r ^ (-β') : ℝ) : ℂ)) (Ioi 0) := fun r hr =>
    (Complex.continuous_ofReal.continuousAt.comp
      (Real.continuousAt_rpow_const _ _ (Or.inl (show (0 : ℝ) < r from hr).ne'))).continuousWithinAt
  have h2 : IntegrableOn (fun r : ℝ => ((r ^ (-β') : ℝ) : ℂ) * S r) (Ioo (0 : ℝ) ε ∩ k) :=
    (((hpc.mul hS).mono hk).integrableOn_compact hkc).mono_set inter_subset_right
  have hbc : ContinuousOn (fun r : ℝ => r ^ (-β') * (r ^ L)⁻¹) k := fun r hr => by
    have hr0 : r ≠ 0 := (show (0 : ℝ) < r from hk hr).ne'
    exact ((Real.continuousAt_rpow_const _ _ (Or.inl hr0)).mul
      ((continuousAt_id.pow L).inv₀ (pow_ne_zero _ hr0))).continuousWithinAt
  obtain ⟨M, hM⟩ := hkc.exists_bound_of_continuousOn hbc
  have h1 : IntegrableOn (fun r : ℝ => ((r ^ (-β') : ℝ) : ℂ) * P r) (Ioo (0 : ℝ) ε ∩ k) := by
    refine Integrable.mono' ((hint.mono_set inter_subset_left).const_mul M) ?_ ?_
    · exact ((Complex.measurable_ofReal.comp
        (measurable_id.pow_const _)).aestronglyMeasurable).mul (hmeas.mono_set inter_subset_left)
    · filter_upwards [ae_restrict_mem hkm] with r hr
      have hr0 : 0 < r := hr.1.1
      have hb := hM r hr.2
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)] at hb
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hr0 _)]
      calc r ^ (-β') * ‖P r‖ = r ^ (-β') * (r ^ L)⁻¹ * (r ^ L * ‖P r‖) := by
            field_simp
        _ ≤ M * (r ^ L * ‖P r‖) := mul_le_mul_of_nonneg_right hb (by positivity)
  exact (h1.sub h2).congr (Eventually.of_forall fun r => by simp only [Pi.sub_apply]; ring)

theorem mel_integral_mono {ε : ℝ} (hε : 0 < ε) {s : ℝ} (hs : 0 < s) (l : ℕ) :
    IntegrableOn (fun r : ℝ => ((r ^ (s - 1) * Real.log r ^ l : ℝ) : ℂ)) (Ioo (0 : ℝ) ε) ∧
    ∫ r in Ioo (0 : ℝ) ε, ((r ^ (s - 1) * Real.log r ^ l : ℝ) : ℂ) = ((mellinJ ε s l : ℝ) : ℂ) := by
  have h := intervalIntegrable_mellin hε.le hs l
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hε.le] at h
  refine ⟨(h.mono_set Ioo_subset_Ioc_self).ofReal, ?_⟩
  have e := integral_ofReal (𝕜 := ℂ) (μ := volume.restrict (Ioo (0 : ℝ) ε))
    (f := fun r : ℝ => r ^ (s - 1) * Real.log r ^ l)
  refine e.trans ?_
  rw [mellinJ, intervalIntegral.integral_of_le hε.le, integral_Ioc_eq_integral_Ioo]
  rfl

theorem mel_ofReal_an {g : ℝ → ℝ} {w : ℝ} (h : AnalyticAt ℝ g w) :
    AnalyticAt ℝ (fun w : ℝ => ((g w : ℝ) : ℂ)) w :=
  (Complex.ofRealCLM.analyticAt _).comp h

/-- **The analytic half of Proposition 3.2.** -/
theorem mellinSide_of_expansion (P : ℝ → ℂ) (T : Finset (ℚ × ℕ)) (a : ℚ × ℕ → ℂ) (β : ℚ)
    {η : ℝ} (hη : 0 < η) (J : ℕ) (hJ : ∀ p ∈ T, p.2 ≤ J)
    (hexp : (fun r : ℝ => P r - ∑ p ∈ T, a p * ((r ^ ((p.1 : ℚ) : ℝ) : ℝ) : ℂ) * ((Real.log r : ℝ) : ℂ) ^ p.2)
        =O[𝓝[>] (0 : ℝ)] fun r : ℝ => r ^ ((β : ℝ) + η)) :
    MellinSide P β (fun j => if (β, j) ∈ T then a (β, j) else 0) J := by
  classical
  intro ε L hε hmeas hint
  have hloc := mel_locInt P (fun r => ∑ p ∈ T, mel_mono a p r)
    (continuousOn_finsetSum _ fun p _ => mel_mono_continuousOn a p) (β : ℝ) ε L hmeas hint
  obtain ⟨Rem, hRan, hRint⟩ := mel_rem (fun r => P r - ∑ p ∈ T, mel_mono a p r) (β : ℝ) ε hloc hexp
  let c : ℚ × ℕ → ℚ := fun p => p.1 - β
  let Teq : Finset (ℚ × ℕ) := T.filter fun p => p.1 = β
  let Tne : Finset (ℚ × ℕ) := T.filter fun p => ¬ p.1 = β
  let Dr : ℝ → ℝ := fun w => ∏ p ∈ Tne, (w + (c p : ℝ)) ^ (p.2 + 1)
  let D₂ : Polynomial ℚ := ∏ p ∈ Tne, (Polynomial.X + Polynomial.C (c p)) ^ (p.2 + 1)
  let Fne : ℝ → ℂ := fun w => ∑ p ∈ Tne,
    a p * ((mel_N ε p.2 (w + (c p : ℝ)) * ∏ q ∈ Tne.erase p, (w + (c q : ℝ)) ^ (q.2 + 1) : ℝ) : ℂ)
  let H : ℝ → ℂ := fun w => ((Dr w : ℝ) : ℂ) * Rem w + Fne w
    + ((Dr w : ℝ) : ℂ) * ∑ p ∈ Teq, a p * ((mellinJ ε w p.2 : ℝ) : ℂ)
  have hD : ∀ w : ℝ, (D₂.map (algebraMap ℚ ℂ)).eval (w : ℂ) = ((Dr w : ℝ) : ℂ) := by
    intro w
    simp [D₂, Dr, Polynomial.eval_prod, Polynomial.map_prod]
  have hcne : ∀ p ∈ Tne, c p ≠ 0 := fun p hp =>
    sub_ne_zero.2 (Finset.mem_filter.1 hp).2
  have hceq : ∀ p ∈ Teq, c p = 0 := fun p hp =>
    sub_eq_zero.2 (Finset.mem_filter.1 hp).2
  have hDr0 : Dr 0 ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 fun p hp => pow_ne_zero _ ?_
    rw [zero_add]
    exact_mod_cast hcne p hp
  have hDrA : ∀ w : ℝ, AnalyticAt ℝ Dr w := fun w =>
    Finset.analyticAt_fun_prod _ fun p _ => (analyticAt_id.add analyticAt_const).pow _
  have hFneA : ∀ w : ℝ, AnalyticAt ℝ Fne w := fun w =>
    Finset.analyticAt_fun_sum _ fun p _ => analyticAt_const.mul (mel_ofReal_an
      (((mel_N_analytic ε p.2 _).comp (analyticAt_id.add analyticAt_const)).mul
        (Finset.analyticAt_fun_prod _ fun q _ => (analyticAt_id.add analyticAt_const).pow _)))
  refine ⟨1 + ∑ p ∈ T, |(c p : ℝ)|, D₂, H, ?_, ?_, ?_, ?_⟩
  · rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
    refine Finset.prod_ne_zero_iff.2 fun p hp => ?_
    simpa using hcne p hp
  · intro w hw
    have hw0 : (0 : ℝ) < w := hw
    exact (((mel_ofReal_an (hDrA w)).mul (hRan w (by linarith))).add (hFneA w)).add
      ((mel_ofReal_an (hDrA w)).mul (Finset.analyticAt_fun_sum _ fun p _ =>
        analyticAt_const.mul (mel_ofReal_an (analyticAt_mellinJ hε p.2 hw0))))
  · intro w hw
    have hsum0 : (0 : ℝ) ≤ ∑ p ∈ T, |(c p : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hw0 : (0 : ℝ) < w := by linarith
    have hpos : ∀ p ∈ T, 0 < w + (c p : ℝ) := by
      intro p hp
      have h1 : |(c p : ℝ)| ≤ ∑ p ∈ T, |(c p : ℝ)| :=
        Finset.single_le_sum (f := fun p => |(c p : ℝ)|) (fun _ _ => abs_nonneg _) hp
      linarith [neg_abs_le (c p : ℝ)]
    have hsplit : mellinTr P β ε w
        = Rem w + ∑ p ∈ T, a p * ((mellinJ ε (w + (c p : ℝ)) p.2 : ℝ) : ℂ) := by
      rw [(hRint w (by linarith)).2, mellinTr]
      have hpt : ∀ r ∈ Ioo (0 : ℝ) ε, ((r ^ (w - (β : ℝ) - 1) : ℝ) : ℂ) * P r
          = ((r ^ (w - (β : ℝ) - 1) : ℝ) : ℂ) * (P r - ∑ p ∈ T, mel_mono a p r)
            + ∑ p ∈ T, a p * ((r ^ (w + (c p : ℝ) - 1) * Real.log r ^ p.2 : ℝ) : ℂ) := by
        intro r hr
        have e : ∀ p ∈ T, a p * ((r ^ (w + (c p : ℝ) - 1) * Real.log r ^ p.2 : ℝ) : ℂ)
            = ((r ^ (w - (β : ℝ) - 1) : ℝ) : ℂ) * mel_mono a p r := by
          intro p _
          have e1 : r ^ (w + (c p : ℝ) - 1) = r ^ (w - (β : ℝ) - 1) * r ^ ((p.1 : ℚ) : ℝ) := by
            rw [← Real.rpow_add hr.1]; congr 1; simp only [c]; push_cast; ring
          rw [e1, mel_mono]; push_cast; ring
        rw [Finset.sum_congr rfl e, ← Finset.mul_sum]; ring
      have hi : ∀ p ∈ T, Integrable
          (fun r : ℝ => a p * ((r ^ (w + (c p : ℝ) - 1) * Real.log r ^ p.2 : ℝ) : ℂ))
          (volume.restrict (Ioo (0 : ℝ) ε)) := fun p hp =>
        (mel_integral_mono hε (hpos p hp) p.2).1.const_mul _
      rw [setIntegral_congr_fun measurableSet_Ioo hpt,
        integral_add (hRint w (by linarith)).1 (integrable_finsetSum _ hi),
        integral_finsetSum _ hi]
      congr 1
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [integral_const_mul, (mel_integral_mono hε (hpos p hp) p.2).2]
    rw [hD, hsplit, ← Finset.sum_filter_add_sum_filter_not T (fun p => p.1 = β)]
    show ((Dr w : ℝ) : ℂ) * (Rem w + (∑ p ∈ Teq, a p * ((mellinJ ε (w + (c p : ℝ)) p.2 : ℝ) : ℂ)
        + ∑ p ∈ Tne, a p * ((mellinJ ε (w + (c p : ℝ)) p.2 : ℝ) : ℂ)))
      = ((Dr w : ℝ) : ℂ) * Rem w + Fne w
        + ((Dr w : ℝ) : ℂ) * ∑ p ∈ Teq, a p * ((mellinJ ε w p.2 : ℝ) : ℂ)
    have e1 : ∑ p ∈ Teq, a p * ((mellinJ ε (w + (c p : ℝ)) p.2 : ℝ) : ℂ)
        = ∑ p ∈ Teq, a p * ((mellinJ ε w p.2 : ℝ) : ℂ) :=
      Finset.sum_congr rfl fun p hp => by rw [hceq p hp]; simp
    have e2 : ((Dr w : ℝ) : ℂ) * ∑ p ∈ Tne, a p * ((mellinJ ε (w + (c p : ℝ)) p.2 : ℝ) : ℂ)
        = Fne w := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      have e3 : Dr w * mellinJ ε (w + (c p : ℝ)) p.2 = mel_N ε p.2 (w + (c p : ℝ))
          * ∏ q ∈ Tne.erase p, (w + (c q : ℝ)) ^ (q.2 + 1) := by
        rw [← mel_N_eq hε p.2 (hpos p (Finset.mem_filter.1 hp).1),
          show Dr w = _ from (Finset.mul_prod_erase Tne
            (fun q => (w + (c q : ℝ)) ^ (q.2 + 1)) hp).symm]
        ring
      rw [← e3]; push_cast; ring
    rw [e1, ← e2]; ring
  · have hDrc : ContinuousAt Dr 0 := (hDrA 0).continuousAt
    have hne : ∀ᶠ w in 𝓝[>] (0 : ℝ), Dr w ≠ 0 :=
      nhdsWithin_le_nhds (hDrc.eventually_ne hDr0)
    have hG : (fun w : ℝ => (((Dr w : ℝ) : ℂ) * Rem w + Fne w) / ((Dr w : ℝ) : ℂ))
        =O[𝓝[>] (0 : ℝ)] fun _ : ℝ => (1 : ℝ) := by
      have hc : ContinuousAt
          (fun w : ℝ => (((Dr w : ℝ) : ℂ) * Rem w + Fne w) / ((Dr w : ℝ) : ℂ)) 0 := by
        have hDc : ContinuousAt (fun w : ℝ => ((Dr w : ℝ) : ℂ)) 0 :=
          (mel_ofReal_an (hDrA 0)).continuousAt
        exact ((hDc.mul (hRan 0 (by linarith)).continuousAt).add (hFneA 0).continuousAt).div hDc
          (by exact_mod_cast hDr0)
      exact (hc.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℝ
    have hE : (fun w : ℝ => ∑ p ∈ Teq, a p * (((mellinJ ε w p.2 : ℝ) : ℂ)
          - (-1) ^ p.2 * (p.2.factorial : ℂ) / (w : ℂ) ^ (p.2 + 1)))
        =O[𝓝[>] (0 : ℝ)] fun _ : ℝ => (1 : ℝ) :=
      (IsBigO.sum (s := Teq) fun p _ => (mel_polar_bound hε p.2).const_mul_left (a p)).congr_left
        fun w => by simp only [Finset.sum_apply]
    refine (hG.add hE).congr' ?_ EventuallyEq.rfl
    filter_upwards [hne] with w hw
    have hwc : ((Dr w : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hw
    have hTeq : Teq = ((Finset.range (J + 1)).filter fun j => (β, j) ∈ T).image
        fun j => (β, j) := by
      ext ⟨b, j⟩
      simp only [Teq, Finset.mem_filter, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
      constructor
      · rintro ⟨h, rfl⟩
        exact ⟨j, ⟨Nat.lt_succ_of_le (hJ _ h), h⟩, rfl, rfl⟩
      · rintro ⟨j', ⟨_, h⟩, rfl, rfl⟩
        exact ⟨h, rfl⟩
    have hpol : polarPart (fun j => if (β, j) ∈ T then a (β, j) else 0) J w
        = ∑ p ∈ Teq, a p * ((-1) ^ p.2 * (p.2.factorial : ℂ) / (w : ℂ) ^ (p.2 + 1)) := by
      rw [hTeq, Finset.sum_image (fun x _ y _ h => (Prod.mk.inj h).2), Finset.sum_filter, polarPart]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp [mul_div_assoc]
    rw [hD, hpol]
    show _ = (((Dr w : ℝ) : ℂ) * Rem w + Fne w
        + ((Dr w : ℝ) : ℂ) * ∑ p ∈ Teq, a p * ((mellinJ ε w p.2 : ℝ) : ℂ)) / ((Dr w : ℝ) : ℂ) - _
    rw [add_div _ (((Dr w : ℝ) : ℂ) * _), mul_div_cancel_left₀ _ hwc, add_sub_assoc,
      ← Finset.sum_sub_distrib]
    simp only [mul_sub]

end SemialgMoments.ArithVar
