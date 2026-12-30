module

public import SemialgMoments.New.FilteredJets

/-!
# The tame case with the variable count (the filtered principal parts lemma)

* `logCount`: **a power of a logarithm costs one variable each**:
  `∫_box (log m)^k h ∈ 𝒮_{N+k}` for semialgebraic `m > 0` and `h` in `N` variables.  This is the
  proof of `Problem26.ThmZ.logPeriodClaim`, keeping track of the number of variables.
* `tameFilt`: a tame chart integral `∫_box y^{wa+b} u^w v` (`a, b ≥ 0`) is holomorphic near `0`
  and its coefficient of `w^k` lies in `𝒮_{N+k}`: `FiltRep N`.  This is the proof of
  `Problem26.ThmZ.tameClaim` with the same count.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Rect
  OAI.NumberTheory.Transcendence.Geo Problem26.ThmZ MeasureTheory Set Filter Topology Polynomial
open scoped Nat

/-- A power of a logarithm costs one variable each: `∫_box (log m)^k h ∈ 𝒮_{N+k}`. -/
theorem logCount (N k : ℕ) (m h : BoxSpace N → ℝ) (hm : SA ∅ m) (hh : SA ∅ h)
    (hpos : ∀ x ∈ (box : Set (BoxSpace N)), 0 < m x)
    (hi : IntegrableOn (fun x => Real.log (m x) ^ k * h x) box) :
    ((∫ x in box, Real.log (m x) ^ k * h x : ℝ) : ℂ) ∈ saSpan (N + k) := by
  have hint : Integrable (Gp (k := k) m h) ((volume : Measure (BoxSpace N)).prod volume) := by
    rw [integrable_prod_iff (measurable_Gp hm hh).aestronglyMeasurable]
    refine ⟨Eventually.of_forall (Gp_slice_integrable hpos), ?_⟩
    simp_rw [Gp_slice_norm hpos]
    exact (integrable_indicator_iff open_box.measurableSet).2 hi.norm
  have hval : ∫ p, Gp (k := k) m h p ∂((volume : Measure (BoxSpace N)).prod volume) =
      ∫ x in box, Real.log (m x) ^ k * h x := by
    rw [integral_prod _ hint]
    simp_rw [Gp_slice_integral hpos]
    exact integral_indicator open_box.measurableSet
  have hGs : Integrable (Gs (k := k) m h) := by
    rw [Gs_eq]
    exact ((KZ.splitCoords_mp N k).integrable_comp_emb
      (KZ.splitCoords N k).measurableEmbedding).2 hint
  have hGv : ∫ z, Gs (k := k) m h z = ∫ x in box, Real.log (m x) ^ k * h x := by
    rw [Gs_eq, ← hval]
    exact (KZ.splitCoords_mp N k).integral_comp' (Gp m h)
  exact ofReal_mem_saSpan ⟨Gs (k := k) m h, sa_Gs hm hh, hGs, hGv⟩

/-- Tame integrals (all `b ≥ 0`) with the variable count: level `N`. -/
def TameFilt (N : ℕ) : Prop :=
  ∀ (a b : Fin N → ℤ) (u v : BoxSpace N → ℝ) (w₀ : ℝ), 0 ≤ a → 0 ≤ b →
    ContinuousOn u tile → ContinuousOn v tile → (∀ y ∈ tile, 0 < u y) →
    (∃ U, SA ∅ U ∧ EqOn u U box) → (∃ V, SA ∅ V ∧ EqOn v V box) → 0 < w₀ →
    FiltRep N w₀ (fun w => ((∫ y in box, mono (cexp a b w) y * Kf u v w y : ℝ) : ℂ))

theorem tameFilt (N : ℕ) : TameFilt N := by
  intro a b u v w₀ ha hb hu hv hpos ⟨U, hUsa, hU⟩ ⟨V, hVsa, hV⟩ _hw₀
  have hUm := sa_measurable hUsa
  have hVm := sa_measurable hVsa
  have hLm : Measurable (tL a U) :=
    Real.measurable_log.comp ((sa_measurable (sa_laur a)).mul hUm)
  have hFm : Measurable (tF b V) :=
    Complex.measurable_ofReal.comp ((sa_measurable (sa_laur b)).mul hVm)
  set A : ℝ := 1 + ∑ i, (a i : ℝ) with hA_def
  have hai : ∀ i, (0:ℝ) ≤ a i := fun i => by exact_mod_cast ha i
  have hA : ∀ i, (a i : ℝ) ≤ A := fun i => by
    have := Finset.single_le_sum (fun j _ => hai j) (Finset.mem_univ i)
    rw [hA_def]; linarith
  have hApos : 0 < A := by
    have := Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => hai j)
    rw [hA_def]; linarith
  set δ : ℝ := (2 * A)⁻¹ with hδ_def
  have hδ : 0 < δ := by positivity
  have hδA : δ * A = 1 / 2 := by rw [hδ_def]; field_simp
  have hexp : ∀ s : ℝ, -δ < s → ∀ i, -1 < s * a i + b i := by
    intro s hs i
    have hbi : (0:ℝ) ≤ b i := by exact_mod_cast hb i
    have h1 : δ * a i ≤ 1 / 2 := hδA ▸ mul_le_mul_of_nonneg_left (hA i) hδ.le
    nlinarith [mul_nonneg (le_of_lt (by linarith : 0 < s + δ)) (hai i)]
  set μ : Measure (BoxSpace N) := volume.restrict box with hμ
  have hint : ∀ s : ℝ, -δ < s →
      Integrable (fun y => Real.exp (s * tL a U y) * ‖tF b V y‖) μ :=
    fun s hs => tame_integrable hu hv hpos hUm hVm hU hV (hexp s hs)
  set F : ℝ → ℂ := fun w => Port.expInt μ (tL a U) (tF b V) (w:ℂ) with hF_def
  have hFeq : ∀ w : ℝ, F w = ((∫ y in box, mono (cexp a b w) y * Kf u v w y : ℝ) : ℂ) := by
    intro w
    simp only [hF_def, Port.expInt, hμ]
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun open_box.measurableSet fun y hy => ?_
    rw [← tame_identity hU hV hpos hy w, tF]
    push_cast
    rfl
  refine ⟨1, F, by simp, ?_, ?_, fun w _ => by
    simp only [Polynomial.map_one, eval_one, one_mul]; exact (hFeq w).symm⟩
  · have hd := Port.expInt_differentiableOn (μ := μ) hLm hFm.aestronglyMeasurable
      (s₀ := -δ) hint
    intro w hw
    have hopen : IsOpen {z : ℂ | -δ < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hw' : (w:ℂ) ∈ {z : ℂ | -δ < z.re} := by
      simp only [mem_ofPred_eq, Complex.ofReal_re]; linarith [mem_Ioi.mp hw]
    have ha' : AnalyticAt ℂ (Port.expInt μ (tL a U) (tF b V)) (w:ℂ) :=
      hd.analyticAt (hopen.mem_nhds hw')
    exact (ha'.restrictScalars (𝕜 := ℝ)).comp (Complex.ofRealCLM.analyticAt w)
  · have hplus := hint (δ / 2) (by linarith)
    have hminus := hint (-(δ / 2)) (by linarith)
    set c : ℕ → ℂ := fun k => ∫ x, ((tL a U x : ℂ) ^ k / k !) * tF b V x ∂μ with hc_def
    have hHS : ∀ w : ℝ, |w| < δ / 2 → Port.HasSumAt (PowerSeries.mk c) (w:ℂ) (F w) := by
      intro w hw
      exact Port.expInt_hasSumAt hLm hFm.aestronglyMeasurable hplus hminus
        (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hw)
    have hc : ∀ k, c k ∈ saSpan (N + k) := by
      intro k
      have hi := Port.integrable_pow_mul hLm hFm.aestronglyMeasurable (δ := δ / 2)
        (by positivity) hplus hminus k
      set r : BoxSpace N → ℝ := fun x => Real.log (laur a x * U x) ^ k * (laur b x * V x)
        with hr_def
      have hk : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hpt : ∀ x, ((tL a U x : ℂ) ^ k / k !) * tF b V x =
          (((k ! : ℝ)⁻¹ * r x : ℝ) : ℂ) := by
        intro x; simp only [hr_def, tL, tF]; push_cast; ring
      have hi' : Integrable (fun x => (((k ! : ℝ)⁻¹ * r x : ℝ) : ℂ)) μ :=
        hi.congr (Eventually.of_forall hpt)
      have hri : IntegrableOn r box := by
        have h3 := hi'.re
        simp only [RCLike.re_to_complex, Complex.ofReal_re] at h3
        refine (h3.const_mul (k ! : ℝ)).congr (Eventually.of_forall fun x => ?_)
        simp only
        rw [mul_inv_cancel_left₀ hk]
      have hcr : c k = (((k ! : ℚ)⁻¹ : ℚ) : ℂ) * ((∫ x in box, r x : ℝ) : ℂ) := by
        calc c k = ∫ x, (((k ! : ℝ)⁻¹ * r x : ℝ) : ℂ) ∂μ :=
              integral_congr_ae (Eventually.of_forall hpt)
          _ = _ := by rw [integral_complex_ofReal, integral_const_mul]; push_cast; rfl
      rw [hcr]
      have hmpos : ∀ x ∈ (box : Set (BoxSpace N)), 0 < laur a x * U x := fun x hx =>
        mul_pos (laur_pos a hx) (by rw [← hU hx]; exact hpos x (box_sub_tile hx))
      have hla := sa_laur a
      have hlb := sa_laur b
      exact qbar_mul_mem_saSpan (ratCast_mem_Qbar _)
        (logCount N k (fun x => laur a x * U x) (fun x => laur b x * V x) (by sadef) (by sadef)
          hmpos hri)
    refine FiltJets.of_hasSum N (r := δ / 4) (by positivity) (fun w hw0 hw1 => ?_) ?_ hc
    · have h := (hHS w (by rw [abs_of_pos hw0]; linarith)).2
      simpa [PowerSeries.coeff_mk] using h
    · have h := (hHS (δ / 4) (by rw [abs_of_pos (by positivity)]; linarith)).1
      simpa [PowerSeries.coeff_mk, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hδ] using h

end SemialgMoments

end
end
