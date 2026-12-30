module

public import SemialgMoments.New.ArithVarDefs
public import SemialgMoments.New.BranchClaimOneVar
public import SemialgMoments.AlgThm

/-!
# Arithmetic variation: all branches of two explicit kinds of generating functions

* `varOf_geometric`: a finite sum of geometric sequences has a rational generating function, so
  every difference of two branches vanishes.  Hence `inV_zero`, `varInclusion_zero`:
  `𝒱_0 = {0}` (Theorem A, "dimension zero gives only rational functions").
* `varOf_log_classify`: every difference of two branches of `Σ c t^m/(m+1) = -c log(1-t)/t`
  is `2πi n c / t` with `n ∈ ℤ`.

Both are proved by permanence of functional relations (`chk_perm`).
-/

@[expose] public section
noncomputable section

namespace SemialgMoments.ArithVar

open Complex Filter Topology Set MeasureTheory Problem26

/-- **Permanence of functional relations.** -/
theorem chk_perm {γ : unitInterval → ℂ} (hγ : Continuous γ) {F : unitInterval → ℂ → ℂ}
    (hF : Monodromy.IsContinuation γ F) (Ψ : ℂ → ℂ → ℂ)
    (hΨ : ∀ s, AnalyticAt ℂ (fun t => Ψ t (F s t)) (γ s))
    (h0 : ∀ᶠ t in 𝓝 (γ 0), Ψ t (F 0 t) = 0) : ∀ᶠ t in 𝓝 (γ 1), Ψ t (F 1 t) = 0 := by
  have h1 : Monodromy.IsContinuation γ (fun s t => Ψ t (F s t)) :=
    { analyticAt := hΨ
      locally_eq := fun s => by
        filter_upwards [hF.locally_eq s] with s' hs'
        filter_upwards [hs'] with t ht
        rw [ht] }
  have h2 : Monodromy.IsContinuation γ (fun _ _ => (0 : ℂ)) :=
    { analyticAt := fun _ => analyticAt_const
      locally_eq := fun _ => Eventually.of_forall fun _ => EventuallyEq.rfl }
  exact h1.eventuallyEq hγ h2 (t₀ := 0) h0 1

/-- The sum of the series is analytic on the disc of convergence. -/
theorem chk_analytic {M : ℕ → ℂ} {G : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hG : ∀ t : ℂ, ‖t‖ < ρ → HasSum (fun m => M m * t ^ m) (G t)) :
    AnalyticOnNhd ℂ G (Metric.ball 0 ρ) := by
  refine (BranchClaim.analyticOnNhd_seriesSum_disc hρ fun t ht => (hG t ht).summable).congr
    Metric.isOpen_ball fun t ht => ?_
  exact (hG t (by simpa using ht)).tsum_eq

/-- A relation that holds near `0` holds near every point of the disc of convergence. -/
theorem chk_disc {G R : ℂ → ℂ} {ρ : ℝ} (hG : AnalyticOnNhd ℂ G (Metric.ball 0 ρ))
    (hR : AnalyticOnNhd ℂ R (Metric.ball 0 ρ)) (h0 : ∀ᶠ t in 𝓝 (0 : ℂ), G t = R t)
    {t₀ : ℂ} (ht₀ : ‖t₀‖ < ρ) : ∀ᶠ t in 𝓝 t₀, G t = R t := by
  have hρ : 0 < ρ := (norm_nonneg _).trans_lt ht₀
  have := hG.eqOn_of_preconnected_of_eventuallyEq hR (convex_ball _ _).isPreconnected
    (Metric.mem_ball_self hρ) h0
  exact this.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds (by simpa using ht₀))

/-- Identity theorem along the segment `(0, t₁]`. -/
theorem chk_segment {D : ℂ → ℂ} {t₁ : ℝ}
    (hD : ∀ x : ℝ, 0 < x → x ≤ t₁ → AnalyticAt ℂ D (x : ℂ))
    (h1 : ∀ᶠ t in 𝓝 (t₁ : ℂ), D t = 0) (ht₁ : 0 < t₁) :
    ∀ x : ℝ, 0 < x → x ≤ t₁ → D (x : ℂ) = 0 := by
  have han : AnalyticOnNhd ℝ (fun x : ℝ => D (x : ℂ)) (Ioc 0 t₁) := fun x hx =>
    ((hD x hx.1 hx.2).restrictScalars (𝕜 := ℝ)).comp (Complex.ofRealCLM.analyticAt x)
  have hev : (fun x : ℝ => D (x : ℂ)) =ᶠ[𝓝 t₁] 0 :=
    (Complex.continuous_ofReal.tendsto t₁).eventually h1
  have := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioc
    (right_mem_Ioc.2 ht₁) hev
  exact fun x hx hx' => this ⟨hx, hx'⟩

/-- From vanishing on `(0, t₁]` to the germ at `0+`. -/
theorem chk_germ {t₁ : ℝ} (ht₁ : 0 < t₁) {p : ℝ → Prop} (h : ∀ x : ℝ, 0 < x → x ≤ t₁ → p x) :
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), p t := by
  filter_upwards [Ioc_mem_nhdsGT ht₁] with t ht using h t ht.1 ht.2

/-! ## (A) geometric sequences -/

theorem varOf_geometric {ι : Type*} (s : Finset ι) (f g : ι → ℂ) {Δ : ℝ → ℂ}
    (h : VarOf (fun m => ∑ i ∈ s, f i ^ m * g i) Δ) : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), Δ t = 0 := by
  classical
  obtain ⟨G, ρ, t₀, t₁, γ, γ', F, F', Φ, Φ', hG, ht₀, ht₁, hγ, hγ', h0, h0', h1, h1', hF, hF',
    hF0, hF0', hΦ, hΦ1, hΦ1', hΔ⟩ := h
  have hρ : 0 < ρ := (norm_nonneg _).trans_lt ht₀
  set q : ℂ → ℂ := fun t => ∏ i ∈ s, (1 - f i * t) with hq
  set p : ℂ → ℂ := fun t => ∑ i ∈ s, g i * ∏ k ∈ s.erase i, (1 - f k * t) with hp
  have hqa : ∀ t, AnalyticAt ℂ q t := fun t =>
    Finset.analyticAt_fun_prod _ fun i _ => analyticAt_const.sub (analyticAt_const.mul analyticAt_id)
  have hpa : ∀ t, AnalyticAt ℂ p t := fun t =>
    Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul
      (Finset.analyticAt_fun_prod _ fun k _ =>
        analyticAt_const.sub (analyticAt_const.mul analyticAt_id))
  have hGa := chk_analytic hρ hG
  -- the relation near `0`
  have hnear : ∀ᶠ t in 𝓝 (0 : ℂ), q t * G t = p t := by
    have hsmall : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ i ∈ s, ‖f i * t‖ < 1 := by
      refine (Filter.eventually_all_finset s).2 fun i _ => ?_
      have : ContinuousAt (fun t : ℂ => ‖f i * t‖) 0 := by fun_prop
      exact this.eventually_lt continuousAt_const (by simp)
    filter_upwards [hsmall, Metric.ball_mem_nhds (0 : ℂ) hρ] with t ht htρ
    have hsum : HasSum (fun m => (∑ i ∈ s, f i ^ m * g i) * t ^ m)
        (∑ i ∈ s, g i * (1 - f i * t)⁻¹) := by
      have := hasSum_sum (f := fun i (m : ℕ) => g i * (f i * t) ^ m)
        (a := fun i => g i * (1 - f i * t)⁻¹) (s := s) fun i hi =>
          (hasSum_geometric_of_norm_lt_one (ht i hi)).mul_left (g i)
      refine this.congr_fun fun m => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [(hG t (by simpa using htρ)).unique hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne : 1 - f i * t ≠ 0 := by
      intro h0
      have := ht i hi
      rw [← sub_eq_zero.1 h0] at this
      simp at this
    have : q t = (1 - f i * t) * ∏ k ∈ s.erase i, (1 - f k * t) :=
      (Finset.mul_prod_erase s (fun k => 1 - f k * t) hi).symm
    rw [this]
    field_simp
  have hrel : ∀ᶠ t in 𝓝 t₀, q t * G t = p t :=
    chk_disc (G := fun t => q t * G t) (fun t ht => (hqa t).mul (hGa t ht))
      (fun t _ => hpa t) hnear ht₀
  have key : ∀ {γ : unitInterval → ℂ} {F : unitInterval → ℂ → ℂ}, Continuous γ → γ 0 = t₀ →
      γ 1 = (t₁ : ℂ) → Monodromy.IsContinuation γ F → F 0 =ᶠ[𝓝 t₀] G →
      ∀ᶠ t in 𝓝 (t₁ : ℂ), q t * F 1 t = p t := by
    intro γ F hγ h0 h1 hF hF0
    have := chk_perm hγ hF (fun t y => q t * y - p t)
      (fun s => ((hqa _).mul (hF.analyticAt s)).sub (hpa _))
      (by rw [h0]; filter_upwards [hrel, hF0] with t ht ht'; rw [ht', ht, sub_self])
    rw [h1] at this
    filter_upwards [this] with t ht using sub_eq_zero.1 ht
  have hD : ∀ x : ℝ, 0 < x → x ≤ t₁ → AnalyticAt ℂ (fun t => Φ t - Φ' t) (x : ℂ) :=
    fun x hx hx' => (hΦ x hx hx').1.sub (hΦ x hx hx').2
  have hqD : ∀ᶠ t in 𝓝 (t₁ : ℂ), q t * (Φ t - Φ' t) = 0 := by
    filter_upwards [key hγ h0 h1 hF hF0, key hγ' h0' h1' hF' hF0', hΦ1, hΦ1'] with t a b c d
    rw [c, d, mul_sub, a, b, sub_self]
  have hD1 : ∀ᶠ t in 𝓝 (t₁ : ℂ), Φ t - Φ' t = 0 := by
    rcases (hD t₁ ht₁ le_rfl).eventually_eq_zero_or_eventually_ne_zero with h | h
    · exact h
    · exfalso
      have hq0 : ∃ᶠ t in 𝓝[≠] (t₁ : ℂ), q t = 0 := by
        refine Eventually.frequently ?_
        filter_upwards [h, hqD.filter_mono nhdsWithin_le_nhds] with t ht ht'
        exact (mul_eq_zero.1 ht').resolve_right ht
      have hqz : ∀ᶠ t in 𝓝 (t₁ : ℂ), q t = 0 :=
        (hqa _).frequently_zero_iff_eventually_zero.1 hq0
      have hall := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (f := q) (U := univ) (fun t _ => hqa t) isPreconnected_univ (mem_univ _) hqz
      have := hall (mem_univ (0 : ℂ))
      simp [hq] at this
  have hseg := chk_segment hD hD1 ht₁
  filter_upwards [hΔ, chk_germ ht₁ hseg] with t ht ht'
  rw [ht, ht']

/-- Zero-dimensional integrals are geometric. -/
theorem chk_fin_zero (N : ℕ) (f g : (Fin N → ℝ) → ℂ) (hN : N = 0) :
    ∃ a b : ℂ, ∀ m : ℕ, ∫ x, f x ^ m * g x = a ^ m * b := by
  subst hN
  exact ⟨f 0, g 0, fun m => integral_fin_zero _⟩

theorem inV_zero {Δ : ℝ → ℂ} (h : InV 0 Δ) : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), Δ t = 0 := by
  obtain ⟨M, ⟨P, hP, hM⟩, hV⟩ := h
  choose a b hab using fun i => chk_fin_zero (P.N i) (P.f i) (P.g i) (Nat.le_zero.1 (hP i))
  have hM' : M = fun m => ∑ i ∈ Finset.univ, a i ^ m * b i := by
    funext m
    rw [← hM m, SemialgPair.moment]
    exact Finset.sum_congr rfl fun i _ => hab i m
  rw [hM'] at hV
  exact varOf_geometric _ a b hV

theorem varInclusion_zero : VarInclusion 0 := fun _ h => inV_zero h

/-! ## (B) the logarithm -/

theorem varOf_log_classify (c : ℂ) {Δ : ℝ → ℂ} (h : VarOf (fun m : ℕ => c / ((m : ℂ) + 1)) Δ) :
    ∃ n : ℤ, ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), Δ t = 2 * Real.pi * Complex.I * ((n : ℂ) * c / (t : ℂ)) := by
  by_cases hc : c = 0
  · refine ⟨0, ?_⟩
    have h' : VarOf (fun m => ∑ i ∈ (∅ : Finset ℕ), (0 : ℂ) ^ m * 0) Δ := by
      have : (fun m : ℕ => c / ((m : ℂ) + 1)) = fun m => ∑ i ∈ (∅ : Finset ℕ), (0 : ℂ) ^ m * 0 := by
        funext m; simp [hc]
      rwa [this] at h
    filter_upwards [varOf_geometric _ _ _ h'] with t ht
    simp [ht]
  obtain ⟨G, ρ, t₀, t₁, γ, γ', F, F', Φ, Φ', hG, ht₀, ht₁, hγ, hγ', h0, h0', h1, h1', hF, hF',
    hF0, hF0', hΦ, hΦ1, hΦ1', hΔ⟩ := h
  have hρ : 0 < ρ := (norm_nonneg _).trans_lt ht₀
  have hGa := chk_analytic hρ hG
  have hnear : ∀ᶠ t in 𝓝 (0 : ℂ), exp (-t * G t / c) = 1 - t := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hρ, Metric.ball_mem_nhds (0 : ℂ) one_pos]
      with t htρ ht1
    have ht1' : ‖t‖ < 1 := by simpa using ht1
    have hs1 : HasSum (fun m : ℕ => t ^ (m + 1) / ((m + 1 : ℕ) : ℂ)) (-log (1 - t)) := by
      have := (hasSum_nat_add_iff' 1).2 (Complex.hasSum_taylorSeries_neg_log ht1')
      simpa using this
    have hs2 : HasSum (fun m : ℕ => t ^ (m + 1) / ((m + 1 : ℕ) : ℂ)) (t / c * G t) := by
      refine ((hG t (by simpa using htρ)).mul_left (t / c)).congr_fun fun m => ?_
      have : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      push_cast
      field_simp
      ring
    have hne : 1 - t ≠ 0 := by
      intro h0
      rw [← sub_eq_zero.1 h0] at ht1'
      simp at ht1'
    have : -t * G t / c = log (1 - t) := by
      have := hs2.unique hs1
      linear_combination -this
    rw [this, exp_log hne]
  have hrel : ∀ᶠ t in 𝓝 t₀, exp (-t * G t / c) = 1 - t :=
    chk_disc (G := fun t => exp (-t * G t / c))
      (fun t ht => ((analyticAt_id.neg.mul (hGa t ht)).div_const).cexp)
      (fun t _ => analyticAt_const.sub analyticAt_id) hnear ht₀
  have key : ∀ {γ : unitInterval → ℂ} {F : unitInterval → ℂ → ℂ}, Continuous γ → γ 0 = t₀ →
      γ 1 = (t₁ : ℂ) → Monodromy.IsContinuation γ F → F 0 =ᶠ[𝓝 t₀] G →
      ∀ᶠ t in 𝓝 (t₁ : ℂ), exp (-t * F 1 t / c) = 1 - t := by
    intro γ F hγ h0 h1 hF hF0
    have := chk_perm hγ hF (fun t y => exp (-t * y / c) - (1 - t))
      (fun s => (((analyticAt_id.neg.mul (hF.analyticAt s)).div_const).cexp).sub
        (analyticAt_const.sub analyticAt_id))
      (by rw [h0]; filter_upwards [hrel, hF0] with t ht ht'; rw [ht', ht, sub_self])
    rw [h1] at this
    filter_upwards [this] with t ht using sub_eq_zero.1 ht
  have hDan : ∀ x : ℝ, 0 < x → x ≤ t₁ → AnalyticAt ℂ (fun t => Φ t - Φ' t) (x : ℂ) :=
    fun x hx hx' => (hΦ x hx hx').1.sub (hΦ x hx hx').2
  set u : ℂ → ℂ := fun t => -t * (Φ t - Φ' t) / c with hu
  have hua : AnalyticAt ℂ u (t₁ : ℂ) := (analyticAt_id.neg.mul (hDan t₁ ht₁ le_rfl)).div_const
  have hexp : ∀ᶠ t in 𝓝 (t₁ : ℂ), exp (u t) = 1 := by
    filter_upwards [key hγ h0 h1 hF hF0, key hγ' h0' h1' hF' hF0', hΦ1, hΦ1'] with t a b c' d
    have : u t = -t * F 1 t / c - -t * F' 1 t / c := by
      simp only [hu]; rw [c', d]; ring
    rw [this, exp_sub, a, b, div_self]
    rw [← b]; exact exp_ne_zero _
  obtain ⟨n', hn'⟩ := Complex.exp_eq_one_iff.1 hexp.self_of_nhds
  have hconst : ∀ᶠ t in 𝓝 (t₁ : ℂ), u t = n' * (2 * Real.pi * I) := by
    have hcl : ∀ᶠ t in 𝓝 (t₁ : ℂ), ‖u t - u t₁‖ < 1 := by
      have : ContinuousAt (fun t => ‖u t - u t₁‖) (t₁ : ℂ) :=
        (hua.continuousAt.sub continuousAt_const).norm
      exact this.eventually_lt continuousAt_const (by simp)
    filter_upwards [hcl, hexp] with t ht hte
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 hte
    rw [hk, hn', ← sub_mul, norm_mul] at ht
    have h2pi : ‖(2 * Real.pi * I : ℂ)‖ = 2 * Real.pi := by
      simp [abs_of_pos Real.pi_pos]
    rw [h2pi, ← Int.cast_sub, Complex.norm_intCast] at ht
    have hkn : k = n' := by
      by_contra hne
      have h1 : (1 : ℝ) ≤ |((k - n' : ℤ) : ℝ)| := by
        have : (1 : ℤ) ≤ |k - n'| := Int.one_le_abs (sub_ne_zero.2 hne)
        exact_mod_cast this
      have := Real.pi_gt_three
      nlinarith
    rw [hk, hkn]
  refine ⟨-n', ?_⟩
  set D : ℂ → ℂ := fun t => Φ t - Φ' t - 2 * Real.pi * I * (((-n' : ℤ) : ℂ) * c / t) with hD
  have hDa : ∀ x : ℝ, 0 < x → x ≤ t₁ → AnalyticAt ℂ D (x : ℂ) := fun x hx hx' =>
    (hDan x hx hx').sub (analyticAt_const.mul
      (analyticAt_const.div analyticAt_id (by exact_mod_cast hx.ne')))
  have hD1 : ∀ᶠ t in 𝓝 (t₁ : ℂ), D t = 0 := by
    have hne : ∀ᶠ t in 𝓝 (t₁ : ℂ), t ≠ 0 :=
      continuousAt_id.eventually_ne (by simpa using ht₁.ne')
    filter_upwards [hconst, hne] with t ht ht0
    simp only [hu] at ht
    simp only [hD]
    have : Φ t - Φ' t = -(n' * (2 * Real.pi * I)) * c / t := by
      rw [← ht]; field_simp
    rw [this]; push_cast; ring
  have hseg := chk_segment hDa hD1 ht₁
  filter_upwards [hΔ, chk_germ ht₁ hseg] with t ht ht'
  rw [ht]
  simp only [hD] at ht'
  exact sub_eq_zero.1 ht'

end SemialgMoments.ArithVar
