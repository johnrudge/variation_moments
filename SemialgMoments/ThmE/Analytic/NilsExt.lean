module

public import SemialgMoments.ThmE.Analytic.Series
public import SemialgMoments.ThmE.Analytic.Indep

/-!
# Enlarging the set of punctures

A germ of Nilsson class for a finite set `Σ` is of Nilsson class for every finite `S' ⊇ Σ`
(`NR_mono`, `CR_mono`). At the new points the continuations extend holomorphically across the
puncture (`exists_global` on a disc missing `Σ`), so they are Nilsson with no logarithms.
-/

@[expose] public section
noncomputable section

open Filter Topology Set Metric Complex unitInterval
open scoped Classical PowerSeries

namespace SemialgMoments.ThmE.Analytic

open SemialgMoments.Monodromy

variable {T S' : Set ℂ} {t₀ : ℂ}

theorem Cont.mono_set (hsub : T ⊆ S') {f : ℂ → ℂ} (hf : Cont T t₀ f) : Cont S' t₀ f :=
  ⟨hf.1, fun x δ hδ => hf.2 x δ fun t ht => hδ t (hsub ht)⟩

/-- A function holomorphic on a disc is Nilsson in the logarithmic coordinate. -/
theorem nils_of_analytic {p : ℂ} {ρ : ℝ} (hρ : 0 < ρ) {h : ℂ → ℂ}
    (hh : AnalyticOnNhd ℂ h (ball p ρ)) : Nils fun w => h (p + cexp w) := by
  set rad := min ρ 1
  have hrad : 0 < rad := lt_min hρ one_pos
  have ha : AnalyticOnNhd ℂ (fun q => h (p + q)) (ball 0 rad) := fun q hq => by
    have hq' : p + q ∈ ball p ρ := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact lt_of_lt_of_le (mem_ball_zero_iff.1 hq) (min_le_left _ _)
    exact (hh _ hq').comp (analyticAt_const.add analyticAt_id)
  refine ⟨⟨1, one_pos, 0, Polynomial.C (fun q => h (p + q)), rad, hrad, min_le_right _ _,
    CoeffAn.C ha, Real.log rad, fun w _ => ?_⟩⟩
  rw [ev_C]; simp

theorem analyticOn_chart {p : ℂ} {ρ : ℝ} (hρ : 0 < ρ) {h : ℂ → ℂ}
    (hh : AnalyticOnNhd ℂ h (ball p ρ)) :
    AnalyticOnNhd ℂ (fun w => h (p + cexp w)) {w | w.re < Real.log ρ} := fun w hw => by
  have hw' : p + cexp w ∈ ball p ρ := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_exp]
    calc Real.exp w.re < Real.exp (Real.log ρ) := Real.exp_lt_exp.2 hw
      _ = ρ := Real.exp_log hρ
  exact (hh _ hw').comp (f := fun w => p + cexp w) (analyticAt_const.add analyticAt_cexp)

/-- **Nilsson at a new, regular point.** -/
theorem nilsAt_regular (hT : T.Finite) (hS' : S'.Finite) (hsub : T ⊆ S') {φ : O T t₀}
    {ψ : O S' t₀} (hψ : rep ψ =ᶠ[𝓝 t₀] rep φ) {p : ℂ} (hp : p ∉ T) :
    NilsAt ψ (chartAt p) := by
  obtain ⟨ρ₀, hρ₀, hball⟩ := Metric.isOpen_iff.1 hT.isClosed.isOpen_compl p hp
  set ρ := min ρ₀ 1
  have hρ : 0 < ρ := lt_min hρ₀ one_pos
  have hDT : ∀ x ∈ ball p ρ, x ∉ T := fun x hx => hball (ball_subset_ball (min_le_left _ _) hx)
  obtain ⟨c₁, hc₁⟩ := chartAt_avoid hS' p
  refine ⟨min c₁ (Real.log ρ), fun w hw => hc₁ w (lt_of_lt_of_le hw (min_le_left _ _)),
    fun w₀ hw₀ δ hδ F hF hF0 => ?_⟩
  have hw₀ρ : w₀.re < Real.log ρ := lt_of_lt_of_le hw₀ (min_le_right _ _)
  have hmem : chartAt p w₀ ∈ ball p ρ := by
    rw [mem_ball, dist_eq_norm]
    simp only [chartAt, add_sub_cancel_left, Complex.norm_exp]
    calc Real.exp w₀.re < Real.exp (Real.log ρ) := Real.exp_lt_exp.2 hw₀ρ
      _ = ρ := Real.exp_log hρ
  -- `F 1` continues along all paths in the disc
  have hcont : ContIn (ball p ρ) (chartAt p w₀) (F 1) := by
    intro x κ hκ
    have hav : ∀ t, (δ.trans κ) t ∉ T := by
      intro t; rw [Path.trans_apply]; split_ifs
      · exact fun h => hδ _ (hsub h)
      · exact hDT _ (hκ _)
    obtain ⟨H, hH, hH0⟩ := (rep_cont φ).2 x (δ.trans κ) hav
    have h1 : IsContinuation δ (H ∘ half₁) :=
      (hH.comp continuous_half₁).congr_path (trans_half₁ δ κ)
    have h2 : IsContinuation κ (H ∘ half₂) :=
      (hH.comp continuous_half₂).congr_path (trans_half₂ δ κ)
    have hst : (H ∘ half₁) 0 =ᶠ[𝓝 (δ 0)] F 0 := by
      simp only [Function.comp_apply, half₁_zero, δ.source]
      exact hH0.trans (hψ.symm.trans hF0.symm)
    have hend := h1.eventuallyEq δ.continuous hF hst 1
    refine ⟨H ∘ half₂, h2, ?_⟩
    simp only [Function.comp_apply, half₂_zero] at hend ⊢
    rw [δ.target] at hend
    exact hend
  obtain ⟨u, hu, hu0, -⟩ := exists_global (convex_ball p ρ) isOpen_ball hmem hcont
  refine ⟨fun w => u (p + cexp w), nils_of_analytic hρ hu,
    fun w hw => analyticOn_chart hρ hu w (lt_of_lt_of_le (show w.re < _ from hw) (min_le_right _ _)), ?_⟩
  have hc : Tendsto (chartAt p) (𝓝 w₀) (𝓝 (chartAt p w₀)) :=
    (continuous_const.add continuous_exp).tendsto w₀
  exact (hu0.symm.comp_tendsto hc)

/-- Nilsson at an old point stays Nilsson for the bigger set. -/
theorem NilsAt.of_sub (hsub : T ⊆ S') {φ : O T t₀} {ψ : O S' t₀}
    (hψ : rep ψ =ᶠ[𝓝 t₀] rep φ) {e : ℂ → ℂ} (h : NilsAt φ e)
    (he : ∃ c : ℝ, ∀ w : ℂ, w.re < c → e w ∉ S') : NilsAt ψ e := by
  obtain ⟨c, hc⟩ := h.mono
  obtain ⟨c₂, hc₂⟩ := he
  obtain ⟨-, hN⟩ := hc (min c c₂) (min_le_left _ _)
  refine ⟨min c c₂, fun w hw => hc₂ w (lt_of_lt_of_le hw (min_le_right _ _)),
    fun w₀ hw₀ δ hδ F hF hF0 => ?_⟩
  exact hN w₀ hw₀ δ (fun t ht => hδ t (hsub ht)) F hF (hF0.trans hψ)

/-- **Enlarging the punctures preserves the Nilsson class.** -/
theorem NR_mono (hT : T.Finite) (hS' : S'.Finite) (hsub : T ⊆ S') (φ : NR t₀ hT) :
    ∃ ψ : NR t₀ hS', rep (ψ : O S' t₀) =ᶠ[𝓝 t₀] rep (φ : O T t₀) := by
  set ψ0 : O S' t₀ := mk ((rep_cont (φ : O T t₀)).mono_set hsub)
  have hψ : rep ψ0 =ᶠ[𝓝 t₀] rep (φ : O T t₀) := rep_mk _
  obtain ⟨hN1, hN2⟩ := φ.2
  refine ⟨⟨ψ0, fun p hp => ?_, hN2.of_sub hsub hψ (chartInf_avoid hS')⟩, hψ⟩
  by_cases hpT : p ∈ T
  · exact (hN1 p hpT).of_sub hsub hψ (chartAt_avoid hS' p)
  · exact nilsAt_regular hT hS' hsub hψ hpT

theorem CR_mono (hT : T.Finite) (hS' : S'.Finite) (hsub : T ⊆ S') {ρ : ℝ} (hρ : ‖t₀‖ < ρ) :
    CR t₀ hT ρ hρ ≤ CR t₀ hS' ρ hρ := by
  rintro f ⟨hf, φ, hφ⟩
  obtain ⟨ψ, hψ⟩ := NR_mono hT hS' hsub φ
  exact ⟨hf, ψ, hψ.trans hφ⟩

end SemialgMoments.ThmE.Analytic
