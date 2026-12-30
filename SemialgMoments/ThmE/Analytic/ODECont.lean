module

public import SemialgMoments.ThmE.Analytic.ScalarODE
public import SemialgMoments.ThmE.Analytic.Germ

/-!
# Continuation of solutions of linear equations

* `cont_of_ode`: a solution near `t₀` of `y^{(m)} = ∑ c_j y^{(j)}`, with `c_j` holomorphic off a
  closed set `S`, continues along every path avoiding `S`.
* `tendsto_end`: along a fixed loop, the end values of the continuations of solutions depend
  continuously on the coefficients and the initial values.
-/

@[expose] public section
noncomputable section

open Filter Topology Set Metric Complex unitInterval

namespace SemialgMoments.ThmE.Analytic

open SemialgMoments.Monodromy ODE

variable {m : ℕ}

/-- `y ↦ y` as the first coordinate of the jet. -/
def proj0 (hm : 0 < m) : (Fin m → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj ⟨0, hm⟩

theorem proj0_jet (hm : 0 < m) (y : ℂ → ℂ) (w : ℂ) : proj0 hm (jet m y w) = y w := by
  simp [proj0, jet]

/-- **Solutions of linear equations continue along all paths off the singular set.** -/
theorem cont_of_ode {S : Set ℂ} (hS : IsClosed S) {t₀ : ℂ} (hm : 0 < m) {c : Fin m → ℂ → ℂ}
    (hc : ∀ j, DifferentiableOn ℂ (c j) Sᶜ) {y : ℂ → ℂ} (hy : AnalyticAt ℂ y t₀)
    (hL : ∀ᶠ w in 𝓝 t₀, iteratedDeriv m y w = ∑ j, c j w * iteratedDeriv j y w) :
    Cont S t₀ y := by
  refine ⟨hy, fun x δ hδ => ?_⟩
  obtain ⟨r, M, N, K, -, -, -, G, -⟩ := exists_good hS.isOpen_compl δ.continuous hδ (comp_diff hc)
  have hsol := companion_sol hy hL
  rw [← δ.source] at hsol
  obtain ⟨hF, hF0⟩ := chain_isContinuation G hsol (proj0 hm)
  refine ⟨_, hF, ?_⟩
  have h := (hF0.fun_comp (proj0 hm)).trans (Eventually.of_forall fun w => proj0_jet hm y w)
  have e : 𝓝 t₀ = 𝓝 (δ 0) := by rw [δ.source]
  rw [EventuallyEq, e]
  exact h

/-- **Continuous dependence of the end values along a path.** -/
theorem tendsto_end {U : Set ℂ} (hU : IsOpen U) {γ : I → ℂ} (hγ : Continuous γ)
    (hγU : ∀ t, γ t ∈ U) (hm : 0 < m) {P : Type*} {l : Filter P} {c : Fin m → ℂ → ℂ}
    {cp : P → Fin m → ℂ → ℂ} (hc : ∀ j, DifferentiableOn ℂ (c j) U)
    (hcp : ∀ᶠ p in l, ∀ j, DifferentiableOn ℂ (cp p j) U)
    (hunif : ∀ K ⊆ U, IsCompact K → ∀ ε > 0, ∀ᶠ p in l, ∀ w ∈ K, ∀ j, ‖cp p j w - c j w‖ ≤ ε)
    {y : ℂ → ℂ} {yp : P → ℂ → ℂ} (hy : AnalyticAt ℂ y (γ 0))
    (hL : ∀ᶠ w in 𝓝 (γ 0), iteratedDeriv m y w = ∑ j, c j w * iteratedDeriv j y w)
    (hyp : ∀ᶠ p in l, AnalyticAt ℂ (yp p) (γ 0) ∧
      ∀ᶠ w in 𝓝 (γ 0), iteratedDeriv m (yp p) w = ∑ j, cp p j w * iteratedDeriv j (yp p) w)
    (hjet : Tendsto (fun p => jet m (yp p) (γ 0)) l (𝓝 (jet m y (γ 0)))) :
    ∃ (F : I → ℂ → ℂ) (Fp : P → I → ℂ → ℂ) (e : ℂ) (ep : P → ℂ),
      IsContinuation γ F ∧ F 0 =ᶠ[𝓝 (γ 0)] y ∧ F 1 (γ 1) = e ∧
      (∀ᶠ p in l, IsContinuation γ (Fp p) ∧ Fp p 0 =ᶠ[𝓝 (γ 0)] yp p ∧ Fp p 1 (γ 1) = ep p) ∧
      Tendsto ep l (𝓝 e) := by
  obtain ⟨r, M, N, K, hK, hKU, hball, G, hG⟩ := exists_good hU hγ hγU (comp_diff hc)
  -- the coefficients converge uniformly on `K`
  have hA : ∀ ε > 0, ∀ᶠ p in l, ∀ w ∈ K, ‖comp (cp p) w - comp c w‖ ≤ ε := by
    intro ε hε
    filter_upwards [hunif K hKU hK (ε / (m * m + 1)) (by positivity)] with p hp w hw
    refine (norm_comp_sub _ _ w).trans ?_
    calc (m : ℝ) * ∑ j, ‖cp p j w - c j w‖ ≤ m * ∑ _j : Fin m, ε / (m * m + 1) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hp w hw j) (by positivity)
      _ = m * m * (ε / (m * m + 1)) := by simp; ring
      _ ≤ ε := by
          rw [mul_div_assoc']
          rw [div_le_iff₀ (by positivity)]; nlinarith
  have hGp : ∀ᶠ p in l, Good γ r N (comp (cp p)) M := by
    filter_upwards [hA 1 one_pos, hcp] with p hp hd
    exact hG _ (comp_diff hd) hp
  have hsol := companion_sol hy hL
  obtain ⟨hF, hF0⟩ := chain_isContinuation G hsol (proj0 hm)
  refine ⟨_, fun p t w => proj0 hm (chainF γ r N (comp (cp p)) (jet m (yp p) (γ 0)) t w),
    proj0 hm (chainVal γ r N (comp c) (jet m y (γ 0)) N),
    fun p => proj0 hm (chainVal γ r N (comp (cp p)) (jet m (yp p) (γ 0)) N), hF, ?_, ?_, ?_, ?_⟩
  · exact (hF0.fun_comp _).trans (Eventually.of_forall fun w => proj0_jet hm y w)
  · simp only [chainF_one G]
  · filter_upwards [hGp, hyp] with p hGp' ⟨hyp1, hyp2⟩
    obtain ⟨h1, h2⟩ := chain_isContinuation hGp' (companion_sol hyp1 hyp2) (proj0 hm)
    exact ⟨h1, (h2.fun_comp _).trans (Eventually.of_forall fun w => proj0_jet hm _ w),
      by simp only [chainF_one hGp']⟩
  · refine ((proj0 hm).continuous.tendsto _).comp ?_
    exact tendsto_chainVal G hGp (fun ε hε => by
      filter_upwards [hA ε hε] with p hp t w hw
      exact hp w (hball t hw)) hjet N le_rfl

/-- **Continuous dependence on a disc around the end point.** -/
theorem tendsto_end_ball {U : Set ℂ} (hU : IsOpen U) {γ : I → ℂ} (hγ : Continuous γ)
    (hγU : ∀ t, γ t ∈ U) (hm : 0 < m) {P : Type*} {l : Filter P} {c : Fin m → ℂ → ℂ}
    {cp : P → Fin m → ℂ → ℂ} (hc : ∀ j, DifferentiableOn ℂ (c j) U)
    (hcp : ∀ᶠ p in l, ∀ j, DifferentiableOn ℂ (cp p j) U)
    (hunif : ∀ K ⊆ U, IsCompact K → ∀ ε > 0, ∀ᶠ p in l, ∀ w ∈ K, ∀ j, ‖cp p j w - c j w‖ ≤ ε)
    {y : ℂ → ℂ} {yp : P → ℂ → ℂ} (hy : AnalyticAt ℂ y (γ 0))
    (hL : ∀ᶠ w in 𝓝 (γ 0), iteratedDeriv m y w = ∑ j, c j w * iteratedDeriv j y w)
    (hyp : ∀ᶠ p in l, AnalyticAt ℂ (yp p) (γ 0) ∧
      ∀ᶠ w in 𝓝 (γ 0), iteratedDeriv m (yp p) w = ∑ j, cp p j w * iteratedDeriv j (yp p) w)
    (hjet : Tendsto (fun p => jet m (yp p) (γ 0)) l (𝓝 (jet m y (γ 0)))) :
    ∃ (F : I → ℂ → ℂ) (Fp : P → I → ℂ → ℂ) (r : ℝ), 0 < r ∧
      IsContinuation γ F ∧ F 0 =ᶠ[𝓝 (γ 0)] y ∧ AnalyticOnNhd ℂ (F 1) (ball (γ 1) r) ∧
      (∀ᶠ p in l, IsContinuation γ (Fp p) ∧ Fp p 0 =ᶠ[𝓝 (γ 0)] yp p ∧
        AnalyticOnNhd ℂ (Fp p 1) (ball (γ 1) r)) ∧
      ∀ w ∈ ball (γ 1) r, Tendsto (fun p => Fp p 1 w) l (𝓝 (F 1 w)) := by
  obtain ⟨r, M, N, K, hK, hKU, hball, G, hG⟩ := exists_good hU hγ hγU (comp_diff hc)
  have hA : ∀ ε > 0, ∀ᶠ p in l, ∀ w ∈ K, ‖comp (cp p) w - comp c w‖ ≤ ε := by
    intro ε hε
    filter_upwards [hunif K hKU hK (ε / (m * m + 1)) (by positivity)] with p hp w hw
    refine (norm_comp_sub _ _ w).trans ?_
    calc (m : ℝ) * ∑ j, ‖cp p j w - c j w‖ ≤ m * ∑ _j : Fin m, ε / (m * m + 1) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hp w hw j) (by positivity)
      _ = m * m * (ε / (m * m + 1)) := by simp; ring
      _ ≤ ε := by
          rw [mul_div_assoc']
          rw [div_le_iff₀ (by positivity)]; nlinarith
  have hGp : ∀ᶠ p in l, Good γ r N (comp (cp p)) M := by
    filter_upwards [hA 1 one_pos, hcp] with p hp hd
    exact hG _ (comp_diff hd) hp
  have hsol := companion_sol hy hL
  obtain ⟨hF, hF0⟩ := chain_isContinuation G hsol (proj0 hm)
  have hr := G.r_pos
  have hunif' : ∀ ε > 0, ∀ᶠ p in l, ∀ t : I, ∀ w ∈ ball (γ t) r,
      ‖comp (cp p) w - comp c w‖ ≤ ε := fun ε hε => by
    filter_upwards [hA ε hε] with p hp t w hw
    exact hp w (hball t hw)
  refine ⟨_, fun p t w => proj0 hm (chainF γ r N (comp (cp p)) (jet m (yp p) (γ 0)) t w), r / 2,
    by positivity, hF, ?_, ?_, ?_, ?_⟩
  · exact (hF0.fun_comp _).trans (Eventually.of_forall fun w => proj0_jet hm y w)
  · exact fun w hw => ((proj0 hm).analyticAt _).comp (chainF_one_analytic G w hw)
  · filter_upwards [hGp, hyp] with p hGp' ⟨hyp1, hyp2⟩
    obtain ⟨h1, h2⟩ := chain_isContinuation hGp' (companion_sol hyp1 hyp2) (proj0 hm)
    exact ⟨h1, (h2.fun_comp _).trans (Eventually.of_forall fun w => proj0_jet hm _ w),
      fun w hw => ((proj0 hm).analyticAt _).comp (chainF_one_analytic hGp' w hw)⟩
  · intro w hw
    obtain ⟨hmem, he⟩ := chainF_one_eq (a₀ := jet m y (γ 0)) G hw
    have ht := tendsto_chainFun G hGp hunif' hjet (N - 1) (by omega) hmem
    have ht' := ((proj0 hm).continuous.tendsto _).comp ht
    rw [he]
    refine ht'.congr' ?_
    filter_upwards [hGp] with p hGp'
    simp only [Function.comp_apply]
    rw [(chainF_one_eq (a₀ := jet m (yp p) (γ 0)) hGp' hw).2]

end SemialgMoments.ThmE.Analytic
