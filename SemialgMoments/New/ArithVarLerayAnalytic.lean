module

public import SemialgMoments.Uniform
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Analyticity lemmas for the Leray-type integrals

* `analyticAt_intervalIntegral_param`: an integral over `[a, b]` of a family of functions
  holomorphic in the parameter (jointly continuous on a closed disc times `[a, b]`) is analytic.
* `analyticAt_of_continuous_root`: a root of an analytic equation `F(z, u(z)) = 0` which is
  continuous at `z₀`, and simple there, is analytic at `z₀`.
* `analyticAt_cauchyType_L1`: a Cauchy-type integral with an integrable density is analytic off
  the image of the (continuous) path.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Metric intervalIntegral Complex

namespace SemialgMoments.ArithVar.Leray

/-- Fubini for interval integrals of a function continuous on a closed rectangle. -/
theorem intervalIntegral_swap_of_continuousOn {f : ℝ → ℝ → ℂ} {a b c d : ℝ} (hab : a ≤ b)
    (hcd : c ≤ d) (hf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ Icc c d)) :
    ∫ x in a..b, ∫ y in c..d, f x y = ∫ y in c..d, ∫ x in a..b, f x y := by
  simp_rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  refine integral_integral_swap ?_
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  exact (hf.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

theorem analyticAt_intervalIntegral_param {F : ℂ → ℝ → ℂ} {z₀ : ℂ} {r a b : ℝ} (hr : 0 < r)
    (hab : a ≤ b)
    (hc : ContinuousOn (fun q : ℂ × ℝ => F q.1 q.2) (Metric.closedBall z₀ r ×ˢ Set.Icc a b))
    (hd : ∀ τ ∈ Set.Icc a b, DifferentiableOn ℂ (fun z => F z τ) (Metric.ball z₀ r)) :
    AnalyticAt ℂ (fun z => ∫ τ in a..b, F z τ) z₀ := by
  set R : NNReal := ⟨r / 2, by positivity⟩ with hRdef
  have hR : (R : ℝ) = r / 2 := rfl
  have hR0 : 0 < R := by rw [← NNReal.coe_pos, hR]; positivity
  have hRr : (R : ℝ) ≤ r := by rw [hR]; linarith
  set G : ℂ → ℂ := fun w => ∫ τ in a..b, F w τ with hG
  -- the circle as a map into the closed disc
  have hcm : ∀ θ, circleMap z₀ R θ ∈ closedBall z₀ r := fun θ =>
    closedBall_subset_closedBall hRr (sphere_subset_closedBall (circleMap_mem_sphere _ R.2 θ))
  -- continuity of `(θ, τ) ↦ F (circleMap θ) τ` on `univ × [a, b]`
  have hFc : ContinuousOn (fun p : ℝ × ℝ => F (circleMap z₀ R p.1) p.2) (univ ×ˢ Icc a b) :=
    hc.comp (((continuous_circleMap z₀ R).comp continuous_fst).continuousOn.prodMk
      continuous_snd.continuousOn) fun p hp => ⟨hcm p.1, hp.2⟩
  -- `G` is circle integrable
  have hGc : CircleIntegrable G z₀ R := by
    have hcont : Continuous fun θ => ∫ τ in a..b, F (circleMap z₀ R θ) (projIcc a b hab τ) := by
      refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ a b
      refine hFc.comp_continuous (continuous_fst.prodMk
        (continuous_subtype_val.comp ((continuous_projIcc (h := hab)).comp continuous_snd))) fun p =>
        ⟨trivial, Subtype.mem _⟩
    refine (hcont.intervalIntegrable 0 (2 * Real.pi)).congr ?_
    intro θ _
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    rw [uIcc_of_le hab] at hτ
    simp [projIcc_of_mem hab hτ]
  have hps := hasFPowerSeriesOn_cauchy_integral hGc hR0
  refine hps.analyticAt.congr ?_
  have hball : ball z₀ (R : ℝ) ∈ 𝓝 z₀ := ball_mem_nhds _ hR0
  filter_upwards [hball] with z hz
  -- Cauchy formula for each `F · τ`
  have hcauchy : ∀ τ ∈ Icc a b, F z τ
      = (2 * Real.pi * I : ℂ)⁻¹ • ∮ w in C(z₀, R), (w - z)⁻¹ • F w τ := by
    intro τ hτ
    have hdc : DiffContOnCl ℂ (fun w => F w τ) (ball z₀ R) := by
      refine ⟨(hd τ hτ).mono (ball_subset_ball hRr), ?_⟩
      rw [closure_ball _ (NNReal.coe_ne_zero.2 hR0.ne')]
      exact (hc.comp (continuousOn_id.prodMk continuousOn_const) fun w hw =>
        ⟨closedBall_subset_closedBall hRr hw, hτ⟩)
    exact (hdc.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hz).symm
  have hne : ∀ θ, circleMap z₀ R θ - z ≠ 0 := fun θ =>
    sub_ne_zero.2 fun h => (ne_of_lt (mem_ball.1 hz))
      (by rw [← h]; exact mem_sphere.1 (circleMap_mem_sphere z₀ R.2 θ))
  have hHc : ContinuousOn (Function.uncurry fun τ θ =>
      deriv (circleMap z₀ R) θ • ((circleMap z₀ R θ - z)⁻¹ • F (circleMap z₀ R θ) τ))
      (Icc a b ×ˢ Icc 0 (2 * Real.pi)) := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ => F (circleMap z₀ R p.2) p.1)
        (Icc a b ×ˢ Icc 0 (2 * Real.pi)) :=
      hFc.comp (continuous_snd.continuousOn.prodMk continuous_fst.continuousOn)
        fun p hp => ⟨trivial, hp.1⟩
    have h2 : Continuous fun p : ℝ × ℝ =>
        deriv (circleMap z₀ R) p.2 • (circleMap z₀ R p.2 - z)⁻¹ := by
      simp only [deriv_circleMap]
      refine Continuous.smul (((continuous_circleMap 0 R).comp continuous_snd).mul
        continuous_const) ?_
      exact Continuous.inv₀ (((continuous_circleMap z₀ R).comp continuous_snd).sub
        continuous_const) fun p => hne p.2
    refine (h2.continuousOn.smul h1).congr fun p _ => ?_
    simp only [Function.uncurry, smul_eq_mul, Pi.mul_apply, mul_assoc]
  symm
  simp only [circleIntegral, G]
  rw [intervalIntegral.integral_congr (g := fun τ => (2 * Real.pi * I : ℂ)⁻¹ •
      ∫ θ in 0..2 * Real.pi, deriv (circleMap z₀ R) θ •
        ((circleMap z₀ R θ - z)⁻¹ • F (circleMap z₀ R θ) τ)) fun τ hτ => by
      rw [uIcc_of_le hab] at hτ
      rw [hcauchy τ hτ, circleIntegral]]
  rw [intervalIntegral.integral_smul, intervalIntegral_swap_of_continuousOn hab
    Real.two_pi_pos.le hHc]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  rw [intervalIntegral.integral_smul, intervalIntegral.integral_smul]

theorem analyticAt_of_continuous_root {F : ℂ × ℂ → ℂ} {z₀ : ℂ} {u : ℂ → ℂ}
    (hF : AnalyticAt ℂ F (z₀, u z₀)) (hu : ContinuousAt u z₀)
    (hroot : ∀ᶠ z in nhds z₀, F (z, u z) = 0)
    (hd : deriv (fun w => F (z₀, w)) (u z₀) ≠ 0) : AnalyticAt ℂ u z₀ := by
  set w₀ := u z₀
  have hder : HasDerivAt (fun t => F (z₀, t)) (deriv (fun w => F (z₀, w)) w₀) w₀ :=
    (hF.differentiableAt.comp w₀ ((differentiableAt_const z₀).prodMk
      differentiableAt_id)).hasDerivAt
  have hi : (fderiv ℂ F (z₀, w₀) ∘L .inr ℂ ℂ ℂ).IsInvertible := by
    rw [((hF.differentiableAt.hasFDerivAt.comp w₀
      (hasFDerivAt_prodMk_right z₀ w₀)).unique hder.hasFDerivAt)]
    exact ⟨ContinuousLinearEquiv.unitsEquivAut _ (Units.mk0 _ hd), rfl⟩
  have hc := hF.contDiffAt (n := ⊤)
  have pn : ((⊤ : WithTop ℕ∞)) ≠ 0 := by simp
  have hψ := (hc.contDiffAt_implicitFunction pn hi).analyticAt
  have hiff := hc.eventually_apply_eq_iff_implicitFunction pn hi
  have h0 : F (z₀, w₀) = 0 := hroot.self_of_nhds
  have ht : Tendsto (fun z => (z, u z)) (𝓝 z₀) (𝓝 (z₀, w₀)) :=
    (continuousAt_id.prodMk hu).tendsto
  refine hψ.congr ?_
  filter_upwards [ht.eventually hiff, hroot] with z h1 h2
  exact h1.1 (by rw [h2, h0])

theorem analyticAt_cauchyType_L1 {c d : ℝ} (hcd : c ≤ d) {k D : ℝ → ℂ}
    (hk : ContinuousOn k (Set.Icc c d))
    (hD : IntervalIntegrable D MeasureTheory.volume c d) {s₁ : ℂ}
    (hne : ∀ x ∈ Set.Icc c d, k x ≠ s₁) :
    AnalyticAt ℂ (fun s => ∫ x in c..d, D x / (s - k x)) s₁ := by
  obtain ⟨xm, hxm, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hcd)
    (f := fun x => ‖s₁ - k x‖) ((continuousOn_const.sub hk).norm)
  set η := ‖s₁ - k xm‖ with hη
  have hη0 : 0 < η := norm_pos_iff.2 (sub_ne_zero.2 (hne xm hxm).symm)
  have hfun : (fun s => ∫ x in c..d, D x / (s - k x))
      = fun s => ∫ x, (s - k x)⁻¹ * D x ∂(volume.restrict (Ioc c d)) := by
    funext s
    rw [intervalIntegral.integral_of_le hcd]
    exact integral_congr_ae (Eventually.of_forall fun x => div_eq_inv_mul _ _)
  rw [hfun]
  have hdiff : DifferentiableOn ℂ
      (fun s => ∫ x, (s - k x)⁻¹ * D x ∂(volume.restrict (Ioc c d))) (ball s₁ (η / 2)) := by
    intro s hs
    refine (SemialgMoments.differentiableAt_transform (η := η / 2)
      ((hk.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hcd).1 hD) (by positivity)
      ?_).differentiableWithinAt
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun x hx => ?_)
    have h1 : η ≤ ‖s₁ - k x‖ := hmin (Ioc_subset_Icc_self hx)
    have h2 := norm_sub_norm_le (s₁ - k x) (s - k x)
    rw [sub_sub_sub_cancel_right] at h2
    rw [mem_ball, dist_eq_norm] at hs
    rw [← norm_neg (s₁ - s), neg_sub] at h2
    linarith
  exact hdiff.analyticAt (ball_mem_nhds _ (by positivity))

end SemialgMoments.ArithVar.Leray
