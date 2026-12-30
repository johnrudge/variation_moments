module

public import SemialgMoments.New.ArithVarTwoFinal

/-!
# Periods along continuous families of paths are real-analytic in the parameter

For the plane curves `P(r, x, w) = 0` of `ArithVarTwoDefs.lean` and the form `R dx`, `R = N/D`:

* `analyticAt_integral_param`: an integral over `[0, 1]` of a jointly continuous family of
  holomorphic functions of a complex parameter is holomorphic (Cauchy estimates + differentiation
  under the integral sign);
* `exists_cplx_branch`: the analytic implicit function theorem for `P = 0` with a complex
  parameter, with an explicit uniqueness polydisc;
* `per_analytic`: **for a jointly continuous family `c r` of paths on the curves (over regular
  points, `D ≠ 0`), whose end points move analytically, `r ↦ per (c r)` is locally the
  restriction to the real line of a holomorphic function.**  Proof: a Lebesgue-number subdivision
  of `[0, 1]` into pieces on which the path stays in a polydisc carrying one holomorphic branch;
  primitives on discs (`DifferentiableOn.isExactOn_ball`); the period telescopes into a sum of
  segment integrals with fixed inner vertices and analytic outer ones.
-/

@[expose] public section
noncomputable section

open Filter Topology Set Metric MeasureTheory Polynomial unitInterval Interval
open OAI.NumberTheory.Transcendence Problem26

namespace SemialgMoments.ArithVar.VarN.RayOne

/-! ## Holomorphic parameter integrals -/

/-- **Holomorphic dependence of an integral on a parameter.** -/
theorem analyticAt_integral_param {φ : ℂ → ℝ → ℂ} {r₀ : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hc : ContinuousOn (fun p : ℂ × ℝ => φ p.1 p.2) (closedBall r₀ δ ×ˢ Icc 0 1))
    (hd : ∀ t ∈ Icc (0:ℝ) 1, DifferentiableOn ℂ (fun r => φ r t) (ball r₀ δ)) :
    AnalyticAt ℂ (fun r => ∫ t in (0:ℝ)..1, φ r t) r₀ := by
  obtain ⟨M, hM⟩ :=
    ((isCompact_closedBall r₀ δ).prod isCompact_Icc).exists_bound_of_continuousOn hc
  have hδ4 : 0 < δ / 4 := by positivity
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  filter_upwards [ball_mem_nhds r₀ (half_pos hδ)] with r₁ hr₁
  have hr₁' : dist r₁ r₀ < δ / 2 := hr₁
  -- closed balls of radius `δ/4` around points of `ball r₁ (δ/4)` lie in `ball r₀ δ`
  have hsub : ∀ x ∈ ball r₁ (δ / 4), closedBall x (δ / 4) ⊆ ball r₀ δ := by
    intro x hx z hz
    have h1 : dist x r₁ < δ / 4 := hx
    have h2 : dist z x ≤ δ / 4 := hz
    have := dist_triangle4 z x r₁ r₀
    show dist z r₀ < δ
    linarith
  have hdiffAt : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ ball r₁ (δ / 4),
      HasDerivAt (fun r => φ r t) (deriv (fun r => φ r t) x) x := by
    intro t ht x hx
    have hxb : x ∈ ball r₀ δ := hsub x hx (mem_closedBall_self hδ4.le)
    exact ((hd t ht).differentiableAt (isOpen_ball.mem_nhds hxb)).hasDerivAt
  have hbound : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ ball r₁ (δ / 4),
      ‖deriv (fun r => φ r t) x‖ ≤ M / (δ / 4) := by
    intro t ht x hx
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ4 ?_ fun z hz => ?_
    · refine ⟨(hd t ht).mono fun z hz => hsub x hx (ball_subset_closedBall hz), ?_⟩
      rw [closure_ball x hδ4.ne']
      exact (hd t ht).continuousOn.mono (hsub x hx)
    · have hz' : z ∈ closedBall r₀ δ := ball_subset_closedBall (hsub x hx (sphere_subset_closedBall hz))
      exact hM (z, t) ⟨hz', ht⟩
  have hball : ball r₁ (δ / 4) ∈ 𝓝 r₁ := ball_mem_nhds _ hδ4
  have hIoc : ∀ t ∈ Ι (0:ℝ) 1, t ∈ Icc (0:ℝ) 1 := fun t ht => by
    rw [uIoc_of_le zero_le_one] at ht; exact Ioc_subset_Icc_self ht
  have hcontt : ∀ x ∈ closedBall r₀ δ, ContinuousOn (fun t => φ x t) (Icc 0 1) := fun x hx =>
    hc.comp (continuousOn_const.prodMk continuousOn_id) fun t ht => ⟨hx, ht⟩
  have hr₁b : r₁ ∈ closedBall r₀ δ := by
    rw [mem_closedBall]; linarith
  -- measurability of the derivative, as a limit of difference quotients
  have hF'meas : AEStronglyMeasurable (fun t => deriv (fun r => φ r t) r₁)
      (volume.restrict (Ι (0:ℝ) 1)) := by
    set u : ℕ → ℂ := fun n => r₁ + ((δ / (8 * ((n : ℝ) + 1)) : ℝ) : ℂ) with hu
    have hun : ∀ n, u n ∈ closedBall r₀ δ := by
      intro n
      have hn : (0 : ℝ) < 8 * ((n : ℝ) + 1) := by positivity
      have hle : δ / (8 * ((n : ℝ) + 1)) ≤ δ / 8 := by
        apply div_le_div_of_nonneg_left hδ.le (by norm_num)
        have : (0 : ℝ) ≤ n := n.cast_nonneg
        linarith
      rw [mem_closedBall, hu, dist_eq_norm, add_sub_right_comm]
      calc ‖r₁ - r₀ + ((δ / (8 * ((n : ℝ) + 1)) : ℝ) : ℂ)‖
          ≤ ‖r₁ - r₀‖ + ‖((δ / (8 * ((n : ℝ) + 1)) : ℝ) : ℂ)‖ := norm_add_le _ _
        _ ≤ δ := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
          rw [← dist_eq_norm]; linarith
    have hune : ∀ n, u n ≠ r₁ := by
      intro n h
      have : ((δ / (8 * ((n : ℝ) + 1)) : ℝ) : ℂ) = 0 := by
        have := congrArg (· - r₁) h; simpa [hu] using this
      have hpos : (0 : ℝ) < δ / (8 * ((n : ℝ) + 1)) := by positivity
      exact hpos.ne' (Complex.ofReal_eq_zero.1 this)
    have hut : Tendsto u atTop (𝓝[≠] r₁) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Eventually.of_forall hune)
      have h0 : Tendsto (fun n : ℕ => δ / (8 * ((n : ℝ) + 1))) atTop (𝓝 0) := by
        have : Tendsto (fun n : ℕ => (8 * ((n : ℝ) + 1))) atTop atTop := by
          refine Tendsto.const_mul_atTop (by norm_num) ?_
          exact tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
        exact this.const_div_atTop δ
      have := (Complex.continuous_ofReal.tendsto 0).comp h0
      simpa [hu] using (tendsto_const_nhds (x := r₁)).add this
    refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun n t => slope (fun r => φ r t) r₁ (u n))
      (fun n => ?_) ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_uIoc
      simp only [slope_def_field]
      refine ContinuousOn.div_const (((hcontt _ (hun n)).sub (hcontt _ hr₁b)).mono ?_) _
      exact fun t ht => hIoc t ht
    · refine (ae_restrict_iff' measurableSet_uIoc).2 (Eventually.of_forall fun t ht => ?_)
      exact (hasDerivAt_iff_tendsto_slope.1 (hdiffAt t (hIoc t ht) r₁ (mem_ball_self hδ4))).comp
        hut
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := 1) (F := φ) (F' := fun x t => deriv (fun r => φ r t) x)
    (x₀ := r₁) (bound := fun _ => M / (δ / 4)) hball
    (Filter.mem_of_superset hball fun x hx => by
      refine ContinuousOn.aestronglyMeasurable ((hcontt x ?_).mono fun t ht => hIoc t ht)
        measurableSet_uIoc
      exact ball_subset_closedBall (hsub x hx (mem_closedBall_self hδ4.le)))
    ((hcontt r₁ hr₁b).intervalIntegrable_of_Icc zero_le_one) hF'meas
    (Eventually.of_forall fun t ht x hx => hbound t (hIoc t ht) x hx)
    intervalIntegrable_const
    (Eventually.of_forall fun t ht x hx => hdiffAt t (hIoc t ht) x hx)
  exact key.2.differentiableAt


/-! ## The analytic implicit function theorem with a uniqueness polydisc -/

open SemialgMoments.ArithVar.Two SemialgMoments.Monodromy

/-- **Analytic branch with a uniqueness polydisc.**  At a point `u = ((r, x), w)` of `P = 0`
(complex `r`) with `∂P/∂w ≠ 0` and `D ≠ 0`, there are an analytic branch `W` near `(r, x)` and
radii `δ ≤ ε` such that over `ball (r, x) δ` the branch is a root, stays in `ball w (ε/2)`,
avoids `D = 0`, and is the only root in `ball w ε`. -/
theorem exists_cplx_branch (P D : KZ.Qbar[X][X][X]) (u : (ℂ × ℂ) × ℂ) (h0 : Two.evC P u = 0)
    (hd : Two.evC (derivative P) u ≠ 0) (hD : Two.evC D u ≠ 0) :
    ∃ (W : ℂ × ℂ → ℂ) (δ ε : ℝ), 0 < δ ∧ δ ≤ ε ∧ W u.1 = u.2 ∧
      (∀ v ∈ ball u.1 δ, AnalyticAt ℂ W v ∧ Two.evC P (v, W v) = 0 ∧ dist (W v) u.2 < ε / 2 ∧
        Two.evC D (v, W v) ≠ 0) ∧
      ∀ v : (ℂ × ℂ) × ℂ, v.1 ∈ ball u.1 ε → v.2 ∈ ball u.2 ε → Two.evC P v = 0 → v.2 = W v.1 := by
  have ha : AnalyticAt ℂ (Two.evC P) u := analyticAt_evC P u
  have hder : HasDerivAt (fun t => Two.evC P (u.1, t))
      ((spec (spec3C P u.1.1) u.1.2).derivative.eval u.2) u.2 :=
    (spec (spec3C P u.1.1) u.1.2).hasDerivAt u.2
  have hd' : (spec (spec3C P u.1.1) u.1.2).derivative.eval u.2 ≠ 0 := by
    rw [derivative_spec_spec3C]; exact hd
  have hi : (fderiv ℂ (Two.evC P) u ∘L .inr ℂ (ℂ × ℂ) ℂ).IsInvertible := by
    have h1 : HasFDerivAt (fun t => Two.evC P (u.1, t))
        ((fderiv ℂ (Two.evC P) u).comp (ContinuousLinearMap.inr ℂ (ℂ × ℂ) ℂ)) u.2 :=
      ha.differentiableAt.hasFDerivAt.comp (f := fun t : ℂ => (u.1, t)) u.2
        (hasFDerivAt_prodMk_right u.1 u.2)
    rw [h1.unique hder.hasFDerivAt]
    exact ⟨ContinuousLinearEquiv.unitsEquivAut _ (Units.mk0 _ hd'), rfl⟩
  have hc := ha.contDiffAt (n := ⊤)
  have pn : ((⊤ : WithTop ℕ∞)) ≠ 0 := by simp
  set ψ := hc.implicitFunction pn hi with hψdef
  have hψa : AnalyticAt ℂ ψ u.1 := (hc.contDiffAt_implicitFunction pn hi).analyticAt
  have hψu : ψ u.1 = u.2 := hc.implicitFunction_apply_self pn hi
  have hiff := hc.eventually_apply_eq_iff_implicitFunction pn hi
  obtain ⟨ε, hε, hεb⟩ := Metric.eventually_nhds_iff_ball.1 hiff
  have hDc : ∀ᶠ v in 𝓝 u.1, Two.evC D (v, ψ v) ≠ 0 := by
    have hcont : ContinuousAt (fun v => Two.evC D (v, ψ v)) u.1 :=
      (analyticAt_evC D _).continuousAt.comp (continuousAt_id.prodMk hψa.continuousAt)
    have : Two.evC D (u.1, ψ u.1) ≠ 0 := by rw [hψu]; exact hD
    exact hcont.eventually_ne this
  have hWc : ∀ᶠ v in 𝓝 u.1, dist (ψ v) u.2 < ε / 2 := by
    have := hψa.continuousAt.eventually (ball_mem_nhds (ψ u.1) (half_pos hε))
    filter_upwards [this] with v hv
    rw [← hψu]; exact hv
  obtain ⟨δ₀, hδ₀, hδ₀b⟩ := Metric.eventually_nhds_iff_ball.1
    (hψa.eventually_analyticAt.and (hDc.and hWc))
  refine ⟨ψ, min δ₀ ε, ε, lt_min hδ₀ hε, min_le_right _ _, hψu, fun v hv => ?_, ?_⟩
  · have hv₀ := hδ₀b v (ball_subset_ball (min_le_left _ _) hv)
    refine ⟨hv₀.1, ?_, hv₀.2.2, hv₀.2.1⟩
    have hmem : (v, ψ v) ∈ ball u ε := by
      rw [mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨(ball_subset_ball (min_le_right _ _) hv), by linarith [hv₀.2.2]⟩
    have := (hεb _ hmem).2 rfl
    rw [this]; exact h0
  · intro v hv1 hv2 hv0
    have hmem : v ∈ ball u ε := by
      rw [mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨hv1, hv2⟩
    exact ((hεb v hmem).1 (by rw [hv0, h0])).symm


/-! ## Primitives along segments and along pieces of a path -/

/-- The increment of a primitive is the integral along the segment. -/
theorem sub_eq_integral_segment {G g : ℂ → ℂ} {U : Set ℂ} (hconv : Convex ℝ U)
    (hG : ∀ z ∈ U, HasDerivAt G (g z) z) (hg : ContinuousOn g U) {a b : ℂ} (ha : a ∈ U)
    (hb : b ∈ U) :
    G b - G a = ∫ t in (0:ℝ)..1, g (a + t * (b - a)) * (b - a) := by
  have hseg : ∀ t ∈ Icc (0:ℝ) 1, a + (t : ℂ) * (b - a) ∈ U := fun t ht => by
    have := hconv.add_smul_sub_mem ha hb ht
    rwa [Complex.real_smul] at this
  have hline : ∀ t : ℝ, HasDerivAt (fun t : ℝ => a + (t : ℂ) * (b - a)) (b - a) t := by
    intro t
    have := ((hasDerivAt_id t).ofReal_comp).mul_const (b - a)
    simpa using this.const_add a
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => G (a + t * (b - a)))]
  · simp
  · intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    exact (hG _ (hseg t ht)).comp t (hline t)
  · refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    refine ContinuousOn.mul ?_ continuousOn_const
    exact hg.comp (by fun_prop) hseg

/-- **Increment of a continuation of primitives along a piece** on which the integrand is `g`,
with a primitive `G` on an open set containing the piece. -/
theorem increment_piece {p : ℂ[X][X]} {R : ℂ → ℂ → ℂ} {γ : I → ℂ × ℂ} (hγ : Continuous γ)
    {Φ : I → ℂ → ℂ} (hΦ : IsPrimAlong p R γ Φ) {a b : ℝ} (hab : a ≤ b) (ha : 0 ≤ a)
    (hb : b ≤ 1) {G g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hG : ∀ z ∈ U, HasDerivAt G (g z) z)
    (hmem : ∀ τ : I, a ≤ (τ : ℝ) → (τ : ℝ) ≤ b →
      (γ τ).1 ∈ U ∧ ∀ᶠ z in 𝓝 (γ τ).1, R z (brAt p (γ τ) z) = g z) :
    Φ (projIcc 0 1 zero_le_one b) (γ (projIcc 0 1 zero_le_one b)).1 -
        Φ (projIcc 0 1 zero_le_one a) (γ (projIcc 0 1 zero_le_one a)).1 =
      G (γ (projIcc 0 1 zero_le_one b)).1 - G (γ (projIcc 0 1 zero_le_one a)).1 := by
  set pr : ℝ → I := projIcc 0 1 zero_le_one with hpr
  set H : ℝ → ℂ := fun t => Φ (pr t) (γ (pr t)).1 - G (γ (pr t)).1 with hH
  have hloc : ∀ t ∈ Icc a b, ∀ᶠ t' in 𝓝 t, H t' = H t := by
    intro t ht
    have hτ : a ≤ ((pr t : I) : ℝ) ∧ ((pr t : I) : ℝ) ≤ b := by
      rw [hpr, projIcc_of_mem _ ⟨ha.trans ht.1, ht.2.trans hb⟩]; exact ht
    obtain ⟨hU', hR⟩ := hmem (pr t) hτ.1 hτ.2
    -- `Φ (pr t)` and `G` differ by a constant near `γ (pr t)`
    have hE : Φ (pr t) =ᶠ[𝓝 (γ (pr t)).1] fun z => G z + H t := by
      refine eventuallyEq_of_hasDerivAt (g := g) ?_ ?_ (by simp [hH])
      · filter_upwards [hΦ.2 (pr t), hR] with z hz hz'
        rw [← hz']; exact hz
      · filter_upwards [hU.mem_nhds hU'] with z hz
        exact (hG z hz).add_const _
    have hc : Continuous fun t' => (γ (pr t')).1 :=
      continuous_fst.comp (hγ.comp continuous_projIcc)
    have h1 : ∀ᶠ t' in 𝓝 t, Φ (pr t') =ᶠ[𝓝 (γ (pr t')).1] Φ (pr t) :=
      (continuous_projIcc.tendsto t).eventually (hΦ.1.locally_eq (pr t))
    have h2 : ∀ᶠ t' in 𝓝 t, Φ (pr t) (γ (pr t')).1 = G (γ (pr t')).1 + H t :=
      (hc.tendsto t).eventually hE
    filter_upwards [h1, h2] with t' h1 h2
    simp only [hH] at h2 ⊢
    rw [h1.self_of_nhds, h2]; ring
  have hderiv : ∀ t ∈ Icc a b, HasDerivAt H 0 t := fun t ht =>
    (hasDerivAt_const t (H t)).congr_of_eventuallyEq (hloc t ht)
  have hconst := constant_of_has_deriv_right_zero (f := H) (a := a) (b := b)
    (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hderiv t (Ico_subset_Icc_self ht)).hasDerivWithinAt) b ⟨hab, le_rfl⟩
  simp only [hH] at hconst
  linear_combination hconst


/-- **The period as a sum of segment integrals.**  Subdivide `[0, 1]` into `n` pieces; on the
`i`-th piece the path stays over the disc `U i = ball (xc i) (d i)`, on which the integrand is the
holomorphic function `g i`; consecutive integrands agree on the intersections, which contain the
points `ξ i`.  Then the period is the sum of the segment integrals of `g i` from `A i` to `B i`,
with `A 0`, `B (n - 1)` the end points of the path and all other `A i`, `B i` the points `ξ`. -/
theorem per_eq_sum_segments {p : ℂ[X][X]} {R : ℂ → ℂ → ℂ} {γ : I → ℂ × ℂ} (hγ : Continuous γ)
    (hon : ∀ τ, OnCurve p (γ τ)) (hR : ∀ τ, AnalyticAt ℂ (fun q : ℂ × ℂ => R q.1 q.2) (γ τ))
    {n : ℕ} (hn : 0 < n) (xc : ℕ → ℂ) (d : ℕ → ℝ) (g : ℕ → ℂ → ℂ)
    (hg : ∀ i < n, DifferentiableOn ℂ (g i) (ball (xc i) (d i)))
    (hpiece : ∀ i < n, ∀ τ : I, (i : ℝ) / n ≤ τ → (τ : ℝ) ≤ ((i : ℝ) + 1) / n →
      (γ τ).1 ∈ ball (xc i) (d i) ∧ ∀ᶠ z in 𝓝 (γ τ).1, R z (brAt p (γ τ) z) = g i z)
    (hglue : ∀ i, i + 1 < n → EqOn (g i) (g (i + 1)) (ball (xc i) (d i) ∩ ball (xc (i + 1)) (d (i + 1))))
    (ξ : ℕ → ℂ) (hξ : ∀ i, i + 1 < n → ξ (i + 1) ∈ ball (xc i) (d i) ∩ ball (xc (i + 1)) (d (i + 1)))
    (A B : ℕ → ℂ) (hA : ∀ i < n, A i = if i = 0 then (γ 0).1 else ξ i)
    (hB : ∀ i < n, B i = if i + 1 = n then (γ 1).1 else ξ (i + 1)) :
    per p R γ = ∑ i ∈ Finset.range n,
      ∫ t in (0:ℝ)..1, g i (A i + t * (B i - A i)) * (B i - A i) := by
  classical
  obtain ⟨Φ, hΦ⟩ := exists_isPrimAlong hγ hon hR
  rw [per_eq' hγ hΦ]
  have hex : ∀ i, ∃ G : ℂ → ℂ, i < n → ∀ z ∈ ball (xc i) (d i), HasDerivAt G (g i z) z := by
    intro i
    by_cases hi : i < n
    · obtain ⟨G, hG⟩ := (hg i hi).isExactOn_ball
      exact ⟨G, fun _ => hG⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose G hG using hex
  set pr : ℝ → I := projIcc 0 1 zero_le_one with hpr
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hprmem : ∀ j : ℕ, j ≤ n → ((pr ((j : ℝ) / n) : I) : ℝ) = (j : ℝ) / n := by
    intro j hj
    rw [hpr, projIcc_of_mem]
    refine ⟨by positivity, ?_⟩
    rw [div_le_one hnR]; exact_mod_cast hj
  -- `pr (j / n)` lies on the pieces `j - 1` and `j`
  have hon_piece : ∀ i < n, ∀ j : ℕ, (j = i ∨ j = i + 1) →
      (γ (pr ((j : ℝ) / n))).1 ∈ ball (xc i) (d i) := by
    intro i hi j hj
    have hjn : j ≤ n := by omega
    refine (hpiece i hi _ ?_ ?_).1 <;> rw [hprmem j hjn]
    · apply div_le_div_of_nonneg_right _ hnR.le
      rcases hj with rfl | rfl <;> push_cast <;> linarith
    · apply div_le_div_of_nonneg_right _ hnR.le
      rcases hj with rfl | rfl <;> push_cast <;> linarith
  -- increments on the pieces
  have hincr : ∀ i < n,
      Φ (pr (((i + 1 : ℕ) : ℝ) / n)) (γ (pr (((i + 1 : ℕ) : ℝ) / n))).1 -
        Φ (pr ((i : ℝ) / n)) (γ (pr ((i : ℝ) / n))).1 =
      G i (γ (pr (((i + 1 : ℕ) : ℝ) / n))).1 - G i (γ (pr ((i : ℝ) / n))).1 := by
    intro i hi
    have e : (((i + 1 : ℕ) : ℝ) / n) = ((i : ℝ) + 1) / n := by push_cast; ring
    rw [e]
    refine increment_piece hγ hΦ (div_le_div_of_nonneg_right (by linarith) hnR.le)
      (by positivity) ?_ isOpen_ball (hG i hi) fun τ h1 h2 => hpiece i hi τ h1 h2
    rw [div_le_one hnR]; exact_mod_cast hi
  -- telescoping
  set F : ℕ → ℂ := fun j => Φ (pr ((j : ℝ) / n)) (γ (pr ((j : ℝ) / n))).1 with hF
  have hF0 : F 0 = Φ 0 (γ 0).1 := by
    simp only [hF, CharP.cast_eq_zero, zero_div]
    rw [show pr 0 = 0 from by rw [hpr]; exact projIcc_left _]
  have hFn : F n = Φ 1 (γ 1).1 := by
    simp only [hF]
    rw [div_self hnR.ne', show pr 1 = 1 from by rw [hpr]; exact projIcc_right _]
  have htel : Φ 1 (γ 1).1 - Φ 0 (γ 0).1 = ∑ i ∈ Finset.range n, (F (i + 1) - F i) := by
    rw [Finset.sum_range_sub, hF0, hFn]
  rw [htel]
  -- correction terms at the junctions
  set e : ℕ → ℂ := fun j => if j = 0 ∨ n ≤ j then 0 else
    G j (γ (pr ((j : ℝ) / n))).1 - G j (ξ j) with he
  have hstep : ∀ i < n, F (i + 1) - F i = (G i (B i) - G i (A i)) + (e (i + 1) - e i) := by
    intro i hi
    rw [hF]
    simp only
    rw [hincr i hi]
    have hBi : G i (γ (pr (((i + 1 : ℕ) : ℝ) / n))).1 = G i (B i) + e (i + 1) := by
      rw [hB i hi]
      by_cases h : i + 1 = n
      · have he1 : e (i + 1) = 0 := by simp [he, h]
        rw [ite_eq_left h, he1, add_zero, h, div_self hnR.ne',
          show pr 1 = 1 from by rw [hpr]; exact projIcc_right _]
      · have hlt : i + 1 < n := by omega
        rw [ite_eq_right h]
        have he1 : e (i + 1) = G (i + 1) (γ (pr (((i + 1 : ℕ) : ℝ) / n))).1 - G (i + 1) (ξ (i + 1)) := by
          simp only [he]; rw [ite_eq_right (by omega)]
        rw [he1]
        -- `G i - G (i + 1)` is constant on the intersection of the discs
        set V := ball (xc i) (d i) ∩ ball (xc (i + 1)) (d (i + 1)) with hV
        have hVo : IsOpen V := isOpen_ball.inter isOpen_ball
        have hVc : Convex ℝ V := (convex_ball _ _).inter (convex_ball _ _)
        have hd1 : DifferentiableOn ℂ (G i) V := fun z hz =>
          (hG i hi z hz.1).differentiableAt.differentiableWithinAt
        have hd2 : DifferentiableOn ℂ (G (i + 1)) V := fun z hz =>
          (hG (i + 1) hlt z hz.2).differentiableAt.differentiableWithinAt
        obtain ⟨a, ha⟩ := hVo.exists_eq_add_of_deriv_eq hVc.isPreconnected hd1 hd2
          fun z hz => by
            rw [(hG i hi z hz.1).deriv, (hG (i + 1) hlt z hz.2).deriv]
            exact hglue i hlt hz
        have hp1 : (γ (pr (((i + 1 : ℕ) : ℝ) / n))).1 ∈ V :=
          ⟨hon_piece i hi (i + 1) (Or.inr rfl), hon_piece (i + 1) hlt (i + 1) (Or.inl rfl)⟩
        rw [ha hp1, ha (hξ i hlt)]
        ring
    have hAi : G i (γ (pr ((i : ℝ) / n))).1 = G i (A i) + e i := by
      rw [hA i hi]
      by_cases h : i = 0
      · subst h
        have he0 : e 0 = 0 := by simp [he]
        rw [ite_eq_left rfl, he0, add_zero, CharP.cast_eq_zero, zero_div,
          show pr 0 = 0 from by rw [hpr]; exact projIcc_left _]
      · rw [ite_eq_right h]
        have hei : e i = G i (γ (pr ((i : ℝ) / n))).1 - G i (ξ i) := by
          simp only [he]; rw [ite_eq_right (by omega)]
        rw [hei]; ring
    rw [hBi, hAi]; ring
  rw [Finset.sum_congr rfl fun i hi => hstep i (Finset.mem_range.1 hi), Finset.sum_add_distrib,
    Finset.sum_range_sub]
  have he0 : e 0 = 0 := by simp [he]
  have hen : e n = 0 := by simp [he]
  rw [he0, hen, sub_zero, add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  have hAm : A i ∈ ball (xc i) (d i) := by
    rw [hA i hi']
    split_ifs with h
    · subst h
      have := hon_piece 0 hn 0 (Or.inl rfl)
      rwa [CharP.cast_eq_zero, zero_div, show pr 0 = 0 from by rw [hpr]; exact projIcc_left _]
        at this
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
      exact (hξ j (by omega)).2
  have hBm : B i ∈ ball (xc i) (d i) := by
    rw [hB i hi']
    split_ifs with h
    · have := hon_piece i hi' (i + 1) (Or.inr rfl)
      rwa [show (((i + 1 : ℕ) : ℝ) / n) = 1 by rw [h, div_self hnR.ne'],
        show pr 1 = 1 from by rw [hpr]; exact projIcc_right _] at this
    · exact (hξ i (by omega)).1
  exact sub_eq_integral_segment (convex_ball _ _) (hG i hi') (hg i hi').continuousOn hAm hBm


/-! ## Analyticity of periods along continuous families -/

/-- The coefficient `N/D` with a complex parameter. -/
def RC (N D : KZ.Qbar[X][X][X]) (z : ℂ × ℂ) (w : ℂ) : ℂ :=
  Two.evC N (z, w) / Two.evC D (z, w)

theorem dist_ofReal_ofReal (r r₀ : ℝ) : dist (r : ℂ) (r₀ : ℂ) = dist r r₀ := by
  rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.dist_eq, Real.norm_eq_abs]

/-- **Periods along continuous families are real-analytic.**  For a jointly continuous family
`c r` (`r ∈ J`, `J` open) of paths on the curves `P(r, ·, ·) = 0` over regular points, with
`D ≠ 0` along them, whose end points `x(c r 0)`, `x(c r 1)` are near `r₀` the restrictions of
holomorphic functions, the period `r ↦ per (c r)` is near `r₀` the restriction of a holomorphic
function. -/
theorem per_analytic {P N D : KZ.Qbar[X][X][X]} {J : Set ℝ} (hJ : IsOpen J)
    {c : ℝ → I → ℂ × ℂ} (hc : ContinuousOn (fun q : ℝ × I => c q.1 q.2) (J ×ˢ univ))
    (hon : ∀ r ∈ J, ∀ τ, (c r τ).1 ∈ Regular (spec3 P r) ∧ ev3 P r (c r τ).1 (c r τ).2 = 0)
    (hD : ∀ r ∈ J, ∀ τ, ev3 D r (c r τ).1 (c r τ).2 ≠ 0)
    {r₀ : ℝ} (hr₀ : r₀ ∈ J) {ρ₀ ρ₁ : ℂ → ℂ} (hρ₀ : AnalyticAt ℂ ρ₀ r₀) (hρ₁ : AnalyticAt ℂ ρ₁ r₀)
    (he : ∀ᶠ r in 𝓝 r₀, (c r 0).1 = ρ₀ r ∧ (c r 1).1 = ρ₁ r) :
    ∃ Q : ℂ → ℂ, AnalyticAt ℂ Q r₀ ∧
      ∀ᶠ r in 𝓝 r₀, per (spec3 P r) (Rfun N D r) (c r) = Q r := by
  classical
  have hcr : ∀ r ∈ J, Continuous (c r) := fun r hr =>
    hc.comp_continuous (f := fun τ : I => (r, τ)) (by fun_prop) fun _ => ⟨hr, mem_univ _⟩
  set u : I → (ℂ × ℂ) × ℂ := fun τ => (((r₀ : ℂ), (c r₀ τ).1), (c r₀ τ).2) with hu
  have hdata := fun τ => exists_cplx_branch P D (u τ) (hon r₀ hr₀ τ).2
    (ev3_derivative_ne_zero (hon r₀ hr₀ τ).1 (hon r₀ hr₀ τ).2) (hD r₀ hr₀ τ)
  choose W δ ε hδ hδε hWu hWb hWuniq using hdata
  have hc0 := hcr r₀ hr₀
  -- the Lebesgue subdivision at `r₀`
  set O : I → Set I := fun τ => {τ' | dist (c r₀ τ').1 (c r₀ τ).1 < δ τ / 2 ∧
    dist (c r₀ τ').2 (c r₀ τ).2 < ε τ / 2} with hO
  have hOo : ∀ τ, IsOpen (O τ) := fun τ =>
    (isOpen_lt ((continuous_fst.comp hc0).dist continuous_const) continuous_const).inter
      (isOpen_lt ((continuous_snd.comp hc0).dist continuous_const) continuous_const)
  have hOs : ∀ τ, τ ∈ O τ := fun τ =>
    ⟨by rw [dist_self]; exact half_pos (hδ τ),
      by rw [dist_self]; exact half_pos ((hδ τ).trans_le (hδε τ))⟩
  obtain ⟨L, hL, hLb⟩ := lebesgue_number_lemma_of_metric (s := (univ : Set I)) isCompact_univ hOo
    fun τ _ => mem_iUnion.2 ⟨τ, hOs τ⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / L)
  have hnR : (0 : ℝ) < n := lt_trans (by positivity) hn
  have hn0 : 0 < n := by exact_mod_cast hnR
  have hnL : 1 / (n : ℝ) < L := by
    rw [div_lt_iff₀ hnR]; rw [div_lt_iff₀ hL] at hn; linarith
  set m : ℕ → I := fun i => projIcc 0 1 zero_le_one ((2 * (i : ℝ) + 1) / (2 * n)) with hm
  choose t ht using fun i : ℕ => hLb (m i) (mem_univ _)
  have hpieceO : ∀ i < n, ∀ τ : I, (i : ℝ) / n ≤ τ → (τ : ℝ) ≤ ((i : ℝ) + 1) / n →
      τ ∈ O (t i) := by
    intro i hi τ h1 h2
    refine ht i ?_
    have hiR : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
    have hmv : ((m i : I) : ℝ) = (2 * (i : ℝ) + 1) / (2 * n) := by
      show ((projIcc 0 1 zero_le_one ((2 * (i : ℝ) + 1) / (2 * n)) : I) : ℝ) = _
      rw [projIcc_of_mem]
      refine ⟨by positivity, ?_⟩
      rw [div_le_one (by positivity)]; linarith
    rw [mem_ball, Subtype.dist_eq, hmv, Real.dist_eq]
    have e1 : (i : ℝ) / n = (2 * (i : ℝ) + 1) / (2 * n) - 1 / (2 * n) := by field_simp; ring
    have e2 : ((i : ℝ) + 1) / n = (2 * (i : ℝ) + 1) / (2 * n) + 1 / (2 * n) := by
      field_simp; ring
    have h3 : 1 / (2 * (n : ℝ)) < L := by
      have : 1 / (2 * (n : ℝ)) ≤ 1 / n := by
        apply one_div_le_one_div_of_le hnR; linarith
      linarith
    rw [abs_lt]; constructor <;> linarith
  -- uniform closeness of `c r` to `c r₀`
  set κ : ℝ := (Finset.range n).inf' (Finset.nonempty_range_iff.2 hn0.ne')
    (fun i => min (δ (t i)) (ε (t i))) with hκ
  have hκpos : 0 < κ := by
    rw [hκ, Finset.lt_inf'_iff]
    exact fun i _ => lt_min (hδ _) ((hδ _).trans_le (hδε _))
  have hκle : ∀ i < n, κ ≤ δ (t i) ∧ κ ≤ ε (t i) := fun i hi =>
    le_min_iff.1 (Finset.inf'_le _ (Finset.mem_range.2 hi))
  have hUnif := Metric.tendstoUniformly_iff.1
    (ContinuousOn.tendstoUniformly (hJ.mem_nhds hr₀) hc) (κ / 2) (half_pos hκpos)
  -- the data along the path at `r₀`
  set ξ : ℕ → ℂ := fun j => (c r₀ (projIcc 0 1 zero_le_one ((j : ℝ) / n))).1 with hξ
  have hprmem : ∀ j : ℕ, j ≤ n →
      ((projIcc 0 1 zero_le_one ((j : ℝ) / n) : I) : ℝ) = (j : ℝ) / n := by
    intro j hj
    rw [projIcc_of_mem]
    refine ⟨by positivity, ?_⟩
    rw [div_le_one hnR]; exact_mod_cast hj
  have hξmem : ∀ i < n, ∀ j : ℕ, (j = i ∨ j = i + 1) →
      dist (ξ j) (c r₀ (t i)).1 < δ (t i) / 2 := by
    intro i hi j hj
    have hjn : j ≤ n := by omega
    refine (hpieceO i hi _ ?_ ?_).1 <;> rw [hprmem j hjn]
    · apply div_le_div_of_nonneg_right _ hnR.le
      rcases hj with rfl | rfl <;> push_cast <;> linarith
    · apply div_le_div_of_nonneg_right _ hnR.le
      rcases hj with rfl | rfl <;> push_cast <;> linarith
  have hξ0 : ξ 0 = (c r₀ 0).1 := by
    simp only [hξ, CharP.cast_eq_zero, zero_div]; rw [projIcc_left]; rfl
  have hξn : ξ n = (c r₀ 1).1 := by
    simp only [hξ]; rw [div_self hnR.ne', projIcc_right]; rfl
  have hρ₀r₀ : ρ₀ r₀ = ξ 0 := by rw [hξ0]; exact he.self_of_nhds.1.symm
  have hρ₁r₀ : ρ₁ r₀ = ξ n := by rw [hξn]; exact he.self_of_nhds.2.symm
  -- the integrands
  set f : ℕ → ℂ × ℂ → ℂ := fun i z => RC N D z (W (t i) z) with hf
  have hfa : ∀ i, ∀ z ∈ ball (u (t i)).1 (δ (t i)), AnalyticAt ℂ (f i) z := by
    intro i z hz
    obtain ⟨hWa, -, -, hDne⟩ := hWb (t i) z hz
    have h2 : AnalyticAt ℂ (fun z => (z, W (t i) z)) z := analyticAt_id.prod hWa
    exact ((analyticAt_evC N _).comp h2).div ((analyticAt_evC D _).comp h2) hDne
  have hball : ∀ i, ∀ (r' x : ℂ), dist r' r₀ < δ (t i) → dist x (c r₀ (t i)).1 < δ (t i) →
      (r', x) ∈ ball (u (t i)).1 (δ (t i)) := by
    intro i r' x h1 h2
    rw [mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨h1, h2⟩
  set A : ℕ → ℂ → ℂ := fun i => if i = 0 then ρ₀ else fun _ => ξ i with hA
  set B : ℕ → ℂ → ℂ := fun i => if i + 1 = n then ρ₁ else fun _ => ξ (i + 1) with hB
  set Q : ℂ → ℂ := fun r' => ∑ i ∈ Finset.range n, ∫ s in (0:ℝ)..1,
    f i (r', A i r' + s * (B i r' - A i r')) * (B i r' - A i r') with hQ
  -- a neighbourhood of `r₀` in `ℂ` on which all segments stay in the polydiscs
  have hnbhd : ∀ᶠ r' in 𝓝 (r₀ : ℂ), AnalyticAt ℂ ρ₀ r' ∧ AnalyticAt ℂ ρ₁ r' ∧
      dist (ρ₀ r') (ξ 0) < δ (t 0) / 2 ∧ dist (ρ₁ r') (ξ n) < δ (t (n - 1)) / 2 ∧
      dist r' r₀ < κ := by
    refine hρ₀.eventually_analyticAt.and (hρ₁.eventually_analyticAt.and
      (((hρ₀.continuousAt.eventually (ball_mem_nhds _ (half_pos (hδ (t 0))))).mono
        fun r' h => by rw [← hρ₀r₀]; exact h).and
      (((hρ₁.continuousAt.eventually (ball_mem_nhds _ (half_pos (hδ (t (n - 1)))))).mono
        fun r' h => by rw [← hρ₁r₀]; exact h).and (ball_mem_nhds _ hκpos))))
  obtain ⟨ρ, hρ, hρb⟩ := Metric.eventually_nhds_iff_ball.1 hnbhd
  have hAB : ∀ i < n, ∀ r' ∈ ball (r₀ : ℂ) ρ,
      dist (A i r') (c r₀ (t i)).1 < δ (t i) ∧ dist (B i r') (c r₀ (t i)).1 < δ (t i) := by
    intro i hi r' hr'
    obtain ⟨-, -, h0, h1, -⟩ := hρb r' hr'
    constructor
    · by_cases h : i = 0
      · subst h
        simp only [hA, ite_true]
        have := hξmem 0 hn0 0 (Or.inl rfl)
        linarith [dist_triangle (ρ₀ r') (ξ 0) (c r₀ (t 0)).1]
      · simp only [hA, ite_eq_right h]
        linarith [hξmem i hi i (Or.inl rfl), hδ (t i)]
    · by_cases h : i + 1 = n
      · simp only [hB, ite_eq_left h]
        have hi' : i = n - 1 := by omega
        have := hξmem i hi (i + 1) (Or.inr rfl)
        rw [h] at this
        rw [hi'] at this ⊢
        linarith [dist_triangle (ρ₁ r') (ξ n) (c r₀ (t (n - 1))).1]
      · simp only [hB, ite_eq_right h]
        linarith [hξmem i hi (i + 1) (Or.inr rfl), hδ (t i)]
  have hseg : ∀ i < n, ∀ r' ∈ ball (r₀ : ℂ) ρ, ∀ s ∈ Icc (0:ℝ) 1,
      (r', A i r' + s * (B i r' - A i r')) ∈ ball (u (t i)).1 (δ (t i)) := by
    intro i hi r' hr' s hs
    obtain ⟨h1, h2⟩ := hAB i hi r' hr'
    refine hball i r' _ ?_ ?_
    · have := (hρb r' hr').2.2.2.2
      linarith [(hκle i hi).1]
    · have hconv := (convex_ball (c r₀ (t i)).1 (δ (t i))).add_smul_sub_mem
        (mem_ball.2 h1) (mem_ball.2 h2) hs
      rwa [Complex.real_smul] at hconv
  have hAcont : ∀ i, ∀ r' ∈ ball (r₀ : ℂ) ρ, AnalyticAt ℂ (A i) r' := by
    intro i r' hr'
    by_cases h : i = 0
    · simp only [hA, h, ite_true]; exact (hρb r' hr').1
    · simp only [hA, ite_eq_right h]; exact analyticAt_const
  have hBcont : ∀ i, ∀ r' ∈ ball (r₀ : ℂ) ρ, AnalyticAt ℂ (B i) r' := by
    intro i r' hr'
    by_cases h : i + 1 = n
    · simp only [hB, h, ite_true]; exact (hρb r' hr').2.1
    · simp only [hB, ite_eq_right h]; exact analyticAt_const
  -- `Q` is holomorphic at `r₀`
  have hQa : AnalyticAt ℂ Q r₀ := by
    refine Finset.analyticAt_fun_sum _ fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    have hρ2 : 0 < ρ / 2 := half_pos hρ
    have hsub : closedBall (r₀ : ℂ) (ρ / 2) ⊆ ball (r₀ : ℂ) ρ :=
      closedBall_subset_ball (half_lt_self hρ)
    -- the integrand is analytic in `r'` for each `s`
    have hφa : ∀ r' ∈ ball (r₀ : ℂ) ρ, ∀ s ∈ Icc (0:ℝ) 1, AnalyticAt ℂ
        (fun r'' => f i (r'', A i r'' + s * (B i r'' - A i r'')) * (B i r'' - A i r'')) r' := by
      intro r' hr' s hs
      have hAr := hAcont i r' hr'
      have hBr := hBcont i r' hr'
      have h2 : AnalyticAt ℂ (fun r'' => (r'', A i r'' + s * (B i r'' - A i r''))) r' :=
        analyticAt_id.prod (hAr.add (analyticAt_const.mul (hBr.sub hAr)))
      exact ((hfa i _ (hseg i hi' r' hr' s hs)).comp
        (f := fun r'' => (r'', A i r'' + s * (B i r'' - A i r''))) h2).mul (hBr.sub hAr)
    refine analyticAt_integral_param hρ2 ?_ fun s hs => fun r' hr' =>
      (hφa r' (ball_subset_ball (half_le_self hρ.le) hr') s hs).differentiableAt.differentiableWithinAt
    intro p hp
    obtain ⟨hp1, hp2⟩ := hp
    have hpr := hsub hp1
    have hAr := (hAcont i _ hpr).continuousAt
    have hBr := (hBcont i _ hpr).continuousAt
    have hcA : ContinuousAt (fun q : ℂ × ℝ => A i q.1) p := hAr.comp continuousAt_fst
    have hcB : ContinuousAt (fun q : ℂ × ℝ => B i q.1) p := hBr.comp continuousAt_fst
    have hcs : ContinuousAt (fun q : ℂ × ℝ => ((q.2 : ℝ) : ℂ)) p :=
      (Complex.continuous_ofReal.comp continuous_snd).continuousAt
    have h2 : ContinuousAt (fun q : ℂ × ℝ => (q.1, A i q.1 + q.2 * (B i q.1 - A i q.1))) p :=
      continuousAt_fst.prodMk (hcA.add (hcs.mul (hcB.sub hcA)))
    have h3 : ContinuousAt (f i) (p.1, A i p.1 + p.2 * (B i p.1 - A i p.1)) :=
      (hfa i _ (hseg i hi' p.1 hpr p.2 hp2)).continuousAt
    exact ((ContinuousAt.comp (f := fun q : ℂ × ℝ => (q.1, A i q.1 + q.2 * (B i q.1 - A i q.1)))
      h3 h2).mul (hcB.sub hcA)).continuousWithinAt
  refine ⟨Q, hQa, ?_⟩
  -- the period equals `Q` for real `r` near `r₀`
  have hreal : ∀ᶠ r : ℝ in 𝓝 r₀, (r : ℂ) ∈ ball (r₀ : ℂ) ρ :=
    (Complex.continuous_ofReal.tendsto r₀).eventually (ball_mem_nhds _ hρ)
  filter_upwards [hJ.mem_nhds hr₀, he, hUnif, hreal] with r hrJ hre hrU hrρ
  have hrκ : dist r r₀ < κ := by
    have := (hρb _ hrρ).2.2.2.2
    rwa [dist_ofReal_ofReal] at this
  -- the branch along the path at `r`
  have hbr : ∀ i < n, ∀ τ : I, (i : ℝ) / n ≤ τ → (τ : ℝ) ≤ ((i : ℝ) + 1) / n →
      ((r : ℂ), (c r τ).1) ∈ ball (u (t i)).1 (δ (t i)) ∧
      (c r τ).2 ∈ ball (u (t i)).2 (ε (t i)) ∧ (c r τ).2 = W (t i) ((r : ℂ), (c r τ).1) := by
    intro i hi τ h1 h2
    obtain ⟨hO1, hO2⟩ := hpieceO i hi τ h1 h2
    have hcl := hrU τ
    have hd1 : dist (c r τ).1 (c r₀ τ).1 < κ / 2 :=
      lt_of_le_of_lt (by rw [dist_comm (c r₀ τ), Prod.dist_eq]; exact le_max_left _ _) hcl
    have hd2 : dist (c r τ).2 (c r₀ τ).2 < κ / 2 :=
      lt_of_le_of_lt (by rw [dist_comm (c r₀ τ), Prod.dist_eq]; exact le_max_right _ _) hcl
    obtain ⟨hk1, hk2⟩ := hκle i hi
    have hx : dist (c r τ).1 (c r₀ (t i)).1 < δ (t i) := by
      linarith [dist_triangle (c r τ).1 (c r₀ τ).1 (c r₀ (t i)).1]
    have hw : dist (c r τ).2 (c r₀ (t i)).2 < ε (t i) := by
      linarith [dist_triangle (c r τ).2 (c r₀ τ).2 (c r₀ (t i)).2]
    have hm1 : ((r : ℂ), (c r τ).1) ∈ ball (u (t i)).1 (δ (t i)) :=
      hball i _ _ (by rw [dist_ofReal_ofReal]; linarith) hx
    refine ⟨hm1, hw, ?_⟩
    exact hWuniq (t i) (((r : ℂ), (c r τ).1), (c r τ).2) (ball_subset_ball (hδε _) hm1) hw
      (hon r hrJ τ).2
  -- apply the segment decomposition at `r`
  have hon' : ∀ τ, OnCurve (spec3 P r) (c r τ) := fun τ => hon r hrJ τ
  have hR : ∀ τ, AnalyticAt ℂ (fun q : ℂ × ℂ => Rfun N D r q.1 q.2) (c r τ) := fun τ =>
    analyticAt_rfun N D r (hD r hrJ τ)
  have hgdiff : ∀ i < n, DifferentiableOn ℂ (fun z => f i ((r : ℂ), z))
      (ball (c r₀ (t i)).1 (δ (t i))) := by
    intro i hi z hz
    have hm : ((r : ℂ), z) ∈ ball (u (t i)).1 (δ (t i)) :=
      hball i _ _ (by rw [dist_ofReal_ofReal]; linarith [(hκle i hi).1]) hz
    exact ((hfa i _ hm).comp (analyticAt_const.prod analyticAt_id)).differentiableAt.differentiableWithinAt
  have hWr : ∀ i < n, ∀ z ∈ ball (c r₀ (t i)).1 (δ (t i)),
      ((r : ℂ), z) ∈ ball (u (t i)).1 (δ (t i)) := fun i hi z hz =>
    hball i _ _ (by rw [dist_ofReal_ofReal]; linarith [(hκle i hi).1]) hz
  have hper := per_eq_sum_segments (hcr r hrJ) hon' hR hn0 (fun i => (c r₀ (t i)).1)
    (fun i => δ (t i)) (fun i z => f i ((r : ℂ), z)) hgdiff
    (by
      intro i hi τ h1 h2
      obtain ⟨hm1, -, hw⟩ := hbr i hi τ h1 h2
      have hx : (c r τ).1 ∈ ball (c r₀ (t i)).1 (δ (t i)) := by
        rw [mem_ball, ← mem_ball]
        have := hm1; rw [mem_ball, Prod.dist_eq, max_lt_iff] at this; exact this.2
      refine ⟨hx, ?_⟩
      -- the branch through `c r τ` is `W (t i) (r, ·)`
      have hq : OnCurve (spec3 P r) (c r τ) := hon' τ
      set e : Curve (spec3 P r) := ⟨c r τ, hq⟩ with hedef
      have hWc : ContinuousAt (fun z => W (t i) ((r : ℂ), z)) (c r τ).1 :=
        ((hWb (t i) _ hm1).1.continuousAt).comp (continuousAt_const.prodMk continuousAt_id)
      have hroot : ∀ᶠ z in 𝓝 (c r τ).1,
          (spec (spec3 P r) z).eval (W (t i) ((r : ℂ), z)) = 0 := by
        filter_upwards [isOpen_ball.mem_nhds hx] with z hz
        exact (hWb (t i) _ (hWr i hi z hz)).2.1
      have hbu := Curve.branch_unique e hWc hw.symm hroot
      rw [brAt_eq hq]
      filter_upwards [hbu] with z hz
      rw [← hz]; rfl)
    (by
      intro i hi z hz
      have hi0 : i < n := by omega
      -- the branches agree near the junction point, hence on the intersection
      set τj : I := projIcc 0 1 zero_le_one (((i + 1 : ℕ) : ℝ) / n) with hτj
      have hτv : (τj : ℝ) = ((i : ℝ) + 1) / n := by
        rw [hτj, hprmem (i + 1) (by omega)]; push_cast; ring
      obtain ⟨hm1, hmw, hw1⟩ := hbr i hi0 τj (by rw [hτv]; apply div_le_div_of_nonneg_right _ hnR.le; linarith) (by rw [hτv])
      obtain ⟨hm2, -, hw2⟩ := hbr (i + 1) hi τj (by rw [hτv]; push_cast; exact le_rfl)
        (by rw [hτv]; apply div_le_div_of_nonneg_right _ hnR.le; push_cast; linarith)
      set V := ball (c r₀ (t i)).1 (δ (t i)) ∩ ball (c r₀ (t (i + 1))).1 (δ (t (i + 1))) with hV
      have hx1 : (c r τj).1 ∈ V := by
        constructor
        · have := hm1; rw [mem_ball, Prod.dist_eq, max_lt_iff] at this; exact this.2
        · have := hm2; rw [mem_ball, Prod.dist_eq, max_lt_iff] at this; exact this.2
      have hanV : ∀ j < n, AnalyticOnNhd ℂ (fun z => W (t j) ((r : ℂ), z))
          (ball (c r₀ (t j)).1 (δ (t j))) := fun j hj z hz =>
        (hWb (t j) _ (hWr j hj z hz)).1.comp (analyticAt_const.prod analyticAt_id)
      have hloc : (fun z => W (t i) ((r : ℂ), z)) =ᶠ[𝓝 (c r τj).1]
          (fun z => W (t (i + 1)) ((r : ℂ), z)) := by
        have hc2 : ContinuousAt (fun z => W (t (i + 1)) ((r : ℂ), z)) (c r τj).1 :=
          ((hWb (t (i + 1)) _ hm2).1.continuousAt).comp
            (continuousAt_const.prodMk continuousAt_id)
        have hv : W (t (i + 1)) ((r : ℂ), (c r τj).1) ∈ ball (u (t i)).2 (ε (t i)) := by
          rw [← hw2]; exact hmw
        filter_upwards [(isOpen_ball.inter isOpen_ball).mem_nhds hx1,
          hc2.eventually (isOpen_ball.mem_nhds hv)]
          with z hz hz2
        refine (hWuniq (t i) (((r : ℂ), z), W (t (i + 1)) ((r : ℂ), z)) ?_ hz2 ?_).symm
        · exact ball_subset_ball (hδε _) (hWr i hi0 z hz.1)
        · exact (hWb (t (i + 1)) _ (hWr (i + 1) hi z hz.2)).2.1
      have heq := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
        ((hanV i hi0).mono inter_subset_left) ((hanV (i + 1) hi).mono inter_subset_right)
        ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected hx1 hloc
      have h' := heq hz
      simp only at h'
      simp only [hf]
      rw [h'])
    ξ (fun i hi => ⟨mem_ball.2 (by linarith [hξmem i (by omega) (i + 1) (Or.inr rfl), hδ (t i)]),
      mem_ball.2 (by linarith [hξmem (i + 1) hi (i + 1) (Or.inl rfl), hδ (t (i + 1))])⟩)
    (fun i => A i r) (fun i => B i r)
    (fun i hi => by
      by_cases h : i = 0
      · simp only [hA, h, ite_true]; exact hre.1.symm
      · simp only [hA, ite_eq_right h])
    (fun i hi => by
      by_cases h : i + 1 = n
      · simp only [hB, h, ite_true]; exact hre.2.symm
      · simp only [hB, ite_eq_right h])
  rw [hper]

end SemialgMoments.ArithVar.VarN.RayOne
