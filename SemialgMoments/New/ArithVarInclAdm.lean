module

public import SemialgMoments.New.CurveContourGlue
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Admissible germs survive continuation through isolated singular points

`New/CurveContourGlue.lean` continues admissible germs (`Adm A C J`: "a branch of `J` modulo the
local system `A`") along paths *inside* the domain `Ω` of the local system.  An analytic
continuation along an arbitrary path may run through the (finitely many) points of `Ωᶜ`, where
the germ happens to be analytic.  This file shows that admissibility, read on punctured
neighbourhoods, is preserved along *every* continuation when `Ωᶜ` is finite:

* `isPreconnected_ball_diff_singleton`: a punctured disc is connected;
* `adm_spread`: a germ analytic on a disc, admissible at one point of the punctured disc, is
  admissible at every point of the punctured disc, provided the punctured disc lies in `Ω`;
* `IsContinuation.adm_punctured`: along any continuation, admissibility at the points near (and
  different from) the start point propagates to the points near (and different from) every
  point of the path.
-/

@[expose] public section
noncomputable section

open Filter Topology Metric Set unitInterval

namespace SemialgMoments.ArithVar.Incl

open SemialgMoments.OneVar Monodromy

/-- A punctured disc in `ℂ` is preconnected. -/
theorem isPreconnected_ball_diff_singleton (c : ℂ) (r : ℝ) :
    IsPreconnected (ball c r \ {c}) := by
  rcases le_or_gt r 0 with hr | hr
  · rw [ball_eq_empty.2 hr, empty_sdiff]; exact isPreconnected_empty
  have hconn : IsConnected ({0}ᶜ : Set ℂ) :=
    isConnected_compl_singleton_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num) 0
  set Φ : ℂ → ℂ := fun z => c + ((r / (1 + ‖z‖) : ℝ) : ℂ) * z with hΦ
  have hΦc : Continuous Φ := by
    refine continuous_const.add (Continuous.mul ?_ continuous_id)
    refine Complex.continuous_ofReal.comp (continuous_const.div (continuous_const.add continuous_norm)
      fun z => by positivity)
  have himg : Φ '' ({0}ᶜ : Set ℂ) = ball c r \ {c} := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hz0 : z ≠ 0 := hz
      have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
      have e : ‖Φ z - c‖ = r * ‖z‖ / (1 + ‖z‖) := by
        simp only [hΦ, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        rw [abs_of_pos (by positivity)]
        ring
      refine ⟨?_, ?_⟩
      · rw [mem_ball, dist_eq_norm, e, div_lt_iff₀ (by positivity)]
        nlinarith
      · intro h
        rw [mem_singleton_iff] at h
        have : ‖Φ z - c‖ = 0 := by rw [h, sub_self, norm_zero]
        rw [e] at this
        have : r * ‖z‖ = 0 := by
          rcases div_eq_zero_iff.1 this with h | h
          · exact h
          · linarith [norm_nonneg z]
        rcases mul_eq_zero.1 this with h | h
        · linarith
        · linarith
    · rintro ⟨hw, hwc⟩
      rw [mem_ball, dist_eq_norm] at hw
      have hwc' : w - c ≠ 0 := sub_ne_zero.2 hwc
      set δ := ‖w - c‖ with hδ
      have hδ0 : 0 < δ := norm_pos_iff.2 hwc'
      refine ⟨((1 / (r - δ) : ℝ) : ℂ) * (w - c), ?_, ?_⟩
      · simp only [mem_compl_iff, mem_singleton_iff, mul_eq_zero, not_or]
        exact ⟨by
          have : (1 / (r - δ) : ℝ) ≠ 0 := by
            have : 0 < r - δ := by linarith
            positivity
          exact_mod_cast this, hwc'⟩
      · have hrd : 0 < r - δ := by linarith
        have hn : ‖((1 / (r - δ) : ℝ) : ℂ) * (w - c)‖ = δ / (r - δ) := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
          ring
        simp only [hΦ, hn]
        have e1 : r / (1 + δ / (r - δ)) = r - δ := by
          field_simp
          ring
        rw [e1, ← mul_assoc, ← Complex.ofReal_mul]
        have e2 : (r - δ) * (1 / (r - δ)) = 1 := by field_simp
        rw [e2]
        simp
  rw [← himg]
  exact (hconn.image Φ hΦc.continuousOn).isPreconnected

variable {Ω C : Set ℂ} {A : ℂ → (ℂ → ℂ) → Prop} {J : ℂ → ℂ}

/-- **Spreading admissibility over a punctured disc.** -/
theorem adm_spread (hA : GermSystem Ω A) (hC : ∀ s ∈ Ω, ∃ᶠ s' in 𝓝 s, s' ∉ C)
    (hloc : ∀ s ∈ Ω, ∃ f, Adm A C J s f) (hΩo : IsOpen Ω) {c : ℂ} {r : ℝ} {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball c r)) (hΩ : ball c r \ {c} ⊆ Ω)
    {s₁ : ℂ} (hs₁ : s₁ ∈ ball c r \ {c}) (h1 : Adm A C J s₁ f) :
    ∀ s ∈ ball c r \ {c}, Adm A C J s f := by
  set U := {s | Adm A C J s f} with hU
  have hUo : IsOpen U := isOpen_iff_mem_nhds.2 fun s hs => hs.eventually
  have hVo : IsOpen (ball c r \ {c}) := isOpen_ball.sdiff isClosed_singleton
  refine (isPreconnected_ball_diff_singleton c r).subset_of_closure_inter_subset hUo
    ⟨s₁, hs₁, h1⟩ ?_
  rintro s ⟨hcl, hsV⟩
  have hsΩ : s ∈ Ω := hΩ hsV
  obtain ⟨f', hf'⟩ := hloc s hsΩ
  obtain ⟨rA, hrA, hlocA⟩ := hA.loc s hsΩ
  obtain ⟨r1, hr1, hf'a⟩ := hf'.1.exists_ball_analyticOnNhd
  obtain ⟨r2, hr2, hr2V⟩ := Metric.isOpen_iff.1 hVo s hsV
  obtain ⟨r3, hr3, hr3Ω⟩ := Metric.isOpen_iff.1 hΩo s hsΩ
  obtain ⟨r4, hr4p, hr4⟩ := Metric.eventually_nhds_iff_ball.1 hf'.eventually
  set ρ := min (min rA r1) (min r2 (min r3 r4)) with hρ
  have hρ0 : 0 < ρ := lt_min (lt_min hrA hr1) (lt_min hr2 (lt_min hr3 hr4p))
  have hρA : ρ ≤ rA := (min_le_left _ _).trans (min_le_left _ _)
  have hρ1 : ρ ≤ r1 := (min_le_left _ _).trans (min_le_right _ _)
  have hρ2 : ρ ≤ r2 := (min_le_right _ _).trans (min_le_left _ _)
  have hρ3 : ρ ≤ r3 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρ4 : ρ ≤ r4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨s'', hs''b, hs''U⟩ := mem_closure_iff.1 hcl (ball s ρ) isOpen_ball (mem_ball_self hρ0)
  have hs''Ω : s'' ∈ Ω := hr3Ω (ball_subset_ball hρ3 hs''b)
  have hsub := Adm.sub_mem hA hs''Ω (hC s'' hs''Ω) hs''U (hr4 s'' (ball_subset_ball hρ4 hs''b))
  obtain ⟨G, hG, hGe, hGA⟩ := hlocA s'' (ball_subset_ball hρA hs''b) _ hsub
  have hfb : AnalyticOnNhd ℂ f (ball s ρ) := fun z hz =>
    hf z (hr2V (ball_subset_ball hρ2 hz)).1
  have hEq : EqOn G (fun z => f z - f' z) (ball s ρ) :=
    AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (hG.mono (ball_subset_ball hρA))
      (hfb.sub (hf'a.mono (ball_subset_ball hρ1))) (convex_ball _ _).isPreconnected hs''b hGe
  have hadd : Adm A C J s fun z => f' z + G z :=
    hf'.add_section hA (hG s (mem_ball_self hrA))
      (mem_of_superset (ball_mem_nhds _ hrA) hGA)
  refine hadd.congr ?_
  filter_upwards [(hEq.eventuallyEq_of_mem (ball_mem_nhds _ hρ0))] with z hz
  rw [hz]; ring

/-- Points near a point, but different from it, lie in a cofinite open set. -/
theorem eventually_mem_of_finite_compl (hfin : Ωᶜ.Finite) (z : ℂ) :
    ∀ᶠ s in 𝓝[≠] z, s ∈ Ω := by
  have h : ∀ᶠ s in 𝓝[≠] z, s ∉ Ωᶜ \ {z} := by
    have hcl : IsClosed (Ωᶜ \ {z}) := (hfin.sdiff).isClosed
    have hz : z ∉ Ωᶜ \ {z} := fun h => h.2 rfl
    exact nhdsWithin_le_nhds (hcl.isOpen_compl.mem_nhds hz)
  filter_upwards [h, self_mem_nhdsWithin] with s hs hsz
  by_contra hsΩ
  exact hs ⟨hsΩ, hsz⟩

/-- **Admissibility along an arbitrary continuation.**  If `Ωᶜ` is finite and the initial germ
is admissible at the points near (and different from) the start point, then every germ of the
continuation is admissible at the points near (and different from) its point of the path. -/
theorem IsContinuation.adm_punctured (hA : GermSystem Ω A) (hC : ∀ s ∈ Ω, ∃ᶠ s' in 𝓝 s, s' ∉ C)
    (hloc : ∀ s ∈ Ω, ∃ f, Adm A C J s f) (hΩo : IsOpen Ω) (hfin : Ωᶜ.Finite)
    {γ : I → ℂ} (hγ : Continuous γ) {F : I → ℂ → ℂ} (hF : IsContinuation γ F)
    (h0 : ∀ᶠ s in 𝓝[≠] (γ 0), Adm A C J s (F 0)) (t : I) :
    ∀ᶠ s in 𝓝[≠] (γ t), Adm A C J s (F t) := by
  set W : I → Prop := fun t => ∀ᶠ s in 𝓝[≠] (γ t), Adm A C J s (F t) with hW
  -- local constancy of `W`
  have hlc : ∀ t : I, ∀ᶠ t' in 𝓝 t, (W t' ↔ W t) := by
    intro t
    obtain ⟨r₀, hr₀, hFa⟩ := (hF.analyticAt t).exists_ball_analyticOnNhd
    have hfin' : IsClosed (Ωᶜ \ {γ t}) := (hfin.sdiff).isClosed
    obtain ⟨r₁, hr₁, hr₁b⟩ := Metric.isOpen_iff.1 hfin'.isOpen_compl (γ t) (fun h => h.2 rfl)
    set r := min r₀ r₁ with hr
    have hr0 : 0 < r := lt_min hr₀ hr₁
    have hBΩ : ball (γ t) r \ {γ t} ⊆ Ω := by
      rintro s ⟨hs, hsc⟩
      by_contra hsΩ
      exact hr₁b (ball_subset_ball (min_le_right _ _) hs) ⟨hsΩ, hsc⟩
    have hFr : AnalyticOnNhd ℂ (F t) (ball (γ t) r) := hFa.mono (ball_subset_ball (min_le_left _ _))
    set Z : Prop := ∀ s ∈ ball (γ t) r \ {γ t}, Adm A C J s (F t) with hZ
    have key : ∀ t' : I, γ t' ∈ ball (γ t) r → F t' =ᶠ[𝓝 (γ t')] F t → (W t' ↔ Z) := by
      intro t' hb he
      have hne : ∀ᶠ s in 𝓝[≠] (γ t'), s ≠ γ t := by
        by_cases h : γ t' = γ t
        · rw [h]; exact self_mem_nhdsWithin
        · exact ((continuousAt_id.eventually_ne h)).filter_mono nhdsWithin_le_nhds
      have hball : ∀ᶠ s in 𝓝[≠] (γ t'), s ∈ ball (γ t) r :=
        nhdsWithin_le_nhds (isOpen_ball.mem_nhds hb)
      have hgerm : ∀ᶠ s in 𝓝[≠] (γ t'), F t' =ᶠ[𝓝 s] F t :=
        (eventually_eventually_nhds.2 he).filter_mono nhdsWithin_le_nhds
      constructor
      · intro hW'
        obtain ⟨s₁, h1, h2, h3, h4⟩ := (hW'.and (hne.and (hball.and hgerm))).exists
        exact adm_spread hA hC hloc hΩo hFr hBΩ ⟨h3, h2⟩ (h1.congr h4)
      · intro hZ'
        filter_upwards [hne, hball, hgerm] with s h1 h2 h3
        exact (hZ' s ⟨h2, h1⟩).congr h3.symm
    have hN : ∀ᶠ t' in 𝓝 t, γ t' ∈ ball (γ t) r ∧ F t' =ᶠ[𝓝 (γ t')] F t :=
      (hγ.continuousAt.eventually (ball_mem_nhds _ hr0)).and
        ((hF.locally_eq t).mono fun _ h => h)
    filter_upwards [hN] with t' ht'
    rw [key t' ht'.1 ht'.2, key t (mem_ball_self hr0) EventuallyEq.rfl]
  have hclopen : IsClopen {t | W t} := by
    constructor
    · refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun t ht => ?_)
      filter_upwards [hlc t] with t' h h'
      exact ht (h.1 h')
    · refine isOpen_iff_mem_nhds.2 fun t ht => ?_
      filter_upwards [hlc t] with t' h
      exact h.2 ht
  have := hclopen.eq_univ ⟨0, h0⟩
  exact this.ge (mem_univ t)

/-- From admissibility at a point of `Ω` to admissibility on a punctured neighbourhood. -/
theorem Adm.punctured {s : ℂ} {f : ℂ → ℂ} (h : Adm A C J s f) :
    ∀ᶠ s' in 𝓝[≠] s, Adm A C J s' f :=
  h.eventually.filter_mono nhdsWithin_le_nhds

end SemialgMoments.ArithVar.Incl
