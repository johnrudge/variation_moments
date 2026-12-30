module

public import SemialgMoments.Families.Riemann
public import SemialgMoments.Families.Complexify
public import SemialgMoments.Families.LiftRing

/-!
# Step 3 of Lemma lift in `p` variables

* `eq_zero_of_real`: a complex-analytic function on a polydisc around a real point which vanishes
  at the real points vanishes identically (identity theorem coordinate by coordinate).
* **`analytic_of_integral_quot_p`**: if `f, g` are real-analytic at `c ∈ ℝ^p`, `g ≢ 0`, and
  `f/g` is integral (`f^d + Σ aᵢ fⁱ g^{d-i} = 0` with analytic `aᵢ`), then `f = h g` with `h`
  analytic. Proof: complexify, Cauchy bound, Riemann extension (`riemann_ext`), restrict.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open SemialgMoments.Families.Complexify SemialgMoments.Families.Osgood

namespace SemialgMoments.Families.LiftQuot

variable {p : ℕ}

theorem analyticAt_update (z : Fin p → ℂ) (k : Fin p) (t : ℂ) :
    AnalyticAt ℂ (fun t : ℂ => Function.update z k t) t := by
  rw [show (fun t : ℂ => Function.update z k t) = fun t => fun i => Function.update z k t i
    from rfl, analyticAt_pi_iff]
  intro i
  by_cases h : i = k
  · subst h; simp only [Function.update_self]; exact analyticAt_id
  · simp only [Function.update_of_ne h]; exact analyticAt_const

theorem eq_zero_of_real {Φ : (Fin p → ℂ) → ℂ} {c : Fin p → ℝ} {ρ : ℝ}
    (hΦ : AnalyticOnNhd ℂ Φ (ball (reC c) ρ))
    (h0 : ∀ x : Fin p → ℝ, dist x c < ρ → Φ (reC x) = 0) : ∀ z ∈ ball (reC c) ρ, Φ z = 0 := by
  intro z hz
  have hρ : 0 < ρ := lt_of_le_of_lt dist_nonneg hz
  suffices H : ∀ k ≤ p, ∀ z ∈ ball (reC c) ρ, (∀ j : Fin p, k ≤ j.val → (z j).im = 0) →
      Φ z = 0 from H p le_rfl z hz fun j hj => absurd j.isLt (not_lt.2 hj)
  intro k
  induction k with
  | zero =>
    intro _ z hz hre
    set x : Fin p → ℝ := fun j => (z j).re
    have hzx : reC x = z := by
      funext j; apply Complex.ext <;> simp [x, hre j (Nat.zero_le _)]
    rw [← hzx]
    refine h0 x ?_
    rw [← hzx, mem_ball, dist_pi_lt_iff hρ] at hz
    rw [dist_pi_lt_iff hρ]
    intro j; simpa [Complex.dist_eq, Real.dist_eq, ← Complex.ofReal_sub] using hz j
  | succ k ih =>
    intro hk z hz hre
    set kk : Fin p := ⟨k, hk⟩
    have hzj : ∀ t : ℂ, t ∈ ball ((c kk : ℝ) : ℂ) ρ → Function.update z kk t ∈ ball (reC c) ρ := by
      intro t ht
      rw [mem_ball, dist_pi_lt_iff hρ] at hz ⊢
      intro j
      by_cases h : j = kk
      · subst h; simpa using ht
      · rw [Function.update_of_ne h]; exact hz j
    have hψ : AnalyticOnNhd ℂ (fun t => Φ (Function.update z kk t)) (ball ((c kk : ℝ) : ℂ) ρ) :=
      fun t ht => AnalyticAt.comp (g := Φ) (f := fun t => Function.update z kk t)
        (hΦ _ (hzj t ht)) (analyticAt_update z kk t)
    have hreal : ∀ s : ℝ, |s| < ρ → Φ (Function.update z kk ((c kk + s : ℝ) : ℂ)) = 0 := by
      intro s hs
      refine ih (Nat.le_of_succ_le hk) _ (hzj _ ?_) fun j hj => ?_
      · rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub]; simpa using hs
      · by_cases h : j = kk
        · subst h; simp
        · rw [Function.update_of_ne h]
          refine hre j ?_
          have : j.val ≠ k := fun e => h (Fin.ext e)
          omega
    have hfr : ∃ᶠ t in 𝓝[≠] ((c kk : ℝ) : ℂ), Φ (Function.update z kk t) = 0 := by
      rw [Filter.frequently_iff]
      intro U hU
      obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hU
      set s := min (ε / 2) (ρ / 2)
      have hs : 0 < s := lt_min (half_pos hε) (half_pos hρ)
      refine ⟨((c kk + s : ℝ) : ℂ), hsub ⟨?_, ?_⟩, hreal s ?_⟩
      · rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub]
        simp [abs_of_pos hs]; linarith [min_le_left (ε / 2) (ρ / 2)]
      · intro h; rw [mem_singleton_iff, Complex.ofReal_inj] at h; linarith
      · rw [abs_of_pos hs]; linarith [min_le_right (ε / 2) (ρ / 2)]
    have hzk : z kk ∈ ball ((c kk : ℝ) : ℂ) ρ := by
      rw [mem_ball, dist_pi_lt_iff hρ] at hz; simpa using hz kk
    have := hψ.eqOn_zero_of_preconnected_of_frequently_eq_zero (convex_ball _ _).isPreconnected
      (mem_ball_self hρ) hfr hzk
    simpa using this

theorem tendsto_reC (c : Fin p → ℝ) : Tendsto reC (𝓝 c) (𝓝 (reC c)) :=
  reC.continuous.tendsto c

/-- **Step 3 of Lemma lift, `p` variables.** -/
theorem analytic_of_integral_quot_p {d : ℕ} {f g : (Fin p → ℝ) → ℂ}
    {a : Fin d → (Fin p → ℝ) → ℂ} {c : Fin p → ℝ}
    (hf : AnalyticAt ℝ f c) (hg : AnalyticAt ℝ g c) (hg0 : ¬ ∀ᶠ z in 𝓝 c, g z = 0)
    (ha : ∀ i, AnalyticAt ℝ (a i) c)
    (hrel : ∀ᶠ z in 𝓝 c, f z ^ d + ∑ i, a i z * f z ^ (i : ℕ) * g z ^ (d - i) = 0) :
    ∃ h : (Fin p → ℝ) → ℂ, AnalyticAt ℝ h c ∧ ∀ᶠ z in 𝓝 c, f z = h z * g z := by
  obtain ⟨F, hF, hFe⟩ := complexify hf
  obtain ⟨Gc, hG, hGe⟩ := complexify hg
  choose A hA hAe using fun i => complexify (ha i)
  set R : (Fin p → ℂ) → ℂ := fun z => F z ^ d + ∑ i, A i z * F z ^ (i : ℕ) * Gc z ^ (d - i)
  have hR : AnalyticAt ℂ R (reC c) :=
    (hF.pow d).add (Finset.analyticAt_fun_sum _ fun i _ => ((hA i).mul (hF.pow _)).mul (hG.pow _))
  -- radius on which everything is analytic and the real identities hold
  have hcx : ∀ᶠ z in 𝓝 (reC c), AnalyticAt ℂ F z ∧ AnalyticAt ℂ Gc z ∧ AnalyticAt ℂ R z ∧
      ∀ i, AnalyticAt ℂ (A i) z :=
    hF.eventually_analyticAt.and (hG.eventually_analyticAt.and (hR.eventually_analyticAt.and
      (Filter.eventually_all.2 fun i => (hA i).eventually_analyticAt)))
  have hrx : ∀ᶠ x in 𝓝 c, F (reC x) = f x ∧ Gc (reC x) = g x ∧ (∀ i, A i (reC x) = a i x) ∧
      f x ^ d + ∑ i, a i x * f x ^ (i : ℕ) * g x ^ (d - i) = 0 :=
    hFe.and (hGe.and ((Filter.eventually_all.2 hAe).and hrel))
  obtain ⟨ρ₁, hρ₁, hρ₁'⟩ := Metric.eventually_nhds_iff.1 hcx
  obtain ⟨ρ₂, hρ₂, hρ₂'⟩ := Metric.eventually_nhds_iff.1 hrx
  set ρ := min ρ₁ ρ₂
  have hρ : 0 < ρ := lt_min hρ₁ hρ₂
  have hdist : ∀ x : Fin p → ℝ, dist (reC x) (reC c) = dist x c := by
    intro x
    have : ∀ y : Fin p → ℝ, ‖reC y‖ = ‖y‖ := by
      intro y
      simp only [Pi.norm_def, reC_apply, Complex.nnnorm_real]
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, this]
  have hRz : ∀ z ∈ ball (reC c) ρ, R z = 0 := by
    refine eq_zero_of_real (fun z hz => (hρ₁' (lt_of_lt_of_le hz (min_le_left _ _))).2.2.1)
      fun x hx => ?_
    obtain ⟨e1, e2, e3, e4⟩ := hρ₂' (lt_of_lt_of_le hx (min_le_right _ _))
    simp only [R, e1, e2, e3, e4]
  have hGc0 : ¬ ∀ᶠ z in 𝓝 (reC c), Gc z = 0 := by
    intro hev
    apply hg0
    filter_upwards [tendsto_reC c hev, hGe] with x h1 h2
    rw [← h2, h1]
  have hbd : ∀ᶠ z in 𝓝 (reC c), ∀ i, ‖A i z‖ ≤ ‖A i (reC c)‖ + 1 := by
    refine Filter.eventually_all.2 fun i => ?_
    have := (hA i).continuousAt.norm.eventually (gt_mem_nhds (lt_add_one ‖A i (reC c)‖))
    filter_upwards [this] with z hz using hz.le
  obtain ⟨ρ₃, hρ₃, hρ₃'⟩ := Metric.eventually_nhds_iff.1 hbd
  set ε := min ρ ρ₃
  have hε : 0 < ε := lt_min hρ hρ₃
  have hεb : ∀ z ∈ ball (reC c) ε, z ∈ ball (reC c) ρ ∧ dist z (reC c) < ρ₃ ∧
      dist z (reC c) < ρ₁ := fun z hz =>
    ⟨mem_ball.2 (lt_of_lt_of_le (mem_ball.1 hz) (min_le_left _ _)),
      lt_of_lt_of_le (mem_ball.1 hz) (min_le_right _ _),
      lt_of_lt_of_le (lt_of_lt_of_le hz (min_le_left _ _)) (min_le_left _ _)⟩
  set M := max 1 (∑ i, (‖A i (reC c)‖ + 1))
  obtain ⟨H, hH, hHe⟩ := riemann_ext (g := Gc) (F := fun z => F z / Gc z) hε
    (fun z hz => (hρ₁' (hεb z hz).2.2).2.1) hGc0
    (fun z hz hgz => (hρ₁' (hεb z hz).2.2).1.div (hρ₁' (hεb z hz).2.2).2.1 hgz)
    (M := M) (fun z hz hgz => by
      have h1 := SemialgMoments.Families.LiftRing.norm_le_of_hom_root (fun i => A i z) (hRz z (hεb z hz).1)
      rw [norm_div, div_le_iff₀ (norm_pos_iff.2 hgz)]
      refine h1.trans (mul_le_mul_of_nonneg_right (max_le_max le_rfl
        (Finset.sum_le_sum fun i _ => hρ₃' (hεb z hz).2.1 i)) (norm_nonneg _)))
  -- `F = H * Gc` near `reC c`
  have hcx2 : ∀ᶠ z in 𝓝 (reC c), AnalyticAt ℂ H z ∧ AnalyticAt ℂ F z ∧ AnalyticAt ℂ Gc z ∧
      (Gc z ≠ 0 → H z = F z / Gc z) :=
    hH.eventually_analyticAt.and (hF.eventually_analyticAt.and
      (hG.eventually_analyticAt.and hHe))
  obtain ⟨ρ₄, hρ₄, hρ₄'⟩ := Metric.eventually_nhds_iff.1 hcx2
  have hB : ∀ z ∈ ball (reC c) ρ₄, F z = H z * Gc z := by
    have key := SemialgMoments.Families.LiftRing.eq_zero_or_eq_zero_of_mul_eq_zero'
      (f := fun z => H z * Gc z - F z) (g := Gc) (Ω := ball (reC c) ρ₄) isOpen_ball
      (convex_ball _ _).isPreconnected
      (fun z hz => (((hρ₄' hz).1.mul (hρ₄' hz).2.2.1).sub (hρ₄' hz).2.1).restrictScalars)
      (fun z hz => (hρ₄' hz).2.2.1.restrictScalars)
      (fun z hz => by
        by_cases h0 : Gc z = 0
        · simp [h0]
        · rw [(hρ₄' hz).2.2.2 h0, div_mul_cancel₀ _ h0, sub_self, zero_mul])
    rcases key with h | h
    · intro z hz; exact (sub_eq_zero.1 (h z hz)).symm
    · exact absurd (Filter.eventually_of_mem (ball_mem_nhds _ hρ₄) h) hGc0
  refine ⟨fun x => H (reC x), ?_, ?_⟩
  · exact AnalyticAt.comp (g := H) (f := reC) hH.restrictScalars (reC.analyticAt c)
  · filter_upwards [tendsto_reC c (ball_mem_nhds _ hρ₄), hFe, hGe] with x hx h1 h2
    rw [← h1, ← h2]; exact hB _ hx

end SemialgMoments.Families.LiftQuot
