module

public import SemialgMoments.Shifts.Crossing

/-!
# Lassos generate: the cross identity from local monodromy

Let `T ⊂ ℂ` be finite, `t₁` in general position, and `a, b` continuable germs at `t₁`, `b ≠ 0`.
Suppose that for every `s ∈ T` the loops "segment from `t₁` to a point `y` near `s`, a loop
around `s` in a small disc, segment back" fix `a/b`. Then continuations of `(a, b)` along any two
paths with the same end point satisfy the cross identity (`crossHyp_of_local`), i.e. `a/b` is
fixed by every loop.

The proof: `Φ_a, Φ_b` on the slit domain (`phi_global`), local pairs `(p_z, q_z)` near every point
`z ∉ T` projectively equal to `(Φ_a, Φ_b)` off the slits (`crossing` on the slits), which are then
projectively equal to each other (`compat`), and a connectedness argument along paths.
-/

@[expose] public section
noncomputable section

open Set Metric Complex Filter Topology unitInterval
open SemialgMoments.Monodromy SemialgMoments.ThmE.Analytic

namespace SemialgMoments.Shifts

/-- Germs of analytic functions form a domain. -/
theorem eventually_zero_of_mul {f h : ℂ → ℂ} {w : ℂ} (hf : AnalyticAt ℂ f w) (hh : AnalyticAt ℂ h w)
    (hfh : f * h =ᶠ[𝓝 w] 0) (hf0 : ¬ f =ᶠ[𝓝 w] 0) : h =ᶠ[𝓝 w] 0 := by
  have h1 := hf.eventually_eq_zero_or_eventually_ne_zero.resolve_left hf0
  rcases hh.eventually_eq_zero_or_eventually_ne_zero with h2 | h2
  · exact h2
  · exfalso
    have := (h1.and (h2.and (nhdsWithin_le_nhds hfh))).exists
    obtain ⟨y, hy1, hy2, hy3⟩ := this
    simp only [Pi.mul_apply, Pi.zero_apply, mul_eq_zero] at hy3
    exact hy3.elim hy1 hy2

/-- Projective equality of pairs is independent of the representative. -/
theorem proj_change {X Y p₁ q₁ p₂ q₂ : ℂ → ℂ} {w : ℂ} (hY : AnalyticAt ℂ Y w)
    (hX : AnalyticAt ℂ X w) (hp₂ : AnalyticAt ℂ p₂ w) (hq₂ : AnalyticAt ℂ q₂ w)
    (hq₁ : AnalyticAt ℂ q₁ w) (hq₁0 : ¬ q₁ =ᶠ[𝓝 w] 0)
    (hc : p₁ * q₂ =ᶠ[𝓝 w] p₂ * q₁) (h : X * q₁ =ᶠ[𝓝 w] p₁ * Y) :
    X * q₂ =ᶠ[𝓝 w] p₂ * Y := by
  have key : q₁ * (X * q₂ - p₂ * Y) =ᶠ[𝓝 w] 0 := by
    filter_upwards [hc, h] with z h1 h2
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.zero_apply] at h1 h2 ⊢
    linear_combination q₂ z * h2 + Y z * h1
  have := eventually_zero_of_mul hq₁ ((hX.mul hq₂).sub (hp₂.mul hY)) key hq₁0
  filter_upwards [this] with z hz
  simp only [Pi.sub_apply, Pi.zero_apply, Pi.mul_apply] at hz ⊢
  linear_combination hz

variable {T : Set ℂ} {t₁ : ℂ}

/-- **Lassos generate.** -/
theorem crossHyp_of_local (hT : T.Finite) (hg : Generic T t₁) {a b : O T t₁} (hb : b ≠ 0)
    (hloc : ∀ s ∈ T, ∃ r > 0, ∀ y ∈ Dom T t₁ ∩ ball s r, ∀ lp : Path y y,
      (∀ t, lp t ∈ ball s r ∧ lp t ≠ s) →
        LoopFix t₁ (rep a) (rep b) ((seg t₁ y).trans (lp.trans (seg t₁ y).symm))) :
    CrossHyp a b := by
  set f := rep a
  set g := rep b
  have hf : Cont T t₁ f := rep_cont a
  have hgc : Cont T t₁ g := rep_cont b
  have hg0 : ¬ g =ᶠ[𝓝 t₁] 0 := rep_ne_zero hb
  obtain ⟨Φf, hΦf, hΦf0, -⟩ := phi_global hT hg hf
  obtain ⟨Φg, hΦg, hΦg0, -⟩ := phi_global hT hg hgc
  have hDo := isOpen_dom (t₁ := t₁) hT
  -- `Φ_g` vanishes nowhere identically
  have hΦg_ne : ∀ v ∈ Dom T t₁, ¬ Φg =ᶠ[𝓝 v] 0 := by
    intro v hv h0
    have := hΦg.eqOn_zero_of_preconnected_of_eventuallyEq_zero (isPreconnected_dom hg) hv h0
    apply hg0
    filter_upwards [hΦg0, hDo.mem_nhds (mem_dom_self hg)] with z h1 h2
    rw [← h1]; exact this h2
  -- the local system
  have hsys : ∀ z, z ∉ T → ∃ ρ > 0, ∃ p q : ℂ → ℂ, (∀ w ∈ ball z ρ, w ∉ T) ∧
      AnalyticOnNhd ℂ p (ball z ρ) ∧ AnalyticOnNhd ℂ q (ball z ρ) ∧
      (∀ w ∈ ball z ρ, w ∈ Dom T t₁ → p w * Φg w = Φf w * q w) ∧ ¬ q =ᶠ[𝓝 z] 0 := by
    intro z hz
    by_cases hzD : z ∈ Dom T t₁
    · obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hDo z hzD
      exact ⟨ρ, hρ, Φf, Φg, fun w hw => not_mem_of_mem_dom (hball hw), hΦf.mono hball,
        hΦg.mono hball, fun w _ _ => by ring, hΦg_ne z hzD⟩
    · have : z ∈ ⋃ s ∈ T, ray t₁ s := not_not.1 hzD
      obtain ⟨s, hs, hzs⟩ := mem_iUnion₂.1 this
      obtain ⟨r, hr, hl⟩ := hloc s hs
      exact crossing hT hg hf hgc hg0 hΦf hΦg hΦf0 hΦg0 hs hr hl hzs (fun h => hz (h ▸ hs))
  choose! ρ hρ p q hballT hp hq hcomp hq0 using hsys
  -- `q_z` vanishes nowhere identically on its disc
  have hq0' : ∀ z, z ∉ T → ∀ w ∈ ball z (ρ z), ¬ q z =ᶠ[𝓝 w] 0 := by
    intro z hz w hw h0
    have := (hq z hz).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball z (ρ z)).isPreconnected hw h0
    apply hq0 z hz
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (hρ z hz))] with v hv
    exact this hv
  -- compatibility of the local pairs
  have compat : ∀ z z', z ∉ T → z' ∉ T → ∀ w ∈ ball z (ρ z) ∩ ball z' (ρ z'),
      p z * q z' =ᶠ[𝓝 w] p z' * q z := by
    intro z z' hz hz' w hw
    set U := ball z (ρ z) ∩ ball z' (ρ z')
    have hUo : IsOpen U := isOpen_ball.inter isOpen_ball
    have hUc : Convex ℝ U := (convex_ball _ _).inter (convex_ball _ _)
    have hpU : AnalyticOnNhd ℂ (p z * q z' - p z' * q z) U := fun v hv =>
      ((hp z hz v hv.1).mul (hq z' hz' v hv.2)).sub ((hp z' hz' v hv.2).mul (hq z hz v hv.1))
    obtain ⟨v, hvU, hvD⟩ := (dense_dom hg hT).inter_open_nonempty U hUo ⟨w, hw⟩
    have hzero : p z * q z' - p z' * q z =ᶠ[𝓝 v] 0 := by
      have hmul : Φg * (p z * q z' - p z' * q z) =ᶠ[𝓝 v] 0 := by
        filter_upwards [(hUo.inter hDo).mem_nhds ⟨hvU, hvD⟩] with y hy
        have h1 := hcomp z hz y hy.1.1 hy.2
        have h2 := hcomp z' hz' y hy.1.2 hy.2
        simp only [Pi.mul_apply, Pi.sub_apply, Pi.zero_apply]
        linear_combination q z' y * h1 - q z y * h2
      exact eventually_zero_of_mul (hΦg v hvD) (hpU v hvU) hmul (hΦg_ne v hvD)
    have := hpU.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc.isPreconnected hvU hzero
    filter_upwards [hUo.mem_nhds hw] with y hy
    have := this hy
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.zero_apply] at this ⊢
    linear_combination this
  -- propagation along paths
  have prop : ∀ {z' : ℂ} (δ : Path t₁ z'), (∀ t, δ t ∉ T) → ∀ {A B : I → ℂ → ℂ},
      IsContinuation δ A → IsContinuation δ B → A 0 =ᶠ[𝓝 t₁] f → B 0 =ᶠ[𝓝 t₁] g →
      ∀ t, A t * q (δ t) =ᶠ[𝓝 (δ t)] p (δ t) * B t := by
    intro z' δ hδ A B hA hB hA0 hB0
    -- local equivalence
    have hloc' : ∀ t₀ : I, ∀ᶠ t in 𝓝 t₀,
        (A t * q (δ t) =ᶠ[𝓝 (δ t)] p (δ t) * B t ↔
          A t₀ * q (δ t₀) =ᶠ[𝓝 (δ t₀)] p (δ t₀) * B t₀) := by
      intro t₀
      set z₀ := δ t₀
      have hz₀ := hδ t₀
      obtain ⟨ε₁, hε₁, hAa⟩ := (hA.analyticAt t₀).exists_ball_analyticOnNhd
      obtain ⟨ε₂, hε₂, hBa⟩ := (hB.analyticAt t₀).exists_ball_analyticOnNhd
      set ε := min (ρ z₀) (min ε₁ ε₂)
      have hε : 0 < ε := lt_min (hρ z₀ hz₀) (lt_min hε₁ hε₂)
      have hερ : ball z₀ ε ⊆ ball z₀ (ρ z₀) := ball_subset_ball (min_le_left _ _)
      have hεA : ball z₀ ε ⊆ ball z₀ ε₁ :=
        ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))
      have hεB : ball z₀ ε ⊆ ball z₀ ε₂ :=
        ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))
      set E : ℂ → ℂ := A t₀ * q z₀ - p z₀ * B t₀
      have hE : AnalyticOnNhd ℂ E (ball z₀ ε) := fun v hv =>
        ((hAa v (hεA hv)).mul (hq z₀ hz₀ v (hερ hv))).sub
          ((hp z₀ hz₀ v (hερ hv)).mul (hBa v (hεB hv)))
      -- `E` vanishes near one point of the disc iff near another
      have hEeq : ∀ v ∈ ball z₀ ε, (E =ᶠ[𝓝 v] 0 ↔ E =ᶠ[𝓝 z₀] 0) := by
        intro v hv
        have hcv : IsPreconnected (ball z₀ ε) := (convex_ball _ _).isPreconnected
        constructor
        · intro h
          have := hE.eqOn_zero_of_preconnected_of_eventuallyEq_zero hcv hv h
          filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hε)] with y hy
          exact this hy
        · intro h
          have := hE.eqOn_zero_of_preconnected_of_eventuallyEq_zero hcv (mem_ball_self hε) h
          filter_upwards [isOpen_ball.mem_nhds hv] with y hy
          exact this hy
      have iffE : ∀ v, (A t₀ * q z₀ =ᶠ[𝓝 v] p z₀ * B t₀ ↔ E =ᶠ[𝓝 v] 0) := fun v =>
        ⟨fun h => by
          filter_upwards [h] with y hy
          simp only [E, Pi.sub_apply, Pi.mul_apply, Pi.zero_apply] at hy ⊢
          rw [hy, sub_self],
         fun h => by
          filter_upwards [h] with y hy
          simp only [E, Pi.sub_apply, Pi.mul_apply, Pi.zero_apply] at hy ⊢
          linear_combination hy⟩
      have hcont : ∀ᶠ t in 𝓝 t₀, δ t ∈ ball z₀ ε :=
        δ.continuous.continuousAt.eventually (isOpen_ball.mem_nhds (mem_ball_self hε))
      filter_upwards [hcont, hA.locally_eq t₀, hB.locally_eq t₀] with t ht hAt hBt
      have hzt := hδ t
      have hmem : δ t ∈ ball z₀ (ρ z₀) ∩ ball (δ t) (ρ (δ t)) :=
        ⟨hερ ht, mem_ball_self (hρ _ hzt)⟩
      have hc1 := compat z₀ (δ t) hz₀ hzt (δ t) hmem
      have hc2 : p (δ t) * q z₀ =ᶠ[𝓝 (δ t)] p z₀ * q (δ t) := by
        have := compat (δ t) z₀ hzt hz₀ (δ t) ⟨hmem.2, hmem.1⟩
        exact this
      have hAan : AnalyticAt ℂ (A t₀) (δ t) := hAa _ (hεA ht)
      have hBan : AnalyticAt ℂ (B t₀) (δ t) := hBa _ (hεB ht)
      rw [iffE z₀, ← hEeq (δ t) ht, ← iffE (δ t)]
      constructor
      · intro h
        have h' : A t₀ * q (δ t) =ᶠ[𝓝 (δ t)] p (δ t) * B t₀ := by
          filter_upwards [h, hAt, hBt] with y h1 h2 h3
          simp only [Pi.mul_apply] at h1 ⊢; rw [← h2, ← h3]; exact h1
        exact proj_change hBan hAan (hp z₀ hz₀ _ (hερ ht)) (hq z₀ hz₀ _ (hερ ht))
          (hq _ hzt _ (mem_ball_self (hρ _ hzt))) (hq0' _ hzt _ (mem_ball_self (hρ _ hzt)))
          hc2 h'
      · intro h
        have h' := proj_change hBan hAan (hp _ hzt _ (mem_ball_self (hρ _ hzt)))
          (hq _ hzt _ (mem_ball_self (hρ _ hzt))) (hq z₀ hz₀ _ (hερ ht))
          (hq0' z₀ hz₀ _ (hερ ht)) hc1 h
        filter_upwards [h', hAt, hBt] with y h1 h2 h3
        simp only [Pi.mul_apply] at h1 ⊢; rw [h2, h3]; exact h1
    -- the set of good times is clopen and contains `0`
    set S := {t : I | A t * q (δ t) =ᶠ[𝓝 (δ t)] p (δ t) * B t}
    have hS0 : (0 : I) ∈ S := by
      show A 0 * q (δ 0) =ᶠ[𝓝 (δ 0)] p (δ 0) * B 0
      rw [δ.source]
      have h1 := hcomp t₁ (hδ 0 |> fun h => by rwa [δ.source] at h)
      have ht₁ : t₁ ∉ T := by have := hδ 0; rwa [δ.source] at this
      filter_upwards [hA0, hB0, hΦf0, hΦg0, (isOpen_ball.inter hDo).mem_nhds
        ⟨mem_ball_self (hρ t₁ ht₁), mem_dom_self hg⟩] with y h2 h3 h4 h5 h6
      have := hcomp t₁ ht₁ y h6.1 h6.2
      simp only [Pi.mul_apply]
      rw [h2, h3, ← h4, ← h5]
      linear_combination -this
    have hSc : IsClopen S := by
      constructor
      · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
        intro t₀ ht₀
        filter_upwards [hloc' t₀] with t h hS
        exact ht₀ (h.1 hS)
      · rw [isOpen_iff_mem_nhds]
        intro t₀ ht₀
        filter_upwards [hloc' t₀] with t h
        exact h.2 ht₀
    intro t
    exact (Set.eq_univ_iff_forall.1 (hSc.eq_univ ⟨0, hS0⟩)) t
  -- the cross identity
  intro z δ₁ δ₂ h₁ h₂ A₁ B₁ A₂ B₂ hA₁ hB₁ hA₂ hB₂ hA₁0 hB₁0 hA₂0 hB₂0
  have e1 := prop δ₁ h₁ hA₁ hB₁ hA₁0 hB₁0 1
  have e2 := prop δ₂ h₂ hA₂ hB₂ hA₂0 hB₂0 1
  rw [δ₁.target] at e1
  rw [δ₂.target] at e2
  have hz : z ∉ T := by have := h₁ 1; rwa [δ₁.target] at this
  have hqz : AnalyticAt ℂ (q z) z := hq z hz z (mem_ball_self (hρ z hz))
  have hA₁a : AnalyticAt ℂ (A₁ 1) z := by simpa using hA₁.analyticAt 1
  have hB₁a : AnalyticAt ℂ (B₁ 1) z := by simpa using hB₁.analyticAt 1
  have hA₂a : AnalyticAt ℂ (A₂ 1) z := by simpa using hA₂.analyticAt 1
  have hB₂a : AnalyticAt ℂ (B₂ 1) z := by simpa using hB₂.analyticAt 1
  have key : q z * (A₁ 1 * B₂ 1 - A₂ 1 * B₁ 1) =ᶠ[𝓝 z] 0 := by
    filter_upwards [e1, e2] with y h1 h2
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.zero_apply] at h1 h2 ⊢
    linear_combination B₂ 1 y * h1 - B₁ 1 y * h2
  have := eventually_zero_of_mul hqz ((hA₁a.mul hB₂a).sub (hA₂a.mul hB₁a)) key (hq0 z hz)
  filter_upwards [this] with y hy
  simp only [Pi.sub_apply, Pi.mul_apply, Pi.zero_apply] at hy ⊢
  linear_combination hy

end SemialgMoments.Shifts

end
