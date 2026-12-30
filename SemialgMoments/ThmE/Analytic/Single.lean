module

public import SemialgMoments.ThmE.Analytic.Indep
public import SemialgMoments.ThmE.Analytic.Global

/-!
# Operations on continuations

Concatenation of continuations along `Path.trans`, continuation along a short segment by a
fixed holomorphic function, pull-back of continuations by holomorphic maps, and nonvanishing of
continuations of nonzero germs.
-/

@[expose] public section
noncomputable section

open Filter Topology Set unitInterval Metric
open scoped Classical

namespace SemialgMoments.ThmE.Analytic

open SemialgMoments.Monodromy

/-- `[0,1/2] → [0,1]`, clamped. -/
def dbl₁ (t : I) : I := Set.projIcc 0 1 zero_le_one (2 * (t : ℝ))
/-- `[1/2,1] → [0,1]`, clamped. -/
def dbl₂ (t : I) : I := Set.projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1)

theorem continuous_dbl₁ : Continuous dbl₁ := by unfold dbl₁; fun_prop
theorem continuous_dbl₂ : Continuous dbl₂ := by unfold dbl₂; fun_prop

theorem trans_eq₁ {x y z : ℂ} (γ₁ : Path x y) (γ₂ : Path y z) {t : I} (ht : (t : ℝ) ≤ 1 / 2) :
    (γ₁.trans γ₂) t = γ₁ (dbl₁ t) := by
  rw [Path.trans_apply, dite_eq_left ht]
  congr 1
  unfold dbl₁
  rw [Set.projIcc_of_mem]

theorem trans_eq₂ {x y z : ℂ} (γ₁ : Path x y) (γ₂ : Path y z) {t : I} (ht : 1 / 2 ≤ (t : ℝ)) :
    (γ₁.trans γ₂) t = γ₂ (dbl₂ t) := by
  rw [Path.trans_apply]
  split_ifs with h
  · have : (t : ℝ) = 1 / 2 := le_antisymm h ht
    have e1 : dbl₂ t = 0 := by
      unfold dbl₂; rw [this]; norm_num
    rw [e1, γ₂.source]
    convert γ₁.target using 2
    ext; simp [this]
  · congr 1
    unfold dbl₂
    rw [Set.projIcc_of_mem]

/-- The concatenated family. -/
def transFam (F₁ F₂ : I → ℂ → ℂ) (t : I) : ℂ → ℂ :=
  if (t : ℝ) ≤ 1 / 2 then F₁ (dbl₁ t) else F₂ (dbl₂ t)

theorem dbl₁_half {t : I} (ht : (t : ℝ) = 1 / 2) : dbl₁ t = 1 := by
  unfold dbl₁; rw [ht]; norm_num

theorem dbl₂_half {t : I} (ht : (t : ℝ) = 1 / 2) : dbl₂ t = 0 := by
  unfold dbl₂; rw [ht]; norm_num

/-- **Concatenation of continuations.** -/
theorem _root_.SemialgMoments.Monodromy.IsContinuation.trans' {x y z : ℂ} {γ₁ : Path x y} {γ₂ : Path y z} {F₁ F₂ : I → ℂ → ℂ}
    (h₁ : IsContinuation γ₁ F₁) (h₂ : IsContinuation γ₂ F₂) (h : F₁ 1 =ᶠ[𝓝 y] F₂ 0) :
    IsContinuation (γ₁.trans γ₂) (transFam F₁ F₂) := by
  have G₁ := h₁.comp continuous_dbl₁
  have G₂ := h₂.comp continuous_dbl₂
  -- near the junction, `F₂ 0` and `F₁ 1` agree near the path
  have hj : ∀ᶠ s in 𝓝 (⟨1 / 2, by norm_num, by norm_num⟩ : I),
      F₂ 0 =ᶠ[𝓝 ((γ₁.trans γ₂) s)] F₁ 1 := by
    have hy : (γ₁.trans γ₂) ⟨1 / 2, by norm_num, by norm_num⟩ = y := by
      rw [trans_eq₁ _ _ (le_refl _), dbl₁_half rfl, γ₁.target]
    have := (γ₁.trans γ₂).continuous.continuousAt (x := ⟨1 / 2, by norm_num, by norm_num⟩)
    rw [ContinuousAt, hy] at this
    exact this.eventually h.symm.eventuallyEq_nhds
  constructor
  · intro t
    unfold transFam
    split_ifs with ht
    · rw [trans_eq₁ _ _ ht]; exact G₁.analyticAt t
    · rw [trans_eq₂ _ _ (le_of_lt (not_le.1 ht))]; exact G₂.analyticAt t
  · intro t
    rcases lt_trichotomy (t : ℝ) (1 / 2) with ht | ht | ht
    · have hev : ∀ᶠ s : I in 𝓝 t, (s : ℝ) < 1 / 2 :=
        (continuous_subtype_val.continuousAt).eventually (gt_mem_nhds ht)
      filter_upwards [hev, G₁.locally_eq t] with s hs hG
      simp only [transFam, ite_eq_left hs.le, ite_eq_left ht.le]
      rw [trans_eq₁ _ _ hs.le]; exact hG
    · have hT : t = ⟨1 / 2, by norm_num, by norm_num⟩ := Subtype.ext ht
      have hFt : transFam F₁ F₂ t = F₁ 1 := by
        simp only [transFam, ite_eq_left ht.le, dbl₁_half ht]
      rw [hFt]
      have hG1 := G₁.locally_eq t
      have hG2 := G₂.locally_eq t
      rw [← hT] at hj
      simp only [Function.comp_apply, dbl₁_half ht, dbl₂_half ht] at hG1 hG2
      filter_upwards [hG1, hG2, hj] with s s1 s2 s3
      by_cases hs : (s : ℝ) ≤ 1 / 2
      · simp only [transFam, ite_eq_left hs]; rw [trans_eq₁ _ _ hs]; exact s1
      · simp only [transFam, ite_eq_right hs]
        have hs' : 1 / 2 ≤ (s : ℝ) := le_of_lt (not_le.1 hs)
        have := s3; rw [trans_eq₂ _ _ hs'] at this
        rw [trans_eq₂ _ _ hs']; exact s2.trans this
    · have hev : ∀ᶠ s : I in 𝓝 t, 1 / 2 < (s : ℝ) :=
        (continuous_subtype_val.continuousAt).eventually (lt_mem_nhds ht)
      filter_upwards [hev, G₂.locally_eq t] with s hs hG
      simp only [transFam, ite_eq_right (not_le.2 hs), ite_eq_right (not_le.2 ht)]
      rw [trans_eq₂ _ _ hs.le]; exact hG

theorem transFam_zero (F₁ F₂ : I → ℂ → ℂ) : transFam F₁ F₂ 0 = F₁ 0 := by
  simp only [transFam]; rw [ite_eq_left (by simp)]; congr 1; unfold dbl₁; ext; simp

theorem transFam_one (F₁ F₂ : I → ℂ → ℂ) : transFam F₁ F₂ 1 = F₂ 1 := by
  simp only [transFam]; rw [ite_eq_right (by norm_num)]; congr 1; unfold dbl₂; ext; norm_num

/-- The constant family along a path inside a set where `f` is analytic. -/
theorem isContinuation_const {γ : I → ℂ} {f : ℂ → ℂ} (hf : ∀ t, AnalyticAt ℂ f (γ t)) :
    IsContinuation γ (fun _ => f) :=
  ⟨hf, fun _ => Eventually.of_forall fun _ => EventuallyEq.rfl⟩

/-- **Pull-back** of a continuation by a holomorphic map. -/
theorem _root_.SemialgMoments.Monodromy.IsContinuation.pullbackMap {γ : I → ℂ} {F : I → ℂ → ℂ} (hF : IsContinuation γ F)
    {e : ℂ → ℂ} (he : Differentiable ℂ e) {δ : I → ℂ} (hδ : Continuous δ) (hγ : e ∘ δ = γ) :
    IsContinuation δ (fun t => F t ∘ e) := by
  have hγt : ∀ t, e (δ t) = γ t := fun t => congrFun hγ t
  constructor
  · intro t
    have := hF.analyticAt t
    rw [← hγt t] at this
    exact this.comp (he.analyticAt (δ t))
  · intro t
    filter_upwards [hF.locally_eq t] with s hs
    rw [← hγt s] at hs
    exact (he.continuous.continuousAt).eventually hs

/-- A continuation which vanishes near its end vanishes near its start. -/
theorem _root_.SemialgMoments.Monodromy.IsContinuation.eq_zero_of_end {γ : I → ℂ} (hγ : Continuous γ) {F : I → ℂ → ℂ}
    (hF : IsContinuation γ F) (h : F 1 =ᶠ[𝓝 (γ 1)] 0) : F 0 =ᶠ[𝓝 (γ 0)] 0 :=
  hF.eventuallyEq hγ (isContinuation_const (f := 0) fun _ => analyticAt_const) (t₀ := 1) h 0

end SemialgMoments.ThmE.Analytic
