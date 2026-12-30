module

public import SemialgMoments.ThmE.Analytic.Ratio
public import SemialgMoments.ThmE.Analytic.Mero
public import SemialgMoments.ThmE.Analytic.NilssonBound
public import Mathlib.Analysis.Complex.Convex

/-!
# Nilsson class at a puncture and meromorphy of fixed ratios

`NilsAt φ e`: for a chart `e = h ∘ exp` onto a punctured neighbourhood of a puncture (`h = p + ·`
at a finite puncture, `h = (·)⁻¹` at `∞`), every continuation of `φ` to the punctured
neighbourhood is, in the logarithmic coordinate, a Nilsson function on a left half plane.
This is the hypothesis of Lemma mg.

`mero_chart`: if `a, b` are Nilsson at the chart, `b ≠ 0` and `a/b` is fixed by monodromy, then
`s ↦ ratio a b (h s)` is meromorphic at `0`. This is the local part of Lemma invariants(1).
-/

@[expose] public section
noncomputable section

open Filter Topology Set unitInterval Metric Complex
open scoped Classical Real

namespace SemialgMoments.ThmE.Analytic

open SemialgMoments.Monodromy

variable {S : Set ℂ} {t₀ : ℂ}

/-- Continuations of `φ` into the chart are Nilsson in the logarithmic coordinate. -/
def NilsAt (φ : O S t₀) (e : ℂ → ℂ) : Prop :=
  ∃ c : ℝ, (∀ w : ℂ, w.re < c → e w ∉ S) ∧ ∀ w₀ : ℂ, w₀.re < c → ∀ δ : Path t₀ (e w₀),
    (∀ t, δ t ∉ S) → ∀ F : I → ℂ → ℂ, IsContinuation δ F → F 0 =ᶠ[𝓝 t₀] rep φ →
      ∃ u : ℂ → ℂ, Nils u ∧ AnalyticOnNhd ℂ u {w | w.re < c} ∧ (F 1 ∘ e) =ᶠ[𝓝 w₀] u

theorem NilsAt.mono {φ : O S t₀} {e : ℂ → ℂ} (h : NilsAt φ e) :
    ∃ c : ℝ, ∀ c' ≤ c, (∀ w : ℂ, w.re < c' → e w ∉ S) ∧ ∀ w₀ : ℂ, w₀.re < c' →
      ∀ δ : Path t₀ (e w₀), (∀ t, δ t ∉ S) → ∀ F : I → ℂ → ℂ, IsContinuation δ F →
        F 0 =ᶠ[𝓝 t₀] rep φ →
        ∃ u : ℂ → ℂ, Nils u ∧ AnalyticOnNhd ℂ u {w | w.re < c'} ∧ (F 1 ∘ e) =ᶠ[𝓝 w₀] u := by
  obtain ⟨c, h1, h2⟩ := h
  refine ⟨c, fun c' hc' => ⟨fun w hw => h1 w (lt_of_lt_of_le hw hc'), fun w₀ hw₀ δ hδ F hF hF0 => ?_⟩⟩
  obtain ⟨u, hu, hua, hue⟩ := h2 w₀ (lt_of_lt_of_le hw₀ hc') δ hδ F hF hF0
  exact ⟨u, hu, fun w hw => hua w (lt_of_lt_of_le (show w.re < c' from hw) hc'), hue⟩

/-- The image under the chart of a segment in the half plane. -/
def echart {e : ℂ → ℂ} (he : Continuous e) (w₀ w₁ : ℂ) : Path (e w₀) (e w₁) :=
  mkPath (fun t => e (seg w₀ w₁ t)) (he.comp (seg w₀ w₁).continuous)
    (by simp) (by simp)

/-- Continuing along the chart image of a segment stays equal to the half-plane function. -/
theorem chart_end {e : ℂ → ℂ} (he : Differentiable ℂ e) {c : ℝ} {w₀ w₁ : ℂ} (h₀ : w₀.re < c)
    (h₁ : w₁.re < c) {f : ℂ → ℂ} {δ₀ : Path t₀ (e w₀)} {F₀ H : I → ℂ → ℂ}
    (hF₀ : IsContinuation δ₀ F₀) (hF₀0 : F₀ 0 =ᶠ[𝓝 t₀] f) {u : ℂ → ℂ}
    (hu : AnalyticOnNhd ℂ u {w | w.re < c}) (hu0 : F₀ 1 ∘ e =ᶠ[𝓝 w₀] u)
    (hH : IsContinuation (δ₀.trans (echart he.continuous w₀ w₁)) H) (hH0 : H 0 =ᶠ[𝓝 t₀] f) :
    H 1 ∘ e =ᶠ[𝓝 w₁] u := by
  have h1 := (hH.comp continuous_half₁).congr_path (trans_half₁ _ _)
  have m : H (half₁ 1) =ᶠ[𝓝 (e w₀)] F₀ 1 := by
    have := h1.eventuallyEq δ₀.continuous hF₀ (t₀ := 0)
      (by simp only [Function.comp_apply, half₁_zero, δ₀.source]; exact hH0.trans hF₀0.symm) 1
    simpa [δ₀.target] using this
  have h2 := (hH.comp continuous_half₂).congr_path (trans_half₂ _ _)
  have h2' := h2.pullbackMap he (seg w₀ w₁).continuous rfl
  have hc := isContinuation_const (γ := seg w₀ w₁) (f := u)
    (fun t => hu _ (seg_mem (convex_halfSpace_re_lt c) h₀ h₁ t))
  have start : (fun t => (H ∘ half₂) t ∘ e) 0 =ᶠ[𝓝 (seg w₀ w₁ 0)] (fun _ => u) 0 := by
    simp only [Function.comp_apply, half₂_zero, Path.source]
    exact (m.comp_tendsto (he.continuous.tendsto w₀)).trans hu0
  have := h2'.eventuallyEq (seg w₀ w₁).continuous hc (t₀ := 0) start 1
  simpa [half₂_one] using this

/-- If `g ∘ e` vanishes near `w` and `e` is open, `g` vanishes near `e w`. -/
theorem eventually_zero_of_comp {e g : ℂ → ℂ} (heo : IsOpenMap e) {w : ℂ}
    (h : g ∘ e =ᶠ[𝓝 w] 0) : g =ᶠ[𝓝 (e w)] 0 := by
  filter_upwards [heo.image_mem_nhds h] with y hy
  obtain ⟨x, hx, rfl⟩ := hy
  exact hx

theorem exists_shift (w : ℂ) : ∃ k : ℤ, |(w + k * (2 * π * Complex.I)).im| ≤ π := by
  refine ⟨-round (w.im / (2 * π)), ?_⟩
  have hπ : 0 < 2 * π := by positivity
  have : (w + ((-round (w.im / (2 * π)) : ℤ) : ℂ) * (2 * π * Complex.I)).im =
      2 * π * (w.im / (2 * π) - round (w.im / (2 * π))) := by
    simp; field_simp; ring
  rw [this, abs_mul, abs_of_pos hπ]
  have := abs_sub_round (w.im / (2 * π))
  nlinarith

/-- **Lemma invariants(1), local part.** -/
theorem mero_chart (hS : IsClosed S) (hSc : S.Countable) (ht₀ : t₀ ∉ S) {a b : O S t₀}
    (hfix : ∀ γ : Loop S t₀, contMap γ a * b = a * contMap γ b) (hb : b ≠ 0) {h : ℂ → ℂ}
    (he : Differentiable ℂ (fun w => h (cexp w))) (heo : IsOpenMap (fun w => h (cexp w)))
    (ha : NilsAt a (fun w => h (cexp w))) (hbN : NilsAt b (fun w => h (cexp w))) :
    MeromorphicAt (fun s => ratio a b (h s)) 0 := by
  set e : ℂ → ℂ := fun w => h (cexp w) with he_def
  have hper : ∀ (w : ℂ) (k : ℤ), e (w + k * (2 * π * Complex.I)) = e w := fun w k => by
    simp only [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  obtain ⟨ca, hca⟩ := ha.mono
  obtain ⟨cb, hcb⟩ := hbN.mono
  set c := min ca cb
  obtain ⟨hSa, hNa⟩ := hca c (min_le_left _ _)
  obtain ⟨-, hNb⟩ := hcb c (min_le_right _ _)
  -- a base branch
  set w₀ : ℂ := ((c - 1 : ℝ) : ℂ)
  have hw₀ : w₀.re < c := by simp [w₀]
  obtain ⟨β₀⟩ := exists_br a b hSc ht₀ (hSa w₀ hw₀)
  obtain ⟨ua, hua, huaA, huae⟩ := hNa w₀ hw₀ β₀.δ β₀.hδ β₀.A β₀.hA β₀.hA0
  obtain ⟨ub, hub, hubA, hube⟩ := hNb w₀ hw₀ β₀.δ β₀.hδ β₀.B β₀.hB β₀.hB0
  -- branches at chart points
  have hbr : ∀ w₁ : ℂ, w₁.re < c → ∃ β : Br a b (e w₁),
      β.A 1 ∘ e =ᶠ[𝓝 w₁] ua ∧ β.B 1 ∘ e =ᶠ[𝓝 w₁] ub := by
    intro w₁ hw₁
    have hav : ∀ t, (β₀.δ.trans (echart he.continuous w₀ w₁)) t ∉ S := by
      intro t; rw [Path.trans_apply]; split_ifs
      · exact β₀.hδ _
      · exact hSa _ (seg_mem (convex_halfSpace_re_lt c) hw₀ hw₁ _)
    obtain ⟨HA, hHA, hHA0⟩ := (rep_cont a).2 _ _ hav
    obtain ⟨HB, hHB, hHB0⟩ := (rep_cont b).2 _ _ hav
    exact ⟨⟨_, hav, HA, HB, hHA, hHB, hHA0, hHB0⟩,
      chart_end he hw₀ hw₁ β₀.hA β₀.hA0 huaA huae hHA hHA0,
      chart_end he hw₀ hw₁ β₀.hB β₀.hB0 hubA hube hHB hHB0⟩
  -- `ub` is not zero on any half plane
  have hne : ¬ ∃ c₀ : ℝ, ∀ w : ℂ, w.re < c₀ → ub w = 0 := by
    rintro ⟨c₀, hc₀⟩
    set w₂ : ℂ := ((min c c₀ - 1 : ℝ) : ℂ)
    have hw₂ : w₂.re < c := by simp only [w₂, ofReal_re]; linarith [min_le_left c c₀]
    have hw₂' : w₂.re < c₀ := by simp only [w₂, ofReal_re]; linarith [min_le_right c c₀]
    obtain ⟨β, -, hβB⟩ := hbr w₂ hw₂
    have hz : ub =ᶠ[𝓝 w₂] 0 := by
      filter_upwards [(isOpen_lt continuous_re continuous_const).mem_nhds hw₂'] with w hw
      exact hc₀ w hw
    exact Br.B_ne hb β (eventually_zero_of_comp heo (hβB.trans hz))
  obtain ⟨Ra⟩ := hua
  obtain ⟨Rb⟩ := hub
  obtain ⟨κ, hκ, L₂, c₂, hlow⟩ := Rb.lower hne π
  obtain ⟨C, L₁, c₁, hC, hup⟩ := Ra.upper π
  set c' := min c (min c₁ c₂)
  have hc'c : c' ≤ c := min_le_left _ _
  have hc'1 : c' ≤ c₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hc'2 : c' ≤ c₂ := (min_le_right _ _).trans (min_le_right _ _)
  set v : ℂ → ℂ := fun w => ratio a b (e w)
  -- on the strip, `v = ua / ub`
  have hstrip : ∀ w₁ : ℂ, w₁.re < c' → |w₁.im| ≤ π →
      ub w₁ ≠ 0 ∧ v =ᶠ[𝓝 w₁] fun w => ua w / ub w := by
    intro w₁ hw₁ hi
    have hl := hlow w₁ (lt_of_lt_of_le hw₁ hc'2) hi
    have hub0 : ub w₁ ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hl; nlinarith [Real.exp_pos (L₂ * w₁.re)]
    refine ⟨hub0, ?_⟩
    obtain ⟨β, hβA, hβB⟩ := hbr w₁ (lt_of_lt_of_le hw₁ hc'c)
    have hB1 : β.B 1 (e w₁) ≠ 0 := by
      have := hβB.eq_of_nhds; simp only [Function.comp_apply] at this; rwa [this]
    have hloc := ratio_local' hfix hb hS β hB1
    have hloc' := hloc.comp_tendsto (he.continuous.tendsto w₁)
    filter_upwards [hloc', hβA, hβB] with w h1 h2 h3
    simp only [Function.comp_apply] at h1 h2 h3
    simp only [v, h1, h2, h3]
  have hvper : ∀ (w : ℂ) (k : ℤ), v (w + k * (2 * π * Complex.I)) = v w := fun w k => by
    simp only [v, hper]
  -- `v` is holomorphic on the half plane
  have hvd : DifferentiableOn ℂ v {w | w.re < c'} := by
    intro w hw
    obtain ⟨k, hk⟩ := exists_shift w
    set w' := w + k * (2 * π * Complex.I)
    have hw' : w'.re < c' := by simpa [w'] using hw
    obtain ⟨hub0, hvloc⟩ := hstrip w' hw' hk
    have hd' : DifferentiableAt ℂ v w' := by
      refine DifferentiableAt.congr_of_eventuallyEq ?_ hvloc
      exact (huaA w' (lt_of_lt_of_le hw' hc'c)).differentiableAt.div
        (hubA w' (lt_of_lt_of_le hw' hc'c)).differentiableAt hub0
    have : v = fun y => v (y + k * (2 * π * Complex.I)) := funext fun y => (hvper y k).symm
    rw [this]
    exact (hd'.comp w (differentiableAt_id.add_const _)).differentiableWithinAt
  -- the bound
  have hbd : ∀ w : ℂ, w.re < c' → |w.im| ≤ π →
      ‖v w‖ ≤ (C / κ) * Real.exp (-(L₁ + L₂) * w.re) := by
    intro w hw hi
    obtain ⟨hub0, hvloc⟩ := hstrip w hw hi
    rw [hvloc.eq_of_nhds, norm_div]
    have hl := hlow w (lt_of_lt_of_le hw hc'2) hi
    have hu := hup w (lt_of_lt_of_le hw hc'1) hi
    have hpos : 0 < κ * Real.exp (L₂ * w.re) := by positivity
    rw [div_le_iff₀ (norm_pos_iff.2 hub0)]
    calc ‖ua w‖ ≤ C * Real.exp (-L₁ * w.re) := hu
      _ = (C / κ) * Real.exp (-(L₁ + L₂) * w.re) * (κ * Real.exp (L₂ * w.re)) := by
        rw [show -L₁ * w.re = -(L₁ + L₂) * w.re + L₂ * w.re by ring, Real.exp_add]
        field_simp
      _ ≤ (C / κ) * Real.exp (-(L₁ + L₂) * w.re) * ‖ub w‖ := by gcongr
  obtain ⟨hmero, -⟩ := meromorphicAt_of_log hvd (fun w hw => by simpa using hvper w 1) hbd
  refine hmero.congr ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  simp only [v, e, Complex.exp_log (show s ≠ 0 from hs)]

end SemialgMoments.ThmE.Analytic
