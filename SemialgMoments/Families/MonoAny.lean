module

public import SemialgMoments.Families.BranchAny
public import SemialgMoments.Families.MonoUniform

/-!
# Corollary mono for every admissible `Σ`

`cor_mono_full` gives Corollary mono for the puncture set produced by Lemma mg(1). Here the degree
bounds at the punctures (`NilsAtDeg`, `DiffAtDeg`) are carried to an arbitrary finite `S`, as in
`MGAny`: at points of the set of `mono_pres_NR` they come from there, at other points the
continuations are single valued near the puncture, hence `2πi`-periodic in the logarithmic
coordinate.

* `cor_mono_any` (Corollary mono for every admissible `Σ = S ∪ {∞}` and base point `τ`).
-/

@[expose] public section
noncomputable section

open Filter Topology Set Metric unitInterval Complex Problem26 Polynomial
open OAI.NumberTheory.Transcendence
open SemialgMoments.ArithVar SemialgMoments.ArithVar.VarN SemialgMoments.Monodromy
open SemialgMoments.ThmE.Analytic SemialgMoments.PSEval

namespace SemialgMoments.MG

open BranchClaim

variable {S S₀ : Set ℂ} {t₀ t₀' : ℂ}

/-- A path off `S` from `t₀`, preceded by a segment of the disc and moved off `S ∪ S₀`. -/
theorem move_path (hS : S.Finite) (hS₀ : S₀.Finite) {G : ℂ → ℂ} {ρ : ℝ}
    (hGa : AnalyticOnNhd ℂ G (ball 0 ρ)) (ht₀ : t₀ ∈ ball (0 : ℂ) ρ)
    (ht₀' : t₀' ∈ ball (0 : ℂ) ρ) (ht₀'S : t₀' ∉ S ∪ S₀) {x : ℂ} (hx : x ∉ S ∪ S₀)
    (δ : Path t₀ x) {F : I → ℂ → ℂ} (hF : IsContinuation δ F) (hF0 : F 0 =ᶠ[𝓝 t₀] G) :
    ∃ δ' : Path t₀' x, (∀ t, δ' t ∉ S ∪ S₀) ∧ ∃ F' : I → ℂ → ℂ, IsContinuation δ' F' ∧
      F' 0 =ᶠ[𝓝 t₀'] G ∧ F 1 =ᶠ[𝓝 x] F' 1 := by
  have H1 : PCont (linePath t₀' t₀) (G : GermAt t₀') (G : GermAt t₀) :=
    PCont.of_analytic _ fun s => hGa _ (linePath_mem_ball ht₀' ht₀ s)
  have H2 : PCont δ (G : GermAt t₀) ((F 1 : ℂ → ℂ) : GermAt x) :=
    ⟨F, hF, Germ.coe_eq.2 hF0, rfl⟩
  obtain ⟨δ', hδ', -, F', hF', h0', h1'⟩ :=
    (pCont_trans H1 H2).exists_avoiding (hS.union hS₀) ht₀'S hx one_pos
  exact ⟨δ', hδ', F', hF', Germ.coe_eq.1 h0', (Germ.coe_eq.1 h1').symm⟩

/-- **Transfer of a property of the end germs in a chart**, for one path. -/
theorem at_transfer (P : (ℂ → ℂ) → Prop) (hS : S.Finite) (hS₀ : S₀.Finite) {G : ℂ → ℂ} {ρ : ℝ}
    (hGa : AnalyticOnNhd ℂ G (ball 0 ρ)) (ht₀ : t₀ ∈ ball (0 : ℂ) ρ)
    (ht₀' : t₀' ∈ ball (0 : ℂ) ρ) (ht₀'S : t₀' ∉ S ∪ S₀) (φ : O S t₀) (ψ : O S₀ t₀')
    (hφ : rep φ =ᶠ[𝓝 t₀] G) (hψ : rep ψ =ᶠ[𝓝 t₀'] G) {e : ℂ → ℂ} (he : Continuous e)
    (key : ∃ c : ℝ, (∀ w : ℂ, w.re < c → e w ∉ S ∪ S₀) ∧ ∀ w₀ : ℂ, w₀.re < c →
      ∀ δ : Path t₀' (e w₀), (∀ t, δ t ∉ S₀) → ∀ F : I → ℂ → ℂ, IsContinuation δ F →
        F 0 =ᶠ[𝓝 t₀'] rep ψ →
        ∃ u : ℂ → ℂ, P u ∧ AnalyticOnNhd ℂ u {w | w.re < c} ∧ (F 1 ∘ e) =ᶠ[𝓝 w₀] u) :
    ∃ c : ℝ, (∀ w : ℂ, w.re < c → e w ∉ S) ∧ ∀ w₀ : ℂ, w₀.re < c → ∀ δ : Path t₀ (e w₀),
      (∀ t, δ t ∉ S) → ∀ F : I → ℂ → ℂ, IsContinuation δ F → F 0 =ᶠ[𝓝 t₀] rep φ →
        ∃ u : ℂ → ℂ, P u ∧ AnalyticOnNhd ℂ u {w | w.re < c} ∧ (F 1 ∘ e) =ᶠ[𝓝 w₀] u := by
  obtain ⟨c, hc, hkey⟩ := key
  refine ⟨c, fun w hw h => hc w hw (Or.inl h), fun w₀ hw₀ δ _ F hF hF0 => ?_⟩
  obtain ⟨δ', hδ', F', hF', h0', h1⟩ :=
    move_path hS hS₀ hGa ht₀ ht₀' ht₀'S (hc w₀ hw₀) δ hF (hF0.trans hφ)
  obtain ⟨u, hu, hua, hue⟩ := hkey w₀ hw₀ δ' (fun t ht => hδ' t (Or.inr ht)) F' hF'
    (h0'.trans hψ.symm)
  exact ⟨u, hu, hua, (h1.comp_tendsto (he.tendsto w₀)).trans hue⟩

/-- **Transfer for differences of two continuations.** -/
theorem diff_transfer (P : (ℂ → ℂ) → Prop) (hS : S.Finite) (hS₀ : S₀.Finite) {G : ℂ → ℂ}
    {ρ : ℝ} (hGa : AnalyticOnNhd ℂ G (ball 0 ρ)) (ht₀ : t₀ ∈ ball (0 : ℂ) ρ)
    (ht₀' : t₀' ∈ ball (0 : ℂ) ρ) (ht₀'S : t₀' ∉ S ∪ S₀) (φ : O S t₀) (ψ : O S₀ t₀')
    (hφ : rep φ =ᶠ[𝓝 t₀] G) (hψ : rep ψ =ᶠ[𝓝 t₀'] G) {e : ℂ → ℂ} (he : Continuous e)
    (key : ∃ c : ℝ, (∀ w : ℂ, w.re < c → e w ∉ S ∪ S₀) ∧ ∀ w₀ : ℂ, w₀.re < c →
      ∀ δ δ' : Path t₀' (e w₀), (∀ t, δ t ∉ S₀) → (∀ t, δ' t ∉ S₀) → ∀ F F' : I → ℂ → ℂ,
        IsContinuation δ F → IsContinuation δ' F' → F 0 =ᶠ[𝓝 t₀'] rep ψ →
        F' 0 =ᶠ[𝓝 t₀'] rep ψ →
        ∃ u u' : ℂ → ℂ, P (fun w => u w - u' w) ∧ AnalyticOnNhd ℂ u {w | w.re < c} ∧
          AnalyticOnNhd ℂ u' {w | w.re < c} ∧ (F 1 ∘ e) =ᶠ[𝓝 w₀] u ∧
          (F' 1 ∘ e) =ᶠ[𝓝 w₀] u') :
    ∃ c : ℝ, (∀ w : ℂ, w.re < c → e w ∉ S) ∧ ∀ w₀ : ℂ, w₀.re < c →
      ∀ δ δ' : Path t₀ (e w₀), (∀ t, δ t ∉ S) → (∀ t, δ' t ∉ S) → ∀ F F' : I → ℂ → ℂ,
        IsContinuation δ F → IsContinuation δ' F' → F 0 =ᶠ[𝓝 t₀] rep φ →
        F' 0 =ᶠ[𝓝 t₀] rep φ →
        ∃ u u' : ℂ → ℂ, P (fun w => u w - u' w) ∧ AnalyticOnNhd ℂ u {w | w.re < c} ∧
          AnalyticOnNhd ℂ u' {w | w.re < c} ∧ (F 1 ∘ e) =ᶠ[𝓝 w₀] u ∧
          (F' 1 ∘ e) =ᶠ[𝓝 w₀] u' := by
  obtain ⟨c, hc, hkey⟩ := key
  refine ⟨c, fun w hw h => hc w hw (Or.inl h), fun w₀ hw₀ δ δ' _ _ F F' hF hF' hF0 hF'0 => ?_⟩
  obtain ⟨δ₁, hδ₁, F₁, hF₁, h0₁, h1₁⟩ :=
    move_path hS hS₀ hGa ht₀ ht₀' ht₀'S (hc w₀ hw₀) δ hF (hF0.trans hφ)
  obtain ⟨δ₂, hδ₂, F₂, hF₂, h0₂, h1₂⟩ :=
    move_path hS hS₀ hGa ht₀ ht₀' ht₀'S (hc w₀ hw₀) δ' hF' (hF'0.trans hφ)
  obtain ⟨u, u', hu, hua, hua', hue, hue'⟩ := hkey w₀ hw₀ δ₁ δ₂ (fun t ht => hδ₁ t (Or.inr ht))
    (fun t ht => hδ₂ t (Or.inr ht)) F₁ F₂ hF₁ hF₂ (h0₁.trans hψ.symm) (h0₂.trans hψ.symm)
  exact ⟨u, u', hu, hua, hua', (h1₁.comp_tendsto (he.tendsto w₀)).trans hue,
    (h1₂.comp_tendsto (he.tendsto w₀)).trans hue'⟩

/-- Single valued near `p`: `2πi`-periodic in the logarithmic coordinate. -/
theorem locDeg_chart (d : ℕ) (g : ℂ → ℂ) (p : ℂ) : LocDeg d (g ∘ chartAt p) := by
  refine ⟨1, one_pos, 0, fun w _ => ⟨Polynomial.C (g (chartAt p w)), by simp, fun k => ?_⟩⟩
  simp only [Function.comp_apply, Polynomial.eval_C, ThmE.Analytic.chartAt, tp]
  congr 2
  rw [Complex.exp_add]
  have : 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℕ) : ℂ) * (k : ℂ) =
      (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast; ring
  rw [this, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

/-- The end germ of a continuation off `S₀` near a point `p ∉ S₀` is single valued on a disc. -/
theorem global_off {p : ℂ} {r : ℝ} (hball : ball p r ⊆ S₀ᶜ) (ψ : O S₀ t₀') {x : ℂ}
    (hx : x ∈ ball p r) (δ : Path t₀' x) (hδ : ∀ t, δ t ∉ S₀) {F : I → ℂ → ℂ}
    (hF : IsContinuation δ F) (hF0 : F 0 =ᶠ[𝓝 t₀'] rep ψ) :
    ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f (ball p r) ∧ f =ᶠ[𝓝 x] F 1 := by
  have hFψ : PCont δ (rep ψ : GermAt t₀') ((F 1 : ℂ → ℂ) : GermAt x) :=
    ⟨F, hF, Germ.coe_eq.2 hF0, rfl⟩
  have hcont : ContIn (ball p r) x (F 1) := by
    intro y κ hκ
    have hav : ∀ t, (δ.trans κ) t ∉ S₀ := by
      intro t
      rw [Path.trans_apply]
      split_ifs
      · exact hδ _
      · exact fun h => hball (hκ _) h
    obtain ⟨K, hK, hK0⟩ := (rep_cont ψ).2 y (δ.trans κ) hav
    obtain ⟨h, Hδ, Hκ⟩ := PCont.split (g := (rep ψ : GermAt t₀'))
      ⟨K, hK, Germ.coe_eq.2 hK0, rfl⟩
    rw [Hδ.unique hFψ] at Hκ
    obtain ⟨K', hK', hK'0, -⟩ := Hκ
    exact ⟨K', hK', Germ.coe_eq.1 hK'0⟩
  obtain ⟨f, hf, hf0, -⟩ := exists_global (convex_ball p r) isOpen_ball hx hcont
  exact ⟨f, hf, hf0⟩

theorem ball_off (hS₀ : S₀.Finite) {p : ℂ} (hp : p ∉ S₀) :
    ∃ r > 0, ball p r ⊆ S₀ᶜ := Metric.isOpen_iff.1 hS₀.isClosed.isOpen_compl p hp

theorem key_deg_off (d : ℕ) (hS : S.Finite) (hS₀ : S₀.Finite) {p : ℂ} (hp : p ∉ S₀)
    (ψ : O S₀ t₀') :
    ∃ c : ℝ, (∀ w : ℂ, w.re < c → chartAt p w ∉ S ∪ S₀) ∧ ∀ w₀ : ℂ, w₀.re < c →
      ∀ δ : Path t₀' (chartAt p w₀), (∀ t, δ t ∉ S₀) → ∀ F : I → ℂ → ℂ, IsContinuation δ F →
        F 0 =ᶠ[𝓝 t₀'] rep ψ →
        ∃ u : ℂ → ℂ, LocDeg d u ∧ AnalyticOnNhd ℂ u {w | w.re < c} ∧
          (F 1 ∘ chartAt p) =ᶠ[𝓝 w₀] u := by
  obtain ⟨cA, hcA⟩ := chartAt_avoid (hS.union hS₀) p
  obtain ⟨r, hr, hball⟩ := ball_off hS₀ hp
  refine ⟨min cA (Real.log r), fun w hw => hcA w (lt_of_lt_of_le hw (min_le_left _ _)),
    fun w₀ hw₀ δ hδ F hF hF0 => ?_⟩
  obtain ⟨f, hf, hf0⟩ := global_off hball ψ
    (chartAt_mem_ball hr (lt_of_lt_of_le hw₀ (min_le_right _ _))) δ hδ hF hF0
  refine ⟨f ∘ chartAt p, locDeg_chart d f p, fun w hw => ?_,
    hf0.symm.comp_tendsto ((differentiable_chartAt p).continuous.tendsto w₀)⟩
  exact (hf _ (chartAt_mem_ball hr (lt_of_lt_of_le (show w.re < _ from hw)
    (min_le_right _ _)))).comp_of_eq (analyticAt_const.add analyticAt_cexp) rfl

theorem key_diff_off (d : ℕ) (hS : S.Finite) (hS₀ : S₀.Finite) {p : ℂ} (hp : p ∉ S₀)
    (ψ : O S₀ t₀') :
    ∃ c : ℝ, (∀ w : ℂ, w.re < c → chartAt p w ∉ S ∪ S₀) ∧ ∀ w₀ : ℂ, w₀.re < c →
      ∀ δ δ' : Path t₀' (chartAt p w₀), (∀ t, δ t ∉ S₀) → (∀ t, δ' t ∉ S₀) →
      ∀ F F' : I → ℂ → ℂ, IsContinuation δ F → IsContinuation δ' F' → F 0 =ᶠ[𝓝 t₀'] rep ψ →
        F' 0 =ᶠ[𝓝 t₀'] rep ψ →
        ∃ u u' : ℂ → ℂ, LocDeg d (fun w => u w - u' w) ∧ AnalyticOnNhd ℂ u {w | w.re < c} ∧
          AnalyticOnNhd ℂ u' {w | w.re < c} ∧ (F 1 ∘ chartAt p) =ᶠ[𝓝 w₀] u ∧
          (F' 1 ∘ chartAt p) =ᶠ[𝓝 w₀] u' := by
  obtain ⟨cA, hcA⟩ := chartAt_avoid (hS.union hS₀) p
  obtain ⟨r, hr, hball⟩ := ball_off hS₀ hp
  refine ⟨min cA (Real.log r), fun w hw => hcA w (lt_of_lt_of_le hw (min_le_left _ _)),
    fun w₀ hw₀ δ δ' hδ hδ' F F' hF hF' hF0 hF'0 => ?_⟩
  have hx := chartAt_mem_ball (p := p) hr (lt_of_lt_of_le hw₀ (min_le_right _ _))
  obtain ⟨f, hf, hf0⟩ := global_off hball ψ hx δ hδ hF hF0
  obtain ⟨f', hf', hf'0⟩ := global_off hball ψ hx δ' hδ' hF' hF'0
  have han : ∀ g : ℂ → ℂ, AnalyticOnNhd ℂ g (ball p r) →
      AnalyticOnNhd ℂ (g ∘ chartAt p) {w | w.re < min cA (Real.log r)} := fun g hg w hw =>
    (hg _ (chartAt_mem_ball hr (lt_of_lt_of_le (show w.re < _ from hw)
      (min_le_right _ _)))).comp_of_eq (analyticAt_const.add analyticAt_cexp) rfl
  refine ⟨f ∘ chartAt p, f' ∘ chartAt p, locDeg_chart d (fun z => f z - f' z) p, han f hf,
    han f' hf', hf0.symm.comp_tendsto ((differentiable_chartAt p).continuous.tendsto w₀),
    hf'0.symm.comp_tendsto ((differentiable_chartAt p).continuous.tendsto w₀)⟩

theorem key_of_deg {d : ℕ} (hS : S.Finite) (hS₀ : S₀.Finite) {ψ : O S₀ t₀'} {e : ℂ → ℂ}
    (hψ : NilsAtDeg d ψ e) (havoid : ∃ c : ℝ, ∀ w : ℂ, w.re < c → e w ∉ S ∪ S₀) :
    ∃ c : ℝ, (∀ w : ℂ, w.re < c → e w ∉ S ∪ S₀) ∧ ∀ w₀ : ℂ, w₀.re < c →
      ∀ δ : Path t₀' (e w₀), (∀ t, δ t ∉ S₀) → ∀ F : I → ℂ → ℂ, IsContinuation δ F →
        F 0 =ᶠ[𝓝 t₀'] rep ψ →
        ∃ u : ℂ → ℂ, LocDeg d u ∧ AnalyticOnNhd ℂ u {w | w.re < c} ∧ (F 1 ∘ e) =ᶠ[𝓝 w₀] u := by
  obtain ⟨cA, hcA⟩ := havoid
  obtain ⟨cψ, -, hcψ⟩ := hψ
  refine ⟨min cψ cA, fun w hw => hcA w (lt_of_lt_of_le hw (min_le_right _ _)),
    fun w₀ hw₀ δ hδ F hF hF0 => ?_⟩
  obtain ⟨u, hu, hua, hue⟩ := hcψ w₀ (lt_of_lt_of_le hw₀ (min_le_left _ _)) δ hδ F hF hF0
  exact ⟨u, hu, fun w hw => hua w (lt_of_lt_of_le (show w.re < _ from hw) (min_le_left _ _)),
    hue⟩

theorem key_of_diff {d : ℕ} (hS : S.Finite) (hS₀ : S₀.Finite) {ψ : O S₀ t₀'} {e : ℂ → ℂ}
    (hψ : DiffAtDeg d ψ e) (havoid : ∃ c : ℝ, ∀ w : ℂ, w.re < c → e w ∉ S ∪ S₀) :
    ∃ c : ℝ, (∀ w : ℂ, w.re < c → e w ∉ S ∪ S₀) ∧ ∀ w₀ : ℂ, w₀.re < c →
      ∀ δ δ' : Path t₀' (e w₀), (∀ t, δ t ∉ S₀) → (∀ t, δ' t ∉ S₀) → ∀ F F' : I → ℂ → ℂ,
        IsContinuation δ F → IsContinuation δ' F' → F 0 =ᶠ[𝓝 t₀'] rep ψ →
        F' 0 =ᶠ[𝓝 t₀'] rep ψ →
        ∃ u u' : ℂ → ℂ, LocDeg d (fun w => u w - u' w) ∧ AnalyticOnNhd ℂ u {w | w.re < c} ∧
          AnalyticOnNhd ℂ u' {w | w.re < c} ∧ (F 1 ∘ e) =ᶠ[𝓝 w₀] u ∧
          (F' 1 ∘ e) =ᶠ[𝓝 w₀] u' := by
  obtain ⟨cA, hcA⟩ := havoid
  obtain ⟨cψ, -, hcψ⟩ := hψ
  refine ⟨min cψ cA, fun w hw => hcA w (lt_of_lt_of_le hw (min_le_right _ _)),
    fun w₀ hw₀ δ δ' hδ hδ' F F' hF hF' hF0 hF'0 => ?_⟩
  obtain ⟨u, u', hu, hua, hua', hue, hue'⟩ :=
    hcψ w₀ (lt_of_lt_of_le hw₀ (min_le_left _ _)) δ δ' hδ hδ' F F' hF hF' hF0 hF'0
  exact ⟨u, u', hu, fun w hw => hua w (lt_of_lt_of_le (show w.re < _ from hw) (min_le_left _ _)),
    fun w hw => hua' w (lt_of_lt_of_le (show w.re < _ from hw) (min_le_left _ _)), hue, hue'⟩

/-- **The degree bounds at every puncture of an admissible `S`.** -/
theorem deg_any {q : ℕ} {M : ℕ → ℂ} (hM : HasPres (q + 1) M) (hS : S.Finite) {ρ : ℝ}
    (hG : ∀ t : ℂ, ‖t‖ < ρ → HasSum (fun m => M m * t ^ m) (∑' m, M m * t ^ m))
    (ht₀ : ‖t₀‖ < ρ) (φ : O S t₀) (hφ : rep φ =ᶠ[𝓝 t₀] fun z => ∑' m, M m * z ^ m) :
    (∀ p ∈ S, NilsAtDeg (q + 1) φ (chartAt p) ∧ DiffAtDeg q φ (chartAt p)) ∧
      NilsAtDeg (q + 1) φ chartInf ∧ DiffAtDeg q φ chartInf := by
  obtain ⟨S₀, hS₀, ρ₀, -, -, hρ₀, -, hN⟩ := mono_pres_NR hM
  have hρ : 0 < ρ := (norm_nonneg _).trans_lt ht₀
  have hGa := chk_analytic hρ hG
  have hpos : (0 : ℝ) < min ρ₀ ρ := lt_min hρ₀ hρ
  have hfin : (Complex.ofReal ⁻¹' S).Finite := hS.preimage Complex.ofReal_injective.injOn
  obtain ⟨r, ⟨hr0, hrρ⟩, hrS⟩ := ((Set.Ioo_infinite hpos).sdiff hfin).nonempty
  have hr0' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr0.ne'
  have hrn : ‖(r : ℂ)‖ < min ρ₀ ρ := by
    rw [Complex.norm_real, Real.norm_of_nonneg hr0.le]; exact hrρ
  obtain ⟨hrS₀, ⟨ψ, hψ⟩, hdeg⟩ := hN r hr0' (lt_of_lt_of_le hrn (min_le_left _ _))
  obtain ⟨hNp, hNi, hDi⟩ := hdeg (ψ : O S₀ (r : ℂ)) hψ
  have hrb : (r : ℂ) ∈ ball (0 : ℂ) ρ := mem_ball_zero_iff.2 (lt_of_lt_of_le hrn (min_le_right _ _))
  have ht₀b : t₀ ∈ ball (0 : ℂ) ρ := mem_ball_zero_iff.2 ht₀
  have hrSS : (r : ℂ) ∉ S ∪ S₀ := fun h => h.elim (fun h' => hrS h') hrS₀
  have hc := fun p => (differentiable_chartAt p).continuous
  refine ⟨fun p _ => ⟨?_, ?_⟩, ?_, ?_⟩
  · refine at_transfer (LocDeg (q + 1)) hS hS₀ hGa ht₀b hrb hrSS φ (ψ : O S₀ (r : ℂ)) hφ hψ
      (hc p) ?_
    by_cases hpS₀ : p ∈ S₀
    · exact key_of_deg hS hS₀ (hNp p hpS₀).1 (chartAt_avoid (hS.union hS₀) p)
    · exact key_deg_off (q + 1) hS hS₀ hpS₀ _
  · refine diff_transfer (LocDeg q) hS hS₀ hGa ht₀b hrb hrSS φ (ψ : O S₀ (r : ℂ)) hφ hψ
      (hc p) ?_
    by_cases hpS₀ : p ∈ S₀
    · exact key_of_diff hS hS₀ (hNp p hpS₀).2 (chartAt_avoid (hS.union hS₀) p)
    · exact key_diff_off q hS hS₀ hpS₀ _
  · exact at_transfer (LocDeg (q + 1)) hS hS₀ hGa ht₀b hrb hrSS φ (ψ : O S₀ (r : ℂ)) hφ hψ
      differentiable_chartInf.continuous (key_of_deg hS hS₀ hNi (chartInf_avoid (hS.union hS₀)))
  · exact diff_transfer (LocDeg q) hS hS₀ hGa ht₀b hrb hrSS φ (ψ : O S₀ (r : ℂ)) hφ hψ
      differentiable_chartInf.continuous (key_of_diff hS hS₀ hDi (chartInf_avoid (hS.union hS₀)))

/-- **Corollary mono** for every admissible `Σ = S ∪ {∞}` and base point `τ`: at each `p ∈ Σ`,
in the logarithmic coordinate, combinations of branches of `G` are killed by `(T^e - 1)^{n+1}`,
and by `(T^e - 1)^n` when the coefficients sum to zero (`T` the translation by `2πi`). -/
theorem cor_mono_any {q : ℕ} {M : ℕ → ℂ} (hM : HasPres (q + 1) M) (hS : S.Finite) {ρ : ℝ}
    (hG : ∀ t : ℂ, ‖t‖ < ρ → HasSum (fun m => M m * t ^ m) (∑' m, M m * t ^ m))
    {τ : ℝ} (hτ : 0 < τ) (hτρ : τ < ρ) (hray : RayFree S τ) (φ : O S (τ : ℂ))
    (hφ : rep φ =ᶠ[𝓝 (τ : ℂ)] fun z => ∑' m, M m * z ^ m) :
    ∀ E : ℂ → ℂ, ((∃ p ∈ S, E = chartAt p) ∨ E = chartInf) →
      ∃ c : ℝ, (∀ w : ℂ, w.re < c → E w ∉ S) ∧ ∀ w₀ : ℂ, w₀.re < c → ∃ e : ℕ, 0 < e ∧
        ∀ {ι : Type} (s : Finset ι) (δ : ι → Path (τ : ℂ) (E w₀)), (∀ i t, δ i t ∉ S) →
        ∀ F : ι → I → ℂ → ℂ, (∀ i, IsContinuation (δ i) (F i)) →
        (∀ i, F i 0 =ᶠ[𝓝 (τ : ℂ)] rep φ) →
        ∀ u : ι → ℂ → ℂ, (∀ i, AnalyticOnNhd ℂ (u i) {w | w.re < c}) →
          (∀ i, (F i 1 ∘ E) =ᶠ[𝓝 w₀] u i) → ∀ a : ι → ℂ,
          (∀ w : ℂ, w.re < c → kSum e (q + 1) (fun z => ∑ i ∈ s, a i * u i z) w = 0) ∧
          (∑ i ∈ s, a i = 0 →
            ∀ w : ℂ, w.re < c → kSum e q (fun z => ∑ i ∈ s, a i * u i z) w = 0) := by
  have hτn : ‖(τ : ℂ)‖ = τ := by rw [Complex.norm_real, Real.norm_of_nonneg hτ.le]
  have ht : ‖(τ : ℂ)‖ < ρ := by rw [hτn]; exact hτρ
  obtain ⟨ρ', hρ', hMk, hrest⟩ := lattice_any hS hM hG hτ hτρ hray φ hφ
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hfd⟩ := hrest
  have hxφ := sumN_eq_adm hS φ hφ hρ' hMk
  obtain ⟨L, hL⟩ := exists_loops hS (sumN hS hρ' ⟨_, hMk⟩) hfd
  rw [hxφ] at hL
  obtain ⟨hNp, hNi, hDi⟩ := deg_any hM hS hG ht φ hφ
  have hτS : (τ : ℂ) ∉ S := hray τ hτ le_rfl
  intro E hE
  rcases hE with ⟨p, hp, rfl⟩ | rfl
  · exact cor_mono_unif hS.countable hτS (differentiable_chartAt p).continuous (hNp p hp).1
      (hNp p hp).2 L hL
  · exact cor_mono_unif hS.countable hτS differentiable_chartInf.continuous hNi hDi L hL

/-- **Corollary mono with `e` independent of the base point.** As `cor_mono_unif`, with the
integer `e` chosen once for the puncture: the branches at `E w₀` are carried to a fixed base
point `E w⋆` along the chart image of a segment (`chart_end`). -/
theorem cor_mono_unif_e {S : Set ℂ} {t₀ : ℂ} (hSc : S.Countable) (ht₀ : t₀ ∉ S) {E : ℂ → ℂ}
    (hEd : Differentiable ℂ E)
    {φ : O S t₀} {q : ℕ} (hN : NilsAtDeg (q + 1) φ E) (hD : DiffAtDeg q φ E)
    (L : Finset (ThmE.Analytic.Loop S t₀))
    (hL : ∀ γ : ThmE.Analytic.Loop S t₀, ∃ c : ThmE.Analytic.Loop S t₀ → ℂ, rep (contMap γ φ) =ᶠ[𝓝 t₀] fun z =>
        rep φ z + ∑ k ∈ L, c k * (rep (contMap k φ) z - rep φ z)) :
    ∃ c : ℝ, (∀ w : ℂ, w.re < c → E w ∉ S) ∧ ∃ e : ℕ, 0 < e ∧ ∀ w₀ : ℂ, w₀.re < c →
      ∀ {ι : Type} (s : Finset ι) (δ : ι → Path t₀ (E w₀)), (∀ i t, δ i t ∉ S) →
      ∀ F : ι → I → ℂ → ℂ, (∀ i, IsContinuation (δ i) (F i)) → (∀ i, F i 0 =ᶠ[𝓝 t₀] rep φ) →
      ∀ u : ι → ℂ → ℂ, (∀ i, AnalyticOnNhd ℂ (u i) {w | w.re < c}) →
        (∀ i, (F i 1 ∘ E) =ᶠ[𝓝 w₀] u i) → ∀ a : ι → ℂ,
        (∀ w : ℂ, w.re < c → kSum e (q + 1) (fun z => ∑ i ∈ s, a i * u i z) w = 0) ∧
        (∑ i ∈ s, a i = 0 →
          ∀ w : ℂ, w.re < c → kSum e q (fun z => ∑ i ∈ s, a i * u i z) w = 0) := by
  obtain ⟨c, hcS, hmain⟩ := cor_mono_unif hSc ht₀ hEd.continuous hN hD L hL
  have hws : ((c - 1 : ℝ) : ℂ).re < c := by rw [Complex.ofReal_re]; linarith
  obtain ⟨e, he, hk⟩ := hmain _ hws
  refine ⟨c, hcS, e, he, fun w₀ hw₀ ι s δ hδ F hF hF0 u hu hue a => ?_⟩
  set ws : ℂ := ((c - 1 : ℝ) : ℂ)
  let δ' : ι → Path t₀ (E ws) := fun i => (δ i).trans (echart hEd.continuous w₀ ws)
  have hδ' : ∀ i t, δ' i t ∉ S := by
    intro i t
    show ((δ i).trans (echart hEd.continuous w₀ ws)) t ∉ S
    rw [Path.trans_apply]
    split_ifs
    · exact hδ i _
    · exact hcS _ (seg_mem (convex_halfSpace_re_lt c) hw₀ hws _)
  have hH : ∀ i, ∃ H : I → ℂ → ℂ, IsContinuation (δ' i) H ∧ H 0 =ᶠ[𝓝 t₀] rep φ :=
    fun i => (rep_cont φ).2 _ (δ' i) (hδ' i)
  choose H hH hH0 using hH
  exact hk s δ' hδ' H hH hH0 u hu (fun i => chart_end hEd hw₀ hws (hF i) (hF0 i) (hu i) (hue i)
    (hH i) (hH0 i)) a

/-- **Corollary mono** for every admissible `Σ = S ∪ {∞}` and base point `τ`, with the order of
quantifiers of variation.tex: for every `p ∈ Σ` there is an integer `e > 0` such that, at every
base point `E w₀` of a punctured neighbourhood of `p` (`E` the chart, `Re w₀ < c`), combinations
of branches of `G` are killed by `(T^e - 1)^{n+1}`, and by `(T^e - 1)^n` when the coefficients
sum to zero (`T` the translation by `2πi`, `n = q + 1`). -/
theorem cor_mono_any_e {q : ℕ} {M : ℕ → ℂ} (hM : HasPres (q + 1) M) (hS : S.Finite) {ρ : ℝ}
    (hG : ∀ t : ℂ, ‖t‖ < ρ → HasSum (fun m => M m * t ^ m) (∑' m, M m * t ^ m))
    {τ : ℝ} (hτ : 0 < τ) (hτρ : τ < ρ) (hray : RayFree S τ) (φ : O S (τ : ℂ))
    (hφ : rep φ =ᶠ[𝓝 (τ : ℂ)] fun z => ∑' m, M m * z ^ m) :
    ∀ E : ℂ → ℂ, ((∃ p ∈ S, E = chartAt p) ∨ E = chartInf) →
      ∃ c : ℝ, (∀ w : ℂ, w.re < c → E w ∉ S) ∧ ∃ e : ℕ, 0 < e ∧ ∀ w₀ : ℂ, w₀.re < c →
        ∀ {ι : Type} (s : Finset ι) (δ : ι → Path (τ : ℂ) (E w₀)), (∀ i t, δ i t ∉ S) →
        ∀ F : ι → I → ℂ → ℂ, (∀ i, IsContinuation (δ i) (F i)) →
        (∀ i, F i 0 =ᶠ[𝓝 (τ : ℂ)] rep φ) →
        ∀ u : ι → ℂ → ℂ, (∀ i, AnalyticOnNhd ℂ (u i) {w | w.re < c}) →
          (∀ i, (F i 1 ∘ E) =ᶠ[𝓝 w₀] u i) → ∀ a : ι → ℂ,
          (∀ w : ℂ, w.re < c → kSum e (q + 1) (fun z => ∑ i ∈ s, a i * u i z) w = 0) ∧
          (∑ i ∈ s, a i = 0 →
            ∀ w : ℂ, w.re < c → kSum e q (fun z => ∑ i ∈ s, a i * u i z) w = 0) := by
  have hτn : ‖(τ : ℂ)‖ = τ := by rw [Complex.norm_real, Real.norm_of_nonneg hτ.le]
  have ht : ‖(τ : ℂ)‖ < ρ := by rw [hτn]; exact hτρ
  obtain ⟨ρ', hρ', hMk, hrest⟩ := lattice_any hS hM hG hτ hτρ hray φ hφ
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hfd⟩ := hrest
  have hxφ := sumN_eq_adm hS φ hφ hρ' hMk
  obtain ⟨L, hL⟩ := exists_loops hS (sumN hS hρ' ⟨_, hMk⟩) hfd
  rw [hxφ] at hL
  obtain ⟨hNp, hNi, hDi⟩ := deg_any hM hS hG ht φ hφ
  have hτS : (τ : ℂ) ∉ S := hray τ hτ le_rfl
  intro E hE
  rcases hE with ⟨p, hp, rfl⟩ | rfl
  · exact cor_mono_unif_e hS.countable hτS (differentiable_chartAt p) (hNp p hp).1
      (hNp p hp).2 L hL
  · exact cor_mono_unif_e hS.countable hτS differentiable_chartInf hNi hDi L hL

end SemialgMoments.MG
