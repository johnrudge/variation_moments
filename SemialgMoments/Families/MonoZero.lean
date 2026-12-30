module

public import SemialgMoments.Families.MonoAny

/-!
# Corollary mono at `p = 0`, with the same `e`, and Corollary reducible (algebraic case)

variation.tex, Corollary mono: "for every `p ∈ Σ` there is an integer `e > 0` with
`(T^e - 1)^n W = 0`, `(T^e - 1)^{n+1} V = 0`. At `p = 0`, with the straight path,
`(T^e - 1)^n V = 0`." `cor_mono_zero_any` gives all three for one `e` at `p = 0`, for every
admissible `Σ ∋ 0`: the continuation of `G` from inside the disc is a `2πi`-periodic branch on the
whole half plane (identity theorem), and `V = ℂ G + W`.

* `ext_half`: a branch at `E w₀` extends analytically to the whole half plane `Re w < c`.
* `cor_mono_zero_any`.
* `cor_algebraic_any`: Corollary reducible, "in particular": a germ of `G` algebraic over `ℂ(t)`
  is rational, for every admissible `Σ`.
-/

@[expose] public section
noncomputable section

open Filter Topology Set Metric unitInterval Complex Problem26 Polynomial
open OAI.NumberTheory.Transcendence
open SemialgMoments.ArithVar SemialgMoments.ArithVar.VarN SemialgMoments.Monodromy
open SemialgMoments.ThmE.Analytic SemialgMoments.PSEval

namespace SemialgMoments.MG

open BranchClaim

/-- **A branch extends to the half plane.** -/
theorem ext_half {S : Set ℂ} {t₀ : ℂ} {E : ℂ → ℂ} (hEd : Differentiable ℂ E) {c : ℝ}
    (hcS : ∀ w : ℂ, w.re < c → E w ∉ S) (φ : O S t₀) {w₀ : ℂ} (hw₀ : w₀.re < c)
    (δ : Path t₀ (E w₀)) (hδ : ∀ t, δ t ∉ S) {F : I → ℂ → ℂ} (hF : IsContinuation δ F)
    (hF0 : F 0 =ᶠ[𝓝 t₀] rep φ) :
    ∃ u : ℂ → ℂ, AnalyticOnNhd ℂ u {w | w.re < c} ∧ (F 1 ∘ E) =ᶠ[𝓝 w₀] u := by
  have hcont : ContIn {w : ℂ | w.re < c} w₀ (F 1 ∘ E) := by
    intro x κ hκ
    set γ : Path t₀ (E x) := δ.trans (κ.map hEd.continuous) with hγ
    have hav : ∀ t, γ t ∉ S := by
      intro t
      rw [hγ, Path.trans_apply]
      split_ifs
      · exact hδ _
      · exact hcS _ (hκ _)
    obtain ⟨K, hK, hK0⟩ := (rep_cont φ).2 (E x) γ hav
    have h1 := (hK.comp continuous_half₁).congr_path (trans_half₁ _ _)
    have m : K (half₁ 1) =ᶠ[𝓝 (E w₀)] F 1 := by
      have := h1.eventuallyEq δ.continuous hF (t₀ := 0)
        (by simp only [Function.comp_apply, half₁_zero, δ.source]; exact hK0.trans hF0.symm) 1
      simpa [δ.target] using this
    have h2 := (hK.comp continuous_half₂).congr_path (trans_half₂ _ _)
    have h2' := h2.pullbackMap hEd κ.continuous rfl
    refine ⟨fun t => (K ∘ half₂) t ∘ E, h2', ?_⟩
    simp only [Function.comp_apply, half₂_zero]
    exact m.comp_tendsto (hEd.continuous.tendsto w₀)
  obtain ⟨u, hu, hu0, -⟩ := exists_global (convex_halfSpace_re_lt c)
    (isOpen_lt continuous_re continuous_const) hw₀ hcont
  exact ⟨u, hu, hu0.symm⟩

theorem shiftPoly_mono {e d d' : ℕ} {c : ℝ} {u : ℂ → ℂ} (h : ShiftPoly e d c u) (hd : d ≤ d') :
    ShiftPoly e d' c u := fun w hw => by
  obtain ⟨Q, hQ, hQu⟩ := h w hw
  exact ⟨Q, hQ.trans hd, hQu⟩

/-- **Corollary mono at `p = 0`** for every admissible `Σ = S ∪ {∞}` with `0 ∈ S` and base point
`τ`: one `e > 0` such that, at every base point `e^{w₀}` (`Re w₀ < c`), combinations of branches of
`G` are killed by `(T^e - 1)^{n+1}` (all of `V`, and in fact by `(T^e - 1)^n`) and by
`(T^e - 1)^n` when the coefficients sum to zero (`W`). Here `n = q + 1`. -/
theorem cor_mono_zero_any {q : ℕ} {M : ℕ → ℂ} (hM : HasPres (q + 1) M) {S : Set ℂ}
    (hS : S.Finite) (h0S : (0 : ℂ) ∈ S) {ρ : ℝ}
    (hG : ∀ t : ℂ, ‖t‖ < ρ → HasSum (fun m => M m * t ^ m) (∑' m, M m * t ^ m))
    {τ : ℝ} (hτ : 0 < τ) (hτρ : τ < ρ) (hray : RayFree S τ) (φ : O S (τ : ℂ))
    (hφ : rep φ =ᶠ[𝓝 (τ : ℂ)] fun z => ∑' m, M m * z ^ m) :
    ∃ c : ℝ, (∀ w : ℂ, w.re < c → chartAt 0 w ∉ S) ∧ ∃ e : ℕ, 0 < e ∧ ∀ w₀ : ℂ, w₀.re < c →
      ∀ {ι : Type} (s : Finset ι) (δ : ι → Path (τ : ℂ) (chartAt 0 w₀)), (∀ i t, δ i t ∉ S) →
      ∀ F : ι → I → ℂ → ℂ, (∀ i, IsContinuation (δ i) (F i)) →
      (∀ i, F i 0 =ᶠ[𝓝 (τ : ℂ)] rep φ) →
      ∀ u : ι → ℂ → ℂ, (∀ i, AnalyticOnNhd ℂ (u i) {w | w.re < c}) →
        (∀ i, (F i 1 ∘ chartAt 0) =ᶠ[𝓝 w₀] u i) → ∀ a : ι → ℂ,
        (∀ w : ℂ, w.re < c → kSum e (q + 1) (fun z => ∑ i ∈ s, a i * u i z) w = 0) ∧
        (∑ i ∈ s, a i = 0 →
          ∀ w : ℂ, w.re < c → kSum e q (fun z => ∑ i ∈ s, a i * u i z) w = 0) ∧
        (∀ w : ℂ, w.re < c → kSum e q (fun z => ∑ i ∈ s, a i * u i z) w = 0) := by
  classical
  obtain ⟨c, hcS, e, he, hmain⟩ :=
    cor_mono_any_e hM hS hG hτ hτρ hray φ hφ (chartAt 0) (Or.inl ⟨0, h0S, rfl⟩)
  set G : ℂ → ℂ := fun z => ∑' m, M m * z ^ m with hGdef
  have hρ : 0 < ρ := hτ.trans hτρ
  have hGa : AnalyticOnNhd ℂ G (ball 0 ρ) := chk_analytic hρ hG
  have hE : Differentiable ℂ (chartAt 0) := differentiable_chartAt 0
  set L : ℝ := min c (Real.log ρ) with hL
  have hexp : ∀ w : ℂ, w.re < L → chartAt 0 w ∈ ball (0 : ℂ) ρ := by
    intro w hw
    rw [mem_ball_zero_iff, ThmE.Analytic.chartAt, zero_add, Complex.norm_exp]
    calc Real.exp w.re < Real.exp (Real.log ρ) :=
          Real.exp_lt_exp.2 (lt_of_lt_of_le hw (min_le_right _ _))
      _ = ρ := Real.exp_log hρ
  -- a base point inside the disc, and the branch `G` there
  set w₁ : ℂ := ((L - 1 : ℝ) : ℂ) with hw₁
  have hw₁L : w₁.re < L := by rw [hw₁, Complex.ofReal_re]; linarith
  have hw₁c : w₁.re < c := lt_of_lt_of_le hw₁L (min_le_left _ _)
  have hτb : (τ : ℂ) ∈ ball (0 : ℂ) ρ := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hτ.le]; exact hτρ
  have hτS : (τ : ℂ) ∉ S := hray τ hτ le_rfl
  obtain ⟨δ₁, hδ₁, F₁, hF₁, hF₁0, hF₁1⟩ :=
    move_path (S₀ := ∅) hS finite_empty hGa (hexp w₁ hw₁L) hτb (by simpa using hτS)
      (x := chartAt 0 w₁) (by simpa using hcS w₁ hw₁c) (Path.refl _)
      (Monodromy.isContinuation_const fun _ => hGa _ (hexp w₁ hw₁L)) EventuallyEq.rfl
  have hδ₁' : ∀ t, δ₁ t ∉ S := fun t h => hδ₁ t (Or.inl h)
  obtain ⟨u₁, hu₁, hu₁0⟩ := ext_half hE hcS φ hw₁c δ₁ hδ₁' hF₁ (hF₁0.trans hφ.symm)
  -- `u₁ = G ∘ chart` on the half plane `Re w < L`, hence `u₁` is `2πi`-periodic
  have hHL : IsPreconnected {w : ℂ | w.re < L} := (convex_halfSpace_re_lt L).isPreconnected
  have hHc : IsPreconnected {w : ℂ | w.re < c} := (convex_halfSpace_re_lt c).isPreconnected
  have hGE : AnalyticOnNhd ℂ (G ∘ chartAt 0) {w : ℂ | w.re < L} := fun w hw =>
    (hGa _ (hexp w hw)).comp (hE.analyticAt w)
  have hLc : {w : ℂ | w.re < L} ⊆ {w : ℂ | w.re < c} := fun w (hw : w.re < L) =>
    show w.re < c from lt_of_lt_of_le hw (min_le_left _ _)
  have heqL : EqOn u₁ (G ∘ chartAt 0) {w : ℂ | w.re < L} := by
    refine (hu₁.mono hLc).eqOn_of_preconnected_of_eventuallyEq hGE hHL hw₁L ?_
    exact hu₁0.symm.trans ((hF₁1.symm).comp_tendsto (hE.continuous.tendsto w₁))
  have hper2 : ∀ w : ℂ, chartAt 0 (w + 2 * Real.pi * Complex.I) = chartAt 0 w := fun w => by
    simp only [ThmE.Analytic.chartAt, zero_add, Complex.exp_add, Complex.exp_two_pi_mul_I,
      mul_one]
  have hshift : AnalyticOnNhd ℂ (fun w => u₁ (w + 2 * Real.pi * Complex.I)) {w : ℂ | w.re < c} :=
    fun w hw => (hu₁ _ (show (w + 2 * Real.pi * Complex.I).re < c by simpa using hw)).comp_of_eq
      (analyticAt_id.add analyticAt_const) rfl
  have hper : ∀ w : ℂ, w.re < c → u₁ (w + 2 * Real.pi * Complex.I) = u₁ w := by
    have hO : IsOpen {w : ℂ | w.re < L} := isOpen_lt continuous_re continuous_const
    have hev : (fun w => u₁ (w + 2 * Real.pi * Complex.I)) =ᶠ[𝓝 w₁] u₁ := by
      filter_upwards [hO.mem_nhds hw₁L] with w hw
      have hw' : (w + 2 * Real.pi * Complex.I).re < L := by simpa using hw
      rw [heqL hw', heqL hw]
      simp only [Function.comp_apply, hper2]
    intro w hw
    exact hshift.eqOn_of_preconnected_of_eventuallyEq hu₁ hHc hw₁c hev hw
  set u₂ : ℂ → ℂ := fun w => if w.re < c then u₁ w else 0 with hu₂
  have hu₂per : ∀ w, u₂ (w + 2 * Real.pi * Complex.I) = u₂ w := fun w => by
    have hre : (w + 2 * Real.pi * Complex.I).re = w.re := by simp
    simp only [hu₂, hre]
    split_ifs with h
    · exact hper w h
    · rfl
  have hkill₁ : ∀ w : ℂ, w.re < c → kSum e q u₁ w = 0 := fun w hw => by
    rw [kSum_congr (u := u₁) (v := u₂) (fun z hz => by simp [hu₂, hz]) hw]
    exact (shiftPoly_mono (shiftPoly_periodic hu₂per e c) (Nat.zero_le q)).kill hw
  refine ⟨c, hcS, e, he, fun w₀ hw₀ ι s δ hδ F hF hF0 u hu hue a =>
    ⟨(hmain w₀ hw₀ s δ hδ F hF hF0 u hu hue a).1,
     (hmain w₀ hw₀ s δ hδ F hF hF0 u hu hue a).2, fun w hw => ?_⟩⟩
  -- the branch `u₁` at `e^{w₀}`
  set δ₀ : Path (τ : ℂ) (chartAt 0 w₀) := δ₁.trans (echart hE.continuous w₁ w₀) with hδ₀
  have hδ₀S : ∀ t, δ₀ t ∉ S := by
    intro t
    rw [hδ₀, Path.trans_apply]
    split_ifs
    · exact hδ₁' _
    · exact hcS _ (seg_mem (convex_halfSpace_re_lt c) hw₁c hw₀ _)
  obtain ⟨H, hH, hH0⟩ := (rep_cont φ).2 _ δ₀ hδ₀S
  have hHu : (H 1 ∘ chartAt 0) =ᶠ[𝓝 w₀] u₁ :=
    chart_end hE hw₁c hw₀ hF₁ (hF₁0.trans hφ.symm) hu₁ hu₁0 hH hH0
  -- the augmented family: `δ₀` with coefficient `-Σ a_i`
  let δ' : Option ι → Path (τ : ℂ) (chartAt 0 w₀) := fun o => o.elim δ₀ δ
  let F' : Option ι → I → ℂ → ℂ := fun o => o.elim H F
  let u' : Option ι → ℂ → ℂ := fun o => o.elim u₁ u
  let a' : Option ι → ℂ := fun o => o.elim (-∑ i ∈ s, a i) a
  have h := (hmain w₀ hw₀ (Finset.insertNone s) δ'
    (by rintro (_ | i) t; exacts [hδ₀S t, hδ i t]) F'
    (by rintro (_ | i); exacts [hH, hF i]) (by rintro (_ | i); exacts [hH0, hF0 i]) u'
    (by rintro (_ | i); exacts [hu₁, hu i]) (by rintro (_ | i); exacts [hHu, hue i]) a').2
    (by simp [a', Finset.sum_insertNone]) w hw
  have hsum : (fun z => ∑ o ∈ Finset.insertNone s, a' o * u' o z) =
      fun z => (-∑ i ∈ s, a i) * u₁ z + ∑ i ∈ s, a i * u i z := by
    funext z; simp [a', u', Finset.sum_insertNone]
  rw [hsum, kSum_add, kSum_const_mul, hkill₁ w hw, mul_zero, zero_add] at h
  exact h

end SemialgMoments.MG

namespace SemialgMoments.ThmE.Analytic

open SemialgMoments.ThmE.Concrete SemialgMoments.MG
open OAI.NumberTheory.Transcendence SemialgMoments.ArithVar SemialgMoments.ArithVar.VarN
open SemialgMoments.Monodromy SemialgMoments.PSEval SemialgMoments.DiffWr

variable {S : Set ℂ} (hS : S.Finite) {τ : ℝ}

local notation "FNτ" => FN (t₀ := (τ : ℂ)) hS
local notation "NRτ" => NR (τ : ℂ) hS
local notation "ιN" => algebraMap (NR (τ : ℂ) hS) (FN (t₀ := (τ : ℂ)) hS)

/-- **Corollary reducible, algebraic case**, for every admissible `Σ = S ∪ {∞}` (`0 ∈ S`) and base
point `τ`: if the germ of `G` is algebraic over `ℂ(t)`, it is rational. -/
theorem cor_algebraic_any {n : ℕ} {M : ℕ → ℂ} (hM : HasPres n M)
    (halg : ∀ m, M m ∈ Problem26.KZ.Qbar) (h0S : (0 : ℂ) ∈ S) {ρ : ℝ}
    (hG : ∀ t : ℂ, ‖t‖ < ρ → HasSum (fun m => M m * t ^ m) (∑' m, M m * t ^ m))
    (hτ : 0 < τ) (hτρ : τ < ρ) (hray : RayFree S τ) (φ : O S (τ : ℂ))
    (hφ : rep φ =ᶠ[𝓝 (τ : ℂ)] fun z => ∑' m, M m * z ^ m) :
    ∃ x : NRτ, (x : O S (τ : ℂ)) = φ ∧
      ∀ p : Polynomial FNτ, p ≠ 0 → (∀ i, p.coeff i ∈ Set.range (ψ hS (τ := τ))) →
        p.eval (ιN x) = 0 → ιN x ∈ Set.range (ψ hS (τ := τ)) := by
  obtain ⟨x, hxφ, hx, ρ', hτρ', hg⟩ := exists_nr hS hM hG hτ hτρ φ hφ
  exact ⟨x, hxφ, fun p hp hpK hroot =>
    cor_algebraic_uncond hS h0S hτ hray (hasPres_succ_of_le hM) halg hτρ' hg x hx p hp hpK
      hroot⟩

end SemialgMoments.ThmE.Analytic
