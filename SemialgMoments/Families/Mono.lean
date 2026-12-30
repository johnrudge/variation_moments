module

public import SemialgMoments.Families.MonoDeg
public import SemialgMoments.Families.MG1
public import SemialgMoments.Families.RayDeg
public import SemialgMoments.Families.RayCoeff

/-!
# Corollary mono: local monodromy is unipotent of bounded length

For a presentation of dimension at most `n`, let `p` be a puncture (a point of `S`, or `∞`).
In the logarithmic coordinate `w` of the chart at `p` (`t = p + e^w`, resp. `t = e^{-w}`), a
branch of `G` continued to a point of a left half plane is a function `u` analytic on the half
plane, and the local monodromy `T` is `u ↦ u(· + 2πi)`.

* `nilsAtDeg_chartAt`, `nilsAtDeg_chartInf`: every branch `u` satisfies `ShiftPoly e n`, so
  `(T^e - 1)^{n+1} u = 0` (Corollary raycoeff: degree `≤ n` in `log`).
* `diffAtDeg_chartAt`, `diffAtDeg_chartInf`: the difference of two branches satisfies
  `ShiftPoly e (n - 1)`, so `(T^e - 1)^n` kills it.
* `cor_mono_V`, `cor_mono_W`: a common `e` for an element of `V` (a finite combination of
  branches), killed by `(T^e - 1)^{n+1}`, and of `W` (coefficients of sum zero), killed by
  `(T^e - 1)^n`, on the whole half plane.
-/

@[expose] public section
noncomputable section

open Filter Topology Set Metric unitInterval Complex MeasureTheory Problem26 MvPolynomial
open OAI.NumberTheory.Transcendence
open SemialgMoments.ArithVar SemialgMoments.ArithVar.VarN SemialgMoments.Monodromy
open SemialgMoments.ThmE.Analytic

namespace SemialgMoments.MG

/-- `u` satisfies `ShiftPoly e d` on some half plane, for some `e > 0`. -/
def LocDeg (d : ℕ) (u : ℂ → ℂ) : Prop := ∃ e : ℕ, 0 < e ∧ ∃ c' : ℝ, ShiftPoly e d c' u

/-- `NilsAt` with `Nils u` replaced by the degree bound `LocDeg d u`. -/
def NilsAtDeg {S : Set ℂ} {t₀ : ℂ} (d : ℕ) (φ : O S t₀) (e : ℂ → ℂ) : Prop :=
  ∃ c : ℝ, (∀ w : ℂ, w.re < c → e w ∉ S) ∧ ∀ w₀ : ℂ, w₀.re < c → ∀ δ : Path t₀ (e w₀),
    (∀ t, δ t ∉ S) → ∀ F : I → ℂ → ℂ, IsContinuation δ F → F 0 =ᶠ[𝓝 t₀] rep φ →
      ∃ u : ℂ → ℂ, LocDeg d u ∧ AnalyticOnNhd ℂ u {w | w.re < c} ∧ (F 1 ∘ e) =ᶠ[𝓝 w₀] u

theorem locDeg_from_InI {n : ℕ} {u : ℂ → ℂ} {c : ℝ} (hu : AnalyticOnNhd ℂ u {w | w.re < c})
    (a α ξ : ℂ) {β : ℝ → ℂ} {η : ℝ} (hη : 0 < η) (hβ : InI n β)
    (hβc : ContinuousOn β (Ioo 0 η))
    (hrel : ∀ᶠ r in 𝓝[>] (0 : ℝ), u (wc a r) = (α + ξ * r) * β r) : LocDeg n u := by
  obtain ⟨e, k₀, J, g, hconv, hco⟩ := coeff_of_inI' hβ hη hβc
  have ht := convExp_trunc hconv n fun k j hj hnj => (hco k j hj).2 hnj
  obtain ⟨c', hc'⟩ := shiftPoly_of_curve hu a (convExp_mul_lin ht α ξ) hrel
  exact ⟨e, hconv.pos, c', hc'.mono_d (min_le_right _ _)⟩

theorem locDeg_from_InTwoPiI {q : ℕ} {u : ℂ → ℂ} {c : ℝ}
    (hu : AnalyticOnNhd ℂ u {w | w.re < c}) (a α ξ : ℂ) {Δ : ℝ → ℂ} {η : ℝ} (hη : 0 < η)
    (hΔ : InTwoPiI (q + 1) Δ) (hΔc : ContinuousOn Δ (Ioo 0 η))
    (hrel : ∀ᶠ r in 𝓝[>] (0 : ℝ), u (wc a r) = (α + ξ * r) * Δ r) : LocDeg q u := by
  obtain ⟨e, k₀, J, g, hconv, hco⟩ := coeff_of_inTwoPiI hΔ hη hΔc
  have ht := convExp_trunc hconv q fun k j hj hqj => by
    rcases hco k j hj with h | ⟨hlt, -⟩
    · exact h
    · omega
  obtain ⟨c', hc'⟩ := shiftPoly_of_curve hu a (convExp_mul_lin ht α ξ) hrel
  exact ⟨e, hconv.pos, c', hc'.mono_d (min_le_right _ _)⟩

section Mg

variable {n : ℕ} {M : ℕ → ℂ} {S : Set ℂ} {B : ℂ → (ℂ → ℂ) → Prop} {ρ : ℝ} {t₀ : ℂ}

/-- **Lemma mg(1) at a finite puncture, with the degree bound of Corollary raycoeff.** -/
theorem nilsAtDeg_chartAt (hM : HasPres n M) (hS : S.Finite) (hB : BranchSys Sᶜ B)
    (hρ : 0 < ρ) (hG : ∀ t : ℂ, ‖t‖ < ρ → HasSum (fun m => M m * t ^ m) (∑' m, M m * t ^ m))
    (ht₀ρ : ‖t₀‖ < ρ) (hGB : B t₀ (fun z => ∑' m, M m * z ^ m))
    {p : ℂ} (hp : p ∈ S) (hpa : IsAlgebraic ℚ p) (hpt : p ≠ 0 → ‖t₀‖ < ‖p‖)
    (φ : O S t₀) (hφ : rep φ =ᶠ[𝓝 t₀] fun z => ∑' m, M m * z ^ m) :
    NilsAtDeg n φ (chartAt p) := by
  set G : ℂ → ℂ := fun z => ∑' m, M m * z ^ m with hGdef
  have hGa : AnalyticAt ℂ G t₀ := chk_analytic hρ hG t₀ (mem_ball_zero_iff.2 ht₀ρ)
  obtain ⟨c, hc⟩ := chartAt_avoid hS p
  refine ⟨c, hc, fun w₀ hw₀ δ hδ F hF hF0 => ?_⟩
  have hF0' : F 0 =ᶠ[𝓝 t₀] G := hF0.trans hφ
  obtain ⟨u, hu, hu0, hall⟩ :=
    exists_u hB (differentiable_chartAt p) hc hGa hGB hw₀ δ hδ hF hF0'
  refine ⟨u, ?_, hu, hu0.symm⟩
  set a : ℂ := p⁻¹ with ha
  obtain ⟨η, hη, hηs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (eventually_wc a c)
  have hη0 : (0 : ℝ) < η := hη
  set t₁ : ℝ := η / 2 with ht₁def
  have ht₁ : 0 < t₁ := by positivity
  have hcur : ∀ x : ℝ, 0 < x → x ≤ t₁ → ‖a‖ * x < 1 / 2 ∧ (wc a x).re < c := fun x hx hx' =>
    hηs ⟨hx, by linarith⟩
  set ℓ : ℂ → ℂ := fun t => Complex.log (t - p) with hℓ
  have hpt_eq : ∀ x : ℝ, 0 < x → ‖a‖ * x < 1 / 2 →
      chartAt p (wc a x) - p = (x : ℂ) / (1 - a * x) := by
    intro x hx h; simp only [ThmE.Analytic.chartAt, add_sub_cancel_left]; exact wc_exp hx h
  have hℓw : ∀ x : ℝ, 0 < x → ‖a‖ * x < 1 / 2 → ℓ (chartAt p (wc a x)) = wc a x := by
    intro x hx h; simp only [hℓ]; rw [hpt_eq x hx h]; rfl
  have hℓA : ∀ x : ℝ, 0 < x → ‖a‖ * x < 1 / 2 → AnalyticAt ℂ ℓ (chartAt p (wc a x)) := by
    intro x hx h
    have hs : chartAt p (wc a x) - p ∈ slitPlane := by
      rw [hpt_eq x hx h]; exact wc_mem_slit h hx
    exact (analyticAt_id.sub analyticAt_const).clog hs
  have hℓe : ∀ x : ℝ, 0 < x → ‖a‖ * x < 1 / 2 →
      ∀ᶠ t in 𝓝 (chartAt p (wc a x)), chartAt p (ℓ t) = t := by
    intro x hx h
    have hne : chartAt p (wc a x) ≠ p := by
      intro he
      have := hpt_eq x hx h
      rw [he, sub_self] at this
      exact div_ne_zero (Complex.ofReal_ne_zero.2 hx.ne') (one_sub_ne h hx.le) this.symm
    filter_upwards [continuousAt_id.eventually_ne hne] with t ht
    have ht' : t ≠ p := ht
    simp only [hℓ, ThmE.Analytic.chartAt]
    rw [Complex.exp_log (sub_ne_zero.2 ht')]; ring
  obtain ⟨h1a, h1c⟩ := hcur t₁ ht₁ le_rfl
  obtain ⟨γ, hγS, F', hF', hF'0, hF'1⟩ := branch_along hB (differentiable_chartAt p) hc hGa hGB
    hw₀ δ hδ hF hF0' hall h1c (hℓA t₁ ht₁ h1a).continuousAt (hℓw t₁ ht₁ h1a) (hℓe t₁ ht₁ h1a)
  have huc : ∀ x : ℝ, 0 < x → x ≤ t₁ →
      AnalyticAt ℂ (fun t => u (ℓ t)) (chartAt p (wc a x)) := by
    intro x hx hx'
    obtain ⟨h1, h2⟩ := hcur x hx hx'
    have : AnalyticAt ℂ u (ℓ (chartAt p (wc a x))) := by rw [hℓw x hx h1]; exact hu _ h2
    exact this.comp (hℓA x hx h1)
  have hcontU : ContinuousOn (fun r : ℝ => u (wc a r)) (Ioo 0 t₁) := by
    intro x hx
    obtain ⟨h1, h2⟩ := hcur x hx.1 hx.2.le
    exact ((hu _ h2).continuousAt.comp (continuousAt_wc hx.1 h1)).continuousWithinAt
  have hpoint : ∀ x : ℝ, 0 < x → ‖a‖ * x < 1 / 2 →
      chartAt p (wc a x) = p + (x : ℂ) / (1 - a * x) := fun x hx h =>
    (eq_add_of_sub_eq' (hpt_eq x hx h))
  have hevr : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ r < t₁ := Ioo_mem_nhdsGT ht₁
  by_cases hp0 : p = 0
  · -- the puncture `0`: the ray `t = r`
    have ha0 : a = 0 := by rw [ha, hp0, inv_zero]
    have hpt1 : ∀ x : ℝ, 0 < x → x ≤ t₁ → chartAt p (wc a x) = 1 * (x : ℂ) := by
      intro x hx hx'
      rw [hpoint x hx (hcur x hx hx').1, hp0, ha0]; simp
    have hOne : OneOfRay M 1 (fun r => u (wc a r)) := by
      refine ⟨G, ρ, t₀, t₁, γ, F', fun t => u (ℓ t), hG, ht₀ρ, ht₁, γ.continuous, γ.source,
        by rw [γ.target, hpt1 t₁ ht₁ le_rfl], hF', hF'0, fun x hx hx' => ?_, ?_, ?_⟩
      · rw [← hpt1 x hx hx']; exact huc x hx hx'
      · rw [← hpt1 t₁ ht₁ le_rfl]; exact hF'1.symm
      · filter_upwards [hevr] with r hr
        rw [← hpt1 r hr.1 hr.2.le, hℓw r hr.1 (hcur r hr.1 hr.2.le).1]
    have hI := rays1_ray hM (qbar_of_alg isAlgebraic_one) one_ne_zero hOne
    exact locDeg_from_InI hu a 1 0 ht₁ hI hcontU (Eventually.of_forall fun r => by ring)
  · -- the puncture `p = 1/a`: the ray `s = a - a² r`
    have ha0 : a ≠ 0 := inv_ne_zero hp0
    set ξ : ℂ := -(a ^ 2) with hξ
    have hξ0 : ξ ≠ 0 := neg_ne_zero.2 (pow_ne_zero 2 ha0)
    have hsne : ∀ x : ℝ, 0 < x → ‖a‖ * x < 1 / 2 → a + ξ * x ≠ 0 := by
      intro x hx h
      have : a + ξ * x = a * (1 - a * x) := by rw [hξ]; ring
      rw [this]; exact mul_ne_zero ha0 (one_sub_ne h hx.le)
    have hpt1 : ∀ x : ℝ, 0 < x → x ≤ t₁ → chartAt p (wc a x) = (a + ξ * x)⁻¹ := by
      intro x hx hx'
      have h := (hcur x hx hx').1
      rw [hpoint x hx h]
      have h1 := one_sub_ne h hx.le
      have hp : p = a⁻¹ := by rw [ha, inv_inv]
      have key : (a + ξ * x) * (p + x / (1 - a * x)) = 1 := by
        have e1 : (a + ξ * x) * (p + x / (1 - a * x)) =
            (1 - a * x) * (a * p) + a * x * ((1 - a * x) * (1 - a * x)⁻¹) := by
          rw [hξ, div_eq_mul_inv]; ring
        rw [e1, mul_inv_cancel₀ h1, hp, mul_inv_cancel₀ ha0]; ring
      exact eq_inv_of_mul_eq_one_right key
    have hat : ‖a * t₀‖ < 1 := by
      have hpn : 0 < ‖p‖ := norm_pos_iff.2 hp0
      rw [norm_mul, ha, norm_inv, inv_mul_lt_iff₀ hpn, mul_one]
      exact hpt hp0
    have hOne : OneOfAff M a ξ (fun r => (a + ξ * r)⁻¹ * u (wc a r)) := by
      refine ⟨G, ρ, t₀, t₁, γ, F', fun t => u (ℓ t), hG, ht₀ρ, hat, ht₁, γ.continuous,
        γ.source, by rw [γ.target, hpt1 t₁ ht₁ le_rfl], fun τ hτ => ?_, hF', hF'0,
        fun x hx hx' => ⟨hsne x hx (hcur x hx hx').1, ?_⟩, ?_, ?_⟩
      · apply hγS τ
        have : γ τ = a⁻¹ := eq_inv_of_mul_eq_one_right hτ
        rw [this, ha, inv_inv]; exact hp
      · rw [← hpt1 x hx hx']; exact huc x hx hx'
      · rw [← hpt1 t₁ ht₁ le_rfl]; exact hF'1.symm
      · filter_upwards [hevr] with r hr
        rw [← hpt1 r hr.1 hr.2.le, hℓw r hr.1 (hcur r hr.1 hr.2.le).1]
    have haq : a ∈ KZ.Qbar := qbar_of_alg hpa.inv
    have hξq : ξ ∈ KZ.Qbar := by
      rw [hξ]; exact neg_mem (pow_mem haq 2)
    have hI := rays1_aff hM haq hξq hξ0 hOne
    have hβc : ContinuousOn (fun r : ℝ => (a + ξ * r)⁻¹ * u (wc a r)) (Ioo 0 t₁) := by
      intro x hx
      have h := (hcur x hx.1 hx.2.le).1
      refine ContinuousWithinAt.mul ?_ (hcontU x hx)
      exact ((continuousAt_const.add (continuousAt_const.mul
        Complex.continuous_ofReal.continuousAt)).inv₀ (hsne x hx.1 h)).continuousWithinAt
    refine locDeg_from_InI hu a a ξ ht₁ hI hβc ?_
    filter_upwards [hevr] with r hr
    rw [← mul_assoc, mul_inv_cancel₀ (hsne r hr.1 (hcur r hr.1 hr.2.le).1), one_mul]

/-- **Lemma mg(1) at infinity, with the degree bound of Corollary raycoeff.** -/
theorem nilsAtDeg_chartInf (hM : HasPres n M) (hS : S.Finite) (hB : BranchSys Sᶜ B)
    (hρ : 0 < ρ) (hG : ∀ t : ℂ, ‖t‖ < ρ → HasSum (fun m => M m * t ^ m) (∑' m, M m * t ^ m))
    (ht₀ρ : ‖t₀‖ < ρ) (hGB : B t₀ (fun z => ∑' m, M m * z ^ m))
    (φ : O S t₀) (hφ : rep φ =ᶠ[𝓝 t₀] fun z => ∑' m, M m * z ^ m) :
    NilsAtDeg n φ chartInf := by
  set G : ℂ → ℂ := fun z => ∑' m, M m * z ^ m with hGdef
  have hGa : AnalyticAt ℂ G t₀ := chk_analytic hρ hG t₀ (mem_ball_zero_iff.2 ht₀ρ)
  obtain ⟨c, hc⟩ := chartInf_avoid hS
  refine ⟨c, hc, fun w₀ hw₀ δ hδ F hF hF0 => ?_⟩
  have hF0' : F 0 =ᶠ[𝓝 t₀] G := hF0.trans hφ
  obtain ⟨u, hu, hu0, hall⟩ := exists_u hB differentiable_chartInf hc hGa hGB hw₀ δ hδ hF hF0'
  refine ⟨u, ?_, hu, hu0.symm⟩
  obtain ⟨η, hη, hηs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (eventually_wc 0 c)
  have hη0 : (0 : ℝ) < η := hη
  set t₁ : ℝ := η / 2 with ht₁def
  have ht₁ : 0 < t₁ := by positivity
  have hcur : ∀ x : ℝ, 0 < x → x ≤ t₁ → ‖(0 : ℂ)‖ * x < 1 / 2 ∧ (wc 0 x).re < c :=
    fun x hx hx' => hηs ⟨hx, by linarith⟩
  have h0 : ∀ x : ℝ, ‖(0 : ℂ)‖ * x < 1 / 2 := fun x => by simp
  set ℓ : ℂ → ℂ := fun t => Complex.log t⁻¹ with hℓ
  have hexp : ∀ x : ℝ, 0 < x → cexp (wc 0 x) = x := fun x hx => by
    rw [wc_exp hx (h0 x)]; simp
  have hpt1 : ∀ x : ℝ, 0 < x → chartInf (wc 0 x) = ((0 : ℂ) + 1 * x)⁻¹ := by
    intro x hx; simp only [chartInf]; rw [hexp x hx]; simp
  have hℓw : ∀ x : ℝ, 0 < x → ℓ (chartInf (wc 0 x)) = wc 0 x := by
    intro x hx; simp only [hℓ, chartInf, inv_inv]; rw [wc_exp hx (h0 x)]; rfl
  have hne : ∀ x : ℝ, 0 < x → chartInf (wc 0 x) ≠ 0 := fun x hx => by
    simp only [chartInf]; exact inv_ne_zero (Complex.exp_ne_zero _)
  have hℓA : ∀ x : ℝ, 0 < x → AnalyticAt ℂ ℓ (chartInf (wc 0 x)) := by
    intro x hx
    have hs : (chartInf (wc 0 x))⁻¹ ∈ slitPlane := by
      simp only [chartInf, inv_inv]; rw [wc_exp hx (h0 x)]; exact wc_mem_slit (h0 x) hx
    exact (analyticAt_inv (hne x hx)).clog hs
  have hℓe : ∀ x : ℝ, 0 < x → ∀ᶠ t in 𝓝 (chartInf (wc 0 x)), chartInf (ℓ t) = t := by
    intro x hx
    filter_upwards [continuousAt_id.eventually_ne (hne x hx)] with t ht
    have ht' : t ≠ 0 := ht
    simp only [hℓ, chartInf]
    rw [Complex.exp_log (inv_ne_zero ht'), inv_inv]
  obtain ⟨-, h1c⟩ := hcur t₁ ht₁ le_rfl
  obtain ⟨γ, hγS, F', hF', hF'0, hF'1⟩ := branch_along hB differentiable_chartInf hc hGa hGB
    hw₀ δ hδ hF hF0' hall h1c (hℓA t₁ ht₁).continuousAt (hℓw t₁ ht₁) (hℓe t₁ ht₁)
  have huc : ∀ x : ℝ, 0 < x → x ≤ t₁ →
      AnalyticAt ℂ (fun t => u (ℓ t)) (chartInf (wc 0 x)) := by
    intro x hx hx'
    have : AnalyticAt ℂ u (ℓ (chartInf (wc 0 x))) := by
      rw [hℓw x hx]; exact hu _ (hcur x hx hx').2
    exact this.comp (hℓA x hx)
  have hcontU : ContinuousOn (fun r : ℝ => u (wc 0 r)) (Ioo 0 t₁) := by
    intro x hx
    exact ((hu _ (hcur x hx.1 hx.2.le).2).continuousAt.comp
      (continuousAt_wc hx.1 (h0 x))).continuousWithinAt
  have hevr : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ r < t₁ := Ioo_mem_nhdsGT ht₁
  have hsne : ∀ x : ℝ, 0 < x → (0 : ℂ) + 1 * x ≠ 0 := fun x hx => by
    simpa using Complex.ofReal_ne_zero.2 hx.ne'
  have hOne : OneOfAff M 0 1 (fun r => ((0 : ℂ) + 1 * r)⁻¹ * u (wc 0 r)) := by
    refine ⟨G, ρ, t₀, t₁, γ, F', fun t => u (ℓ t), hG, ht₀ρ, by simp, ht₁, γ.continuous,
      γ.source, by rw [γ.target, hpt1 t₁ ht₁], fun τ => by simp, hF', hF'0,
      fun x hx hx' => ⟨hsne x hx, ?_⟩, ?_, ?_⟩
    · rw [← hpt1 x hx]; exact huc x hx hx'
    · rw [← hpt1 t₁ ht₁]; exact hF'1.symm
    · filter_upwards [hevr] with r hr
      rw [← hpt1 r hr.1, hℓw r hr.1]
  have hI := rays1_aff hM (qbar_of_alg isAlgebraic_zero) (qbar_of_alg isAlgebraic_one)
    one_ne_zero hOne
  have hβc : ContinuousOn (fun r : ℝ => ((0 : ℂ) + 1 * r)⁻¹ * u (wc 0 r)) (Ioo 0 t₁) := by
    intro x hx
    refine ContinuousWithinAt.mul ?_ (hcontU x hx)
    exact ((continuousAt_const.add (continuousAt_const.mul
      Complex.continuous_ofReal.continuousAt)).inv₀ (hsne x hx.1)).continuousWithinAt
  refine locDeg_from_InI hu 0 0 1 ht₁ hI hβc ?_
  filter_upwards [hevr] with r hr
  rw [← mul_assoc, mul_inv_cancel₀ (hsne r hr.1), one_mul]

end Mg

/-! ### Differences of two branches -/

/-- The difference of two branches, continued to the same point of the half plane, satisfies
the degree bound `LocDeg d`. -/
def DiffAtDeg {S : Set ℂ} {t₀ : ℂ} (d : ℕ) (φ : O S t₀) (e : ℂ → ℂ) : Prop :=
  ∃ c : ℝ, (∀ w : ℂ, w.re < c → e w ∉ S) ∧ ∀ w₀ : ℂ, w₀.re < c → ∀ δ δ' : Path t₀ (e w₀),
    (∀ t, δ t ∉ S) → (∀ t, δ' t ∉ S) → ∀ F F' : I → ℂ → ℂ, IsContinuation δ F →
      IsContinuation δ' F' → F 0 =ᶠ[𝓝 t₀] rep φ → F' 0 =ᶠ[𝓝 t₀] rep φ →
      ∃ u u' : ℂ → ℂ, LocDeg d (fun w => u w - u' w) ∧ AnalyticOnNhd ℂ u {w | w.re < c} ∧
        AnalyticOnNhd ℂ u' {w | w.re < c} ∧ (F 1 ∘ e) =ᶠ[𝓝 w₀] u ∧ (F' 1 ∘ e) =ᶠ[𝓝 w₀] u'

section Diff

variable {q : ℕ} {M : ℕ → ℂ} {S : Set ℂ} {B : ℂ → (ℂ → ℂ) → Prop} {ρ : ℝ} {t₀ : ℂ}

/-- **Corollary mono at a finite puncture, for `W`**: the difference of two branches has degree
`≤ n - 1` in `log`. -/
theorem diffAtDeg_chartAt (hM : HasPres (q + 1) M) (hS : S.Finite) (hB : BranchSys Sᶜ B)
    (hρ : 0 < ρ) (hG : ∀ t : ℂ, ‖t‖ < ρ → HasSum (fun m => M m * t ^ m) (∑' m, M m * t ^ m))
    (ht₀ρ : ‖t₀‖ < ρ) (hGB : B t₀ (fun z => ∑' m, M m * z ^ m))
    {p : ℂ} (hp : p ∈ S) (hpa : IsAlgebraic ℚ p) (hpt : p ≠ 0 → ‖t₀‖ < ‖p‖)
    (φ : O S t₀) (hφ : rep φ =ᶠ[𝓝 t₀] fun z => ∑' m, M m * z ^ m) :
    DiffAtDeg q φ (chartAt p) := by
  set G : ℂ → ℂ := fun z => ∑' m, M m * z ^ m with hGdef
  have hGa : AnalyticAt ℂ G t₀ := chk_analytic hρ hG t₀ (mem_ball_zero_iff.2 ht₀ρ)
  obtain ⟨c, hc⟩ := chartAt_avoid hS p
  refine ⟨c, hc, fun w₀ hw₀ δ δ' hδ hδ' F F' hF hF' hF0 hF'0 => ?_⟩
  have hF0' : F 0 =ᶠ[𝓝 t₀] G := hF0.trans hφ
  have hF'0' : F' 0 =ᶠ[𝓝 t₀] G := hF'0.trans hφ
  obtain ⟨u, hu, hu0, hall⟩ :=
    exists_u hB (differentiable_chartAt p) hc hGa hGB hw₀ δ hδ hF hF0'
  obtain ⟨u', hu', hu0', hall'⟩ :=
    exists_u hB (differentiable_chartAt p) hc hGa hGB hw₀ δ' hδ' hF' hF'0'
  have hdA : AnalyticOnNhd ℂ (fun w => u w - u' w) {w | w.re < c} := fun w hw =>
    (hu w hw).sub (hu' w hw)
  refine ⟨u, u', ?_, hu, hu', hu0.symm, hu0'.symm⟩
  set a : ℂ := p⁻¹ with ha
  obtain ⟨η, hη, hηs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (eventually_wc a c)
  have hη0 : (0 : ℝ) < η := hη
  set t₁ : ℝ := η / 2 with ht₁def
  have ht₁ : 0 < t₁ := by positivity
  have hcur : ∀ x : ℝ, 0 < x → x ≤ t₁ → ‖a‖ * x < 1 / 2 ∧ (wc a x).re < c := fun x hx hx' =>
    hηs ⟨hx, by linarith⟩
  set ℓ : ℂ → ℂ := fun t => Complex.log (t - p) with hℓ
  have hpt_eq : ∀ x : ℝ, 0 < x → ‖a‖ * x < 1 / 2 →
      chartAt p (wc a x) - p = (x : ℂ) / (1 - a * x) := by
    intro x hx h; simp only [ThmE.Analytic.chartAt, add_sub_cancel_left]; exact wc_exp hx h
  have hℓw : ∀ x : ℝ, 0 < x → ‖a‖ * x < 1 / 2 → ℓ (chartAt p (wc a x)) = wc a x := by
    intro x hx h; simp only [hℓ]; rw [hpt_eq x hx h]; rfl
  have hℓA : ∀ x : ℝ, 0 < x → ‖a‖ * x < 1 / 2 → AnalyticAt ℂ ℓ (chartAt p (wc a x)) := by
    intro x hx h
    have hs : chartAt p (wc a x) - p ∈ slitPlane := by
      rw [hpt_eq x hx h]; exact wc_mem_slit h hx
    exact (analyticAt_id.sub analyticAt_const).clog hs
  have hℓe : ∀ x : ℝ, 0 < x → ‖a‖ * x < 1 / 2 →
      ∀ᶠ t in 𝓝 (chartAt p (wc a x)), chartAt p (ℓ t) = t := by
    intro x hx h
    have hne : chartAt p (wc a x) ≠ p := by
      intro he
      have := hpt_eq x hx h
      rw [he, sub_self] at this
      exact div_ne_zero (Complex.ofReal_ne_zero.2 hx.ne') (one_sub_ne h hx.le) this.symm
    filter_upwards [continuousAt_id.eventually_ne hne] with t ht
    have ht' : t ≠ p := ht
    simp only [hℓ, ThmE.Analytic.chartAt]
    rw [Complex.exp_log (sub_ne_zero.2 ht')]; ring
  obtain ⟨h1a, h1c⟩ := hcur t₁ ht₁ le_rfl
  obtain ⟨γ, hγS, F₁, hF₁, hF₁0, hF₁1⟩ := branch_along hB (differentiable_chartAt p) hc hGa hGB
    hw₀ δ hδ hF hF0' hall h1c (hℓA t₁ ht₁ h1a).continuousAt (hℓw t₁ ht₁ h1a) (hℓe t₁ ht₁ h1a)
  obtain ⟨γ', hγ'S, F₂, hF₂, hF₂0, hF₂1⟩ := branch_along hB (differentiable_chartAt p) hc hGa
    hGB hw₀ δ' hδ' hF' hF'0' hall' h1c (hℓA t₁ ht₁ h1a).continuousAt (hℓw t₁ ht₁ h1a)
    (hℓe t₁ ht₁ h1a)
  have huc : ∀ {v : ℂ → ℂ}, AnalyticOnNhd ℂ v {w | w.re < c} → ∀ x : ℝ, 0 < x → x ≤ t₁ →
      AnalyticAt ℂ (fun t => v (ℓ t)) (chartAt p (wc a x)) := by
    intro v hv x hx hx'
    obtain ⟨h1, h2⟩ := hcur x hx hx'
    have : AnalyticAt ℂ v (ℓ (chartAt p (wc a x))) := by rw [hℓw x hx h1]; exact hv _ h2
    exact this.comp (hℓA x hx h1)
  have hcontU : ContinuousOn (fun r : ℝ => u (wc a r) - u' (wc a r)) (Ioo 0 t₁) := by
    intro x hx
    obtain ⟨h1, h2⟩ := hcur x hx.1 hx.2.le
    exact ((hdA _ h2).continuousAt.comp (continuousAt_wc hx.1 h1)).continuousWithinAt
  have hpoint : ∀ x : ℝ, 0 < x → ‖a‖ * x < 1 / 2 →
      chartAt p (wc a x) = p + (x : ℂ) / (1 - a * x) := fun x hx h =>
    (eq_add_of_sub_eq' (hpt_eq x hx h))
  have hevr : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ r < t₁ := Ioo_mem_nhdsGT ht₁
  by_cases hp0 : p = 0
  · have ha0 : a = 0 := by rw [ha, hp0, inv_zero]
    have hpt1 : ∀ x : ℝ, 0 < x → x ≤ t₁ → chartAt p (wc a x) = 1 * (x : ℂ) := by
      intro x hx hx'
      rw [hpoint x hx (hcur x hx hx').1, hp0, ha0]; simp
    have hVar : VarOfRay M 1 (fun r => u (wc a r) - u' (wc a r)) := by
      refine ⟨G, ρ, t₀, t₁, γ, γ', F₁, F₂, fun t => u (ℓ t), fun t => u' (ℓ t), hG, ht₀ρ, ht₁,
        γ.continuous, γ'.continuous, γ.source, γ'.source, by rw [γ.target, hpt1 t₁ ht₁ le_rfl],
        by rw [γ'.target, hpt1 t₁ ht₁ le_rfl], hF₁, hF₂, hF₁0, hF₂0, fun x hx hx' => ?_, ?_, ?_, ?_⟩
      · rw [← hpt1 x hx hx']; exact ⟨huc hu x hx hx', huc hu' x hx hx'⟩
      · rw [← hpt1 t₁ ht₁ le_rfl]; exact hF₁1.symm
      · rw [← hpt1 t₁ ht₁ le_rfl]; exact hF₂1.symm
      · filter_upwards [hevr] with r hr
        rw [← hpt1 r hr.1 hr.2.le, hℓw r hr.1 (hcur r hr.1 hr.2.le).1]
    have hI := varInclusion_ray hM (qbar_of_alg isAlgebraic_one) one_ne_zero hVar
    exact locDeg_from_InTwoPiI hdA a 1 0 ht₁ hI hcontU (Eventually.of_forall fun r => by ring)
  · have ha0 : a ≠ 0 := inv_ne_zero hp0
    set ξ : ℂ := -(a ^ 2) with hξ
    have hξ0 : ξ ≠ 0 := neg_ne_zero.2 (pow_ne_zero 2 ha0)
    have hsne : ∀ x : ℝ, 0 < x → ‖a‖ * x < 1 / 2 → a + ξ * x ≠ 0 := by
      intro x hx h
      have : a + ξ * x = a * (1 - a * x) := by rw [hξ]; ring
      rw [this]; exact mul_ne_zero ha0 (one_sub_ne h hx.le)
    have hpt1 : ∀ x : ℝ, 0 < x → x ≤ t₁ → chartAt p (wc a x) = (a + ξ * x)⁻¹ := by
      intro x hx hx'
      have h := (hcur x hx hx').1
      rw [hpoint x hx h]
      have h1 := one_sub_ne h hx.le
      have hp : p = a⁻¹ := by rw [ha, inv_inv]
      have key : (a + ξ * x) * (p + x / (1 - a * x)) = 1 := by
        have e1 : (a + ξ * x) * (p + x / (1 - a * x)) =
            (1 - a * x) * (a * p) + a * x * ((1 - a * x) * (1 - a * x)⁻¹) := by
          rw [hξ, div_eq_mul_inv]; ring
        rw [e1, mul_inv_cancel₀ h1, hp, mul_inv_cancel₀ ha0]; ring
      exact eq_inv_of_mul_eq_one_right key
    have hat : ‖a * t₀‖ < 1 := by
      have hpn : 0 < ‖p‖ := norm_pos_iff.2 hp0
      rw [norm_mul, ha, norm_inv, inv_mul_lt_iff₀ hpn, mul_one]
      exact hpt hp0
    have hγa : ∀ {γ : Path t₀ (chartAt p (wc a t₁))}, (∀ τ, γ τ ∉ S) → ∀ τ, a * γ τ ≠ 1 := by
      intro γ hγS τ hτ
      apply hγS τ
      have : γ τ = a⁻¹ := eq_inv_of_mul_eq_one_right hτ
      rw [this, ha, inv_inv]
      exact hp
    have hVar : VarOfAffD M a ξ
        (fun r => (a + ξ * r)⁻¹ * (u (wc a r) - u' (wc a r))) := by
      refine ⟨G, ρ, t₀, t₁, γ, γ', F₁, F₂, fun t => u (ℓ t) - u' (ℓ t), hG, ht₀ρ, hat, ht₁,
        γ.continuous, γ'.continuous, γ.source, γ'.source, by rw [γ.target, hpt1 t₁ ht₁ le_rfl],
        by rw [γ'.target, hpt1 t₁ ht₁ le_rfl], hγa hγS, hγa hγ'S, hF₁, hF₂, hF₁0, hF₂0,
        fun x hx hx' => ⟨hsne x hx (hcur x hx hx').1, ?_⟩, ?_, ?_⟩
      · rw [← hpt1 x hx hx']; exact (huc hu x hx hx').sub (huc hu' x hx hx')
      · rw [← hpt1 t₁ ht₁ le_rfl]
        filter_upwards [hF₁1, hF₂1] with t h1 h2
        rw [h1, h2]
      · filter_upwards [hevr] with r hr
        rw [← hpt1 r hr.1 hr.2.le, hℓw r hr.1 (hcur r hr.1 hr.2.le).1]
    have haq : a ∈ KZ.Qbar := qbar_of_alg hpa.inv
    have hξq : ξ ∈ KZ.Qbar := by
      rw [hξ]; exact neg_mem (pow_mem haq 2)
    have hI := varInclusion_affD hM haq hξq hξ0 hVar
    have hβc : ContinuousOn (fun r : ℝ => (a + ξ * r)⁻¹ * (u (wc a r) - u' (wc a r)))
        (Ioo 0 t₁) := by
      intro x hx
      have h := (hcur x hx.1 hx.2.le).1
      refine ContinuousWithinAt.mul ?_ (hcontU x hx)
      exact ((continuousAt_const.add (continuousAt_const.mul
        Complex.continuous_ofReal.continuousAt)).inv₀ (hsne x hx.1 h)).continuousWithinAt
    refine locDeg_from_InTwoPiI hdA a a ξ ht₁ hI hβc ?_
    filter_upwards [hevr] with r hr
    rw [← mul_assoc, mul_inv_cancel₀ (hsne r hr.1 (hcur r hr.1 hr.2.le).1), one_mul]

/-- **Corollary mono at infinity, for `W`.** -/
theorem diffAtDeg_chartInf (hM : HasPres (q + 1) M) (hS : S.Finite) (hB : BranchSys Sᶜ B)
    (hρ : 0 < ρ) (hG : ∀ t : ℂ, ‖t‖ < ρ → HasSum (fun m => M m * t ^ m) (∑' m, M m * t ^ m))
    (ht₀ρ : ‖t₀‖ < ρ) (hGB : B t₀ (fun z => ∑' m, M m * z ^ m))
    (φ : O S t₀) (hφ : rep φ =ᶠ[𝓝 t₀] fun z => ∑' m, M m * z ^ m) :
    DiffAtDeg q φ chartInf := by
  set G : ℂ → ℂ := fun z => ∑' m, M m * z ^ m with hGdef
  have hGa : AnalyticAt ℂ G t₀ := chk_analytic hρ hG t₀ (mem_ball_zero_iff.2 ht₀ρ)
  obtain ⟨c, hc⟩ := chartInf_avoid hS
  refine ⟨c, hc, fun w₀ hw₀ δ δ' hδ hδ' F F' hF hF' hF0 hF'0 => ?_⟩
  have hF0' : F 0 =ᶠ[𝓝 t₀] G := hF0.trans hφ
  have hF'0' : F' 0 =ᶠ[𝓝 t₀] G := hF'0.trans hφ
  obtain ⟨u, hu, hu0, hall⟩ := exists_u hB differentiable_chartInf hc hGa hGB hw₀ δ hδ hF hF0'
  obtain ⟨u', hu', hu0', hall'⟩ :=
    exists_u hB differentiable_chartInf hc hGa hGB hw₀ δ' hδ' hF' hF'0'
  have hdA : AnalyticOnNhd ℂ (fun w => u w - u' w) {w | w.re < c} := fun w hw =>
    (hu w hw).sub (hu' w hw)
  refine ⟨u, u', ?_, hu, hu', hu0.symm, hu0'.symm⟩
  obtain ⟨η, hη, hηs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (eventually_wc 0 c)
  have hη0 : (0 : ℝ) < η := hη
  set t₁ : ℝ := η / 2 with ht₁def
  have ht₁ : 0 < t₁ := by positivity
  have hcur : ∀ x : ℝ, 0 < x → x ≤ t₁ → ‖(0 : ℂ)‖ * x < 1 / 2 ∧ (wc 0 x).re < c :=
    fun x hx hx' => hηs ⟨hx, by linarith⟩
  have h0 : ∀ x : ℝ, ‖(0 : ℂ)‖ * x < 1 / 2 := fun x => by simp
  set ℓ : ℂ → ℂ := fun t => Complex.log t⁻¹ with hℓ
  have hexp : ∀ x : ℝ, 0 < x → cexp (wc 0 x) = x := fun x hx => by
    rw [wc_exp hx (h0 x)]; simp
  have hpt1 : ∀ x : ℝ, 0 < x → chartInf (wc 0 x) = ((0 : ℂ) + 1 * x)⁻¹ := by
    intro x hx; simp only [chartInf]; rw [hexp x hx]; simp
  have hℓw : ∀ x : ℝ, 0 < x → ℓ (chartInf (wc 0 x)) = wc 0 x := by
    intro x hx; simp only [hℓ, chartInf, inv_inv]; rw [wc_exp hx (h0 x)]; rfl
  have hne : ∀ x : ℝ, 0 < x → chartInf (wc 0 x) ≠ 0 := fun x hx => by
    simp only [chartInf]; exact inv_ne_zero (Complex.exp_ne_zero _)
  have hℓA : ∀ x : ℝ, 0 < x → AnalyticAt ℂ ℓ (chartInf (wc 0 x)) := by
    intro x hx
    have hs : (chartInf (wc 0 x))⁻¹ ∈ slitPlane := by
      simp only [chartInf, inv_inv]; rw [wc_exp hx (h0 x)]; exact wc_mem_slit (h0 x) hx
    exact (analyticAt_inv (hne x hx)).clog hs
  have hℓe : ∀ x : ℝ, 0 < x → ∀ᶠ t in 𝓝 (chartInf (wc 0 x)), chartInf (ℓ t) = t := by
    intro x hx
    filter_upwards [continuousAt_id.eventually_ne (hne x hx)] with t ht
    have ht' : t ≠ 0 := ht
    simp only [hℓ, chartInf]
    rw [Complex.exp_log (inv_ne_zero ht'), inv_inv]
  obtain ⟨-, h1c⟩ := hcur t₁ ht₁ le_rfl
  obtain ⟨γ, hγS, F₁, hF₁, hF₁0, hF₁1⟩ := branch_along hB differentiable_chartInf hc hGa hGB
    hw₀ δ hδ hF hF0' hall h1c (hℓA t₁ ht₁).continuousAt (hℓw t₁ ht₁) (hℓe t₁ ht₁)
  obtain ⟨γ', hγ'S, F₂, hF₂, hF₂0, hF₂1⟩ := branch_along hB differentiable_chartInf hc hGa hGB
    hw₀ δ' hδ' hF' hF'0' hall' h1c (hℓA t₁ ht₁).continuousAt (hℓw t₁ ht₁) (hℓe t₁ ht₁)
  have huc : ∀ {v : ℂ → ℂ}, AnalyticOnNhd ℂ v {w | w.re < c} → ∀ x : ℝ, 0 < x → x ≤ t₁ →
      AnalyticAt ℂ (fun t => v (ℓ t)) (chartInf (wc 0 x)) := by
    intro v hv x hx hx'
    have : AnalyticAt ℂ v (ℓ (chartInf (wc 0 x))) := by
      rw [hℓw x hx]; exact hv _ (hcur x hx hx').2
    exact this.comp (hℓA x hx)
  have hcontU : ContinuousOn (fun r : ℝ => u (wc 0 r) - u' (wc 0 r)) (Ioo 0 t₁) := by
    intro x hx
    exact ((hdA _ (hcur x hx.1 hx.2.le).2).continuousAt.comp
      (continuousAt_wc hx.1 (h0 x))).continuousWithinAt
  have hevr : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ r < t₁ := Ioo_mem_nhdsGT ht₁
  have hsne : ∀ x : ℝ, 0 < x → (0 : ℂ) + 1 * x ≠ 0 := fun x hx => by
    simpa using Complex.ofReal_ne_zero.2 hx.ne'
  have hVar : VarOfAffD M 0 1
      (fun r => ((0 : ℂ) + 1 * r)⁻¹ * (u (wc 0 r) - u' (wc 0 r))) := by
    refine ⟨G, ρ, t₀, t₁, γ, γ', F₁, F₂, fun t => u (ℓ t) - u' (ℓ t), hG, ht₀ρ, by simp, ht₁,
      γ.continuous, γ'.continuous, γ.source, γ'.source, by rw [γ.target, hpt1 t₁ ht₁],
      by rw [γ'.target, hpt1 t₁ ht₁], fun τ => by simp, fun τ => by simp, hF₁, hF₂, hF₁0, hF₂0,
      fun x hx hx' => ⟨hsne x hx, ?_⟩, ?_, ?_⟩
    · rw [← hpt1 x hx]; exact (huc hu x hx hx').sub (huc hu' x hx hx')
    · rw [← hpt1 t₁ ht₁]
      filter_upwards [hF₁1, hF₂1] with t h1 h2
      rw [h1, h2]
    · filter_upwards [hevr] with r hr
      rw [← hpt1 r hr.1, hℓw r hr.1]
  have hI := varInclusion_affD hM (qbar_of_alg isAlgebraic_zero) (qbar_of_alg isAlgebraic_one)
    one_ne_zero hVar
  have hβc : ContinuousOn (fun r : ℝ => ((0 : ℂ) + 1 * r)⁻¹ * (u (wc 0 r) - u' (wc 0 r)))
      (Ioo 0 t₁) := by
    intro x hx
    refine ContinuousWithinAt.mul ?_ (hcontU x hx)
    exact ((continuousAt_const.add (continuousAt_const.mul
      Complex.continuous_ofReal.continuousAt)).inv₀ (hsne x hx.1)).continuousWithinAt
  refine locDeg_from_InTwoPiI hdA 0 0 1 ht₁ hI hβc ?_
  filter_upwards [hevr] with r hr
  rw [← mul_assoc, mul_inv_cancel₀ (hsne r hr.1), one_mul]

end Diff

/-! ### Corollary mono -/

/-- **Corollary mono** at a puncture with chart `E` (`chartAt p` or `chartInf`). For any finite
family of branches `u i` of `G`, continued along paths `δ i` to the same point `E w₀`, there is
`e > 0` such that every element `∑ a i • u i` of `V` is killed by `(T^e - 1)^{q+2}` and, when
`∑ a i = 0` (an element of `W`), by `(T^e - 1)^{q+1}`, on the whole half plane `Re w < c`.
Here `q + 1 = n` is the dimension of the presentation. -/
theorem cor_mono {S : Set ℂ} {t₀ : ℂ} {E : ℂ → ℂ} {φ : O S t₀} {q : ℕ}
    (hN : NilsAtDeg (q + 1) φ E) (hD : DiffAtDeg q φ E) :
    ∃ c : ℝ, (∀ w : ℂ, w.re < c → E w ∉ S) ∧ ∀ w₀ : ℂ, w₀.re < c →
      ∀ {ι : Type} (s : Finset ι) (δ : ι → Path t₀ (E w₀)), (∀ i t, δ i t ∉ S) →
      ∀ F : ι → I → ℂ → ℂ, (∀ i, IsContinuation (δ i) (F i)) → (∀ i, F i 0 =ᶠ[𝓝 t₀] rep φ) →
      ∃ u : ι → ℂ → ℂ, (∀ i, AnalyticOnNhd ℂ (u i) {w | w.re < c} ∧
        (F i 1 ∘ E) =ᶠ[𝓝 w₀] u i) ∧ ∃ e : ℕ, 0 < e ∧ ∀ a : ι → ℂ,
        (∀ w : ℂ, w.re < c → kSum e (q + 1) (fun z => ∑ i ∈ s, a i * u i z) w = 0) ∧
        (∑ i ∈ s, a i = 0 →
          ∀ w : ℂ, w.re < c → kSum e q (fun z => ∑ i ∈ s, a i * u i z) w = 0) := by
  obtain ⟨c1, hc1, hN'⟩ := hN
  obtain ⟨c2, hc2, hD'⟩ := hD
  refine ⟨min c1 c2, fun w hw => hc1 w (lt_of_lt_of_le hw (min_le_left _ _)), ?_⟩
  intro w₀ hw₀ ι s δ hδ F hF hF0
  have hw1 : w₀.re < c1 := lt_of_lt_of_le hw₀ (min_le_left _ _)
  have hw2 : w₀.re < c2 := lt_of_lt_of_le hw₀ (min_le_right _ _)
  have hsub1 : {w : ℂ | w.re < min c1 c2} ⊆ {w : ℂ | w.re < c1} := fun w (hw : w.re < _) =>
    show w.re < c1 from lt_of_lt_of_le hw (min_le_left _ _)
  have hsub2 : {w : ℂ | w.re < min c1 c2} ⊆ {w : ℂ | w.re < c2} := fun w (hw : w.re < _) =>
    show w.re < c2 from lt_of_lt_of_le hw (min_le_right _ _)
  have hD0 : IsPreconnected {w : ℂ | w.re < min c1 c2} :=
    (convex_halfSpace_re_lt _).isPreconnected
  have hw₀m : w₀ ∈ {w : ℂ | w.re < min c1 c2} := hw₀
  choose u hLu hAu hGu using fun i => hN' w₀ hw1 (δ i) (hδ i) (F i) (hF i) (hF0 i)
  choose eN heN cN hSN using hLu
  have hAu' : ∀ i, AnalyticOnNhd ℂ (u i) {w | w.re < min c1 c2} := fun i => (hAu i).mono hsub1
  rcases s.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · refine ⟨u, fun i => ⟨hAu' i, hGu i⟩, 1, one_pos, fun a => ⟨fun w _ => ?_, fun _ w _ => ?_⟩⟩
    · simp [kSum]
    · simp [kSum]
  choose v v' hLd hAv hAv' hGv hGv' using fun i => hD' w₀ hw2 (δ i) (δ i₀) (hδ i) (hδ i₀) (F i)
    (F i₀) (hF i) (hF i₀) (hF0 i) (hF0 i₀)
  choose eD heD cD hSD using hLd
  set e : ℕ := (∏ i ∈ s, eN i) * ∏ i ∈ s, eD i with he
  have hepos : 0 < e := Nat.mul_pos (Finset.prod_pos fun i _ => heN i)
    (Finset.prod_pos fun i _ => heD i)
  refine ⟨u, fun i => ⟨hAu' i, hGu i⟩, e, hepos, fun a => ⟨?_, fun ha => ?_⟩⟩
  · exact kill_of_family' s (fun i _ => hAu' i) eN cN (fun i _ => hSN i)
      (fun i hi => (Finset.dvd_prod_of_mem eN hi).trans (dvd_mul_right _ _)) a
  · have huv : ∀ i, Set.EqOn (u i) (v i) {w | w.re < min c1 c2} := fun i =>
      (hAu' i).eqOn_of_preconnected_of_eventuallyEq ((hAv i).mono hsub2) hD0 hw₀m
        ((hGu i).symm.trans (hGv i))
    have huv' : ∀ i, Set.EqOn (u i₀) (v' i) {w | w.re < min c1 c2} := fun i =>
      (hAu' i₀).eqOn_of_preconnected_of_eventuallyEq ((hAv' i).mono hsub2) hD0 hw₀m
        ((hGu i₀).symm.trans (hGv' i))
    have hdA : ∀ i ∈ s, AnalyticOnNhd ℂ (fun w => v i w - v' i w) {w | w.re < min c1 c2} :=
      fun i _ w hw => ((hAv i).mono hsub2 w hw).sub ((hAv' i).mono hsub2 w hw)
    have hk := kill_of_family' s hdA eD cD (fun i _ => hSD i)
      (E := e) (fun i hi => (Finset.dvd_prod_of_mem eD hi).trans (dvd_mul_left _ _)) a
    intro w hw
    rw [kSum_congr (c := min c1 c2) (v := fun z => ∑ i ∈ s, a i * (v i z - v' i z)) ?_ hw]
    · exact hk w hw
    · intro z hz
      have h1 : ∑ i ∈ s, a i * u i z = ∑ i ∈ s, a i * (u i z - u i₀ z) := by
        have : ∑ i ∈ s, a i * (u i z - u i₀ z) =
            ∑ i ∈ s, a i * u i z - (∑ i ∈ s, a i) * u i₀ z := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
        rw [this, ha, zero_mul, sub_zero]
      rw [h1]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [huv i hz, huv' i hz]

/-- **Corollary mono for a presentation.** For a presentation of dimension at most `n = q + 1`
there are a finite set `S` of algebraic numbers containing `0` and `ρ₀ > 0` such that for every
base point `0 < |t₀| < ρ₀`, at every `p ∈ S` and at `∞`, branches of `G` satisfy the degree
bound `n` and differences of branches the bound `n - 1`; so `cor_mono` applies at each
puncture. -/
theorem mono_pres {q : ℕ} {M : ℕ → ℂ} (hM : HasPres (q + 1) M) :
    ∃ (S : Set ℂ) (hS : S.Finite) (ρ₀ : ℝ), (0 : ℂ) ∈ S ∧ (∀ p ∈ S, IsAlgebraic ℚ p) ∧
      0 < ρ₀ ∧ ∀ t₀ : ℂ, t₀ ≠ 0 → ‖t₀‖ < ρ₀ → t₀ ∉ S ∧
        ∀ φ : O S t₀, rep φ =ᶠ[𝓝 t₀] (fun z => ∑' m, M m * z ^ m) →
          (∀ p ∈ S, NilsAtDeg (q + 1) φ (chartAt p) ∧ DiffAtDeg q φ (chartAt p)) ∧
          NilsAtDeg (q + 1) φ chartInf ∧ DiffAtDeg q φ chartInf := by
  obtain ⟨S, B, hS, h0S, hSa, hB, hseed⟩ := pres_branch hM
  obtain ⟨ρ, hρ, hG⟩ := pres_hasSum hM
  obtain ⟨ε, hε, hεs⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hseed)
  have hcl : IsClosed (S \ {0}) := (hS.subset Set.sdiff_subset).isClosed
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl 0 (by simp)
  have hfar : ∀ p ∈ S, p ≠ 0 → r ≤ ‖p‖ := by
    intro p hp hp0
    by_contra hlt
    push Not at hlt
    exact hball (by simpa [mem_ball, dist_zero_right] using hlt) ⟨hp, hp0⟩
  refine ⟨S, hS, min (min ρ ε) r, h0S, hSa, lt_min (lt_min hρ hε) hr, ?_⟩
  intro t₀ ht₀ ht₀ρ
  have h1 : ‖t₀‖ < ρ := lt_of_lt_of_le ht₀ρ ((min_le_left _ _).trans (min_le_left _ _))
  have h2 : ‖t₀‖ < ε := lt_of_lt_of_le ht₀ρ ((min_le_left _ _).trans (min_le_right _ _))
  have h3 : ‖t₀‖ < r := lt_of_lt_of_le ht₀ρ (min_le_right _ _)
  have hnS : t₀ ∉ S := fun h => absurd (hfar t₀ h ht₀) (not_le.2 h3)
  refine ⟨hnS, fun φ hφ => ?_⟩
  have hGB : B t₀ (fun z => ∑' m, M m * z ^ m) := hεs (by simpa [dist_zero_right] using h2) ht₀
  have hG' : ∀ t : ℂ, ‖t‖ < ρ → HasSum (fun m => M m * t ^ m) (∑' m, M m * t ^ m) := hG
  have hpt : ∀ p ∈ S, p ≠ 0 → ‖t₀‖ < ‖p‖ := fun p hp hp0 =>
    lt_of_lt_of_le h3 (hfar p hp hp0)
  exact ⟨fun p hp => ⟨nilsAtDeg_chartAt hM hS hB hρ hG' h1 hGB hp (hSa p hp) (hpt p hp) φ hφ,
      diffAtDeg_chartAt hM hS hB hρ hG' h1 hGB hp (hSa p hp) (hpt p hp) φ hφ⟩,
    nilsAtDeg_chartInf hM hS hB hρ hG' h1 hGB φ hφ,
    diffAtDeg_chartInf hM hS hB hρ hG' h1 hGB φ hφ⟩

/-- **Corollary mono at `p = 0` with the straight path**: `G` continued inside the disc is a
branch at `t = e^{w₀}`, it is single valued, and `V = ℂ G + W`; so `(T^e - 1)^n V = 0`. Here
`q + 1 = n`, `G` is analytic on the disc of radius `ρ` and `S \ {0}` lies outside the disc of
radius `R`. -/
theorem cor_mono_zero {S : Set ℂ} {t₀ : ℂ} {φ : O S t₀} {q : ℕ} {G : ℂ → ℂ} {ρ R : ℝ}
    (hD : DiffAtDeg q φ (chartAt 0)) (hGa : AnalyticOnNhd ℂ G (ball 0 ρ))
    (hφ : rep φ =ᶠ[𝓝 t₀] G) (hR : ∀ p ∈ S, p ≠ 0 → R ≤ ‖p‖) (ht₀ : t₀ ≠ 0)
    (ht₀ρ : ‖t₀‖ < ρ) (ht₀R : ‖t₀‖ < R) :
    ∃ c : ℝ, ∀ w₀ : ℂ, w₀.re < c →
      (∃ δ₀ : Path t₀ (chartAt 0 w₀), (∀ t, δ₀ t ∉ S) ∧ IsContinuation δ₀ (fun _ => G)) ∧
      ∀ {ι : Type} (s : Finset ι) (δ : ι → Path t₀ (chartAt 0 w₀)), (∀ i t, δ i t ∉ S) →
      ∀ F : ι → I → ℂ → ℂ, (∀ i, IsContinuation (δ i) (F i)) → (∀ i, F i 0 =ᶠ[𝓝 t₀] rep φ) →
      ∃ u : ι → ℂ → ℂ, (∀ i, AnalyticOnNhd ℂ (u i) {w | w.re < c} ∧
        (F i 1 ∘ chartAt 0) =ᶠ[𝓝 w₀] u i) ∧ ∃ e : ℕ, 0 < e ∧ ∀ a : ι → ℂ,
        ∀ w : ℂ, w.re < c → kSum e q (fun z => ∑ i ∈ s, a i * u i z) w = 0 := by
  obtain ⟨c2, hc2, hD'⟩ := hD
  have ht₀n : 0 < ‖t₀‖ := norm_pos_iff.2 ht₀
  set R' : ℝ := min ρ R with hR'
  have hR'0 : 0 < R' := lt_min (ht₀n.trans ht₀ρ) (ht₀n.trans ht₀R)
  set c : ℝ := min c2 (Real.log R') with hc
  -- the half plane `Re w < log R'` maps into the punctured disc of radius `R'`
  set H : Set ℂ := {w : ℂ | w.re < Real.log R'} with hH
  have hexpH : ∀ z ∈ H, ‖cexp z‖ < R' := by
    intro z hz
    rw [Complex.norm_exp]
    calc Real.exp z.re < Real.exp (Real.log R') := Real.exp_lt_exp.2 hz
      _ = R' := Real.exp_log hR'0
  have hlogt : Complex.log t₀ ∈ H := by
    show (Complex.log t₀).re < Real.log R'
    rw [Complex.log_re]
    exact Real.log_lt_log ht₀n (lt_min ht₀ρ ht₀R)
  have hnotS : ∀ z ∈ H, cexp z ∉ S := by
    intro z hz hzS
    have h1 := hR _ hzS (Complex.exp_ne_zero z)
    have h2 := hexpH z hz
    have h3 : R' ≤ R := min_le_right _ _
    linarith
  have hGexp : ∀ z ∈ H, AnalyticAt ℂ G (cexp z) := fun z hz =>
    hGa _ (mem_ball_zero_iff.2 (lt_of_lt_of_le (hexpH z hz) (min_le_left _ _)))
  have hsubH : {w : ℂ | w.re < c} ⊆ H := fun w (hw : w.re < c) =>
    show w.re < Real.log R' from lt_of_lt_of_le hw (min_le_right _ _)
  have hsub2 : {w : ℂ | w.re < c} ⊆ {w : ℂ | w.re < c2} := fun w (hw : w.re < c) =>
    show w.re < c2 from lt_of_lt_of_le hw (min_le_left _ _)
  refine ⟨c, fun w₀ hw₀ => ?_⟩
  have hw₀H : w₀ ∈ H := hsubH hw₀
  have hw₀2 : w₀.re < c2 := hsub2 hw₀
  -- the path `exp` of a segment
  have hend : cexp w₀ = chartAt 0 w₀ := by simp [ThmE.Analytic.chartAt]
  set δ₀ : Path t₀ (chartAt 0 w₀) :=
    (((seg (Complex.log t₀) w₀).map Complex.continuous_exp).cast
      (Complex.exp_log ht₀).symm rfl).cast rfl hend.symm with hδ₀
  have hδ₀H : ∀ t, ∃ z ∈ H, δ₀ t = cexp z := fun t =>
    ⟨seg (Complex.log t₀) w₀ t, seg_mem (convex_halfSpace_re_lt _) hlogt hw₀H t, rfl⟩
  have hδ₀S : ∀ t, δ₀ t ∉ S := fun t => by
    obtain ⟨z, hz, hzt⟩ := hδ₀H t; rw [hzt]; exact hnotS z hz
  have hδ₀G : IsContinuation δ₀ (fun _ => G) := Monodromy.isContinuation_const fun t => by
    obtain ⟨z, hz, hzt⟩ := hδ₀H t; rw [hzt]; exact hGexp z hz
  refine ⟨⟨δ₀, hδ₀S, hδ₀G⟩, ?_⟩
  intro ι s δ hδ F hF hF0
  have hG0 : (fun _ : I => G) 0 =ᶠ[𝓝 t₀] rep φ := hφ.symm
  choose v v' hLd hAv hAv' hGv hGv' using fun i => hD' w₀ hw₀2 (δ i) δ₀ (hδ i) hδ₀S (F i)
    (fun _ => G) (hF i) hδ₀G (hF0 i) hG0
  choose eD heD cD hSD using hLd
  set e : ℕ := ∏ i ∈ s, eD i with he
  have hepos : 0 < e := Finset.prod_pos fun i _ => heD i
  have hD0 : IsPreconnected {w : ℂ | w.re < c} := (convex_halfSpace_re_lt _).isPreconnected
  set g : ℂ → ℂ := fun w => G (chartAt 0 w) with hg
  have hgA : AnalyticOnNhd ℂ g {w | w.re < c} := by
    intro w hw
    have : AnalyticAt ℂ G (chartAt 0 w) := by
      simpa [ThmE.Analytic.chartAt] using hGexp w (hsubH hw)
    exact this.comp ((differentiable_chartAt 0).analyticAt w)
  have hv'g : ∀ i, Set.EqOn (v' i) g {w | w.re < c} := fun i =>
    ((hAv' i).mono hsub2).eqOn_of_preconnected_of_eventuallyEq hgA hD0 hw₀ (hGv' i).symm
  have hgper : ∀ w, g (w + 2 * (Real.pi : ℂ) * Complex.I) = g w := fun w => by
    simp only [hg, ThmE.Analytic.chartAt, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  refine ⟨v, fun i => ⟨(hAv i).mono hsub2, hGv i⟩, e, hepos, fun a w hw => ?_⟩
  have hdA : ∀ i ∈ s, AnalyticOnNhd ℂ (fun w => v i w - v' i w) {w | w.re < c} :=
    fun i _ w hw => ((hAv i).mono hsub2 w hw).sub ((hAv' i).mono hsub2 w hw)
  have hk := kill_of_family' s hdA eD cD (fun i _ => hSD i)
    (E := e) (fun i hi => Finset.dvd_prod_of_mem eD hi) a w hw
  have hkg : kSum e q g w = 0 := ((shiftPoly_periodic hgper e c).mono_d (Nat.zero_le q)).kill hw
  rw [kSum_congr (c := c) (v := fun z => (∑ i ∈ s, a i * (v i z - v' i z)) +
    (∑ i ∈ s, a i) * g z) ?_ hw, kSum_add, kSum_const_mul, hk, hkg, mul_zero, add_zero]
  intro z hz
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hv'g i hz]; ring

end SemialgMoments.MG
