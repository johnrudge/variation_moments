module

public import SemialgMoments.New.ArithVarNLerayFaces

/-!
# Periods of a fixed chain are holomorphic off the fibres it meets

`analyticAt_per`: if every cube of a smooth chain `Z` avoids the fibre `F_s` on `[0,1]^p`, then
`s ↦ per Z s = ∫_Z b dz / (s - U)` is complex analytic at `s` (differentiation under the
integral sign, with the bound coming from the positive distance of `s` to the compact set
`U(c([0,1]^p))`).
-/

@[expose] public section
noncomputable section

open Filter Topology Metric Set MeasureTheory

namespace SemialgMoments.ArithVar.VarN

namespace TrivPer

variable (𝔇 : CubeDatum)

/-- The value of `U` along a cube. -/
def uc (c : Cub (𝔇.q + 1) 𝔇.N) (x : Fin (𝔇.q + 1) → ℝ) : ℂ := MvPolynomial.eval (c x) 𝔇.U

/-- The numerator `b · det(dz ∘ dc)` along a cube. -/
def Ac (c : Cub (𝔇.q + 1) 𝔇.N) (x : Fin (𝔇.q + 1) → ℝ) : ℂ :=
  MvPolynomial.eval (c x) 𝔇.b * (LerayFaces.jac 𝔇 c x).det

variable {𝔇}

theorem perDens_eq (c : Cub (𝔇.q + 1) 𝔇.N) (s : ℂ) (x : Fin (𝔇.q + 1) → ℝ) :
    𝔇.perDens c s x = (s - uc 𝔇 c x)⁻¹ * Ac 𝔇 c x := by
  simp only [CubeDatum.perDens, uc, Ac, LerayFaces.jac, div_eq_mul_inv]
  ring

theorem continuous_uc {c : Cub (𝔇.q + 1) 𝔇.N} (hc : ContDiff ℝ (⊤ : ℕ∞) c) :
    Continuous (uc 𝔇 c) :=
  (MvPolynomial.continuous_eval _).comp hc.continuous

theorem continuous_Ac {c : Cub (𝔇.q + 1) 𝔇.N} (hc : ContDiff ℝ (⊤ : ℕ∞) c) :
    Continuous (Ac 𝔇 c) :=
  ((MvPolynomial.continuous_eval _).comp hc.continuous).mul (LerayFaces.continuous_det_jac 𝔇 hc)

theorem cube_nonempty (n : ℕ) : (cube n).Nonempty := ⟨0, le_refl _, zero_le_one⟩

theorem isCompact_cube (n : ℕ) : IsCompact (cube n) := isCompact_Icc

/-- The integral over one cube is complex differentiable at every `s` not in `U(c([0,1]^p))`. -/
theorem differentiableAt_integral {c : Cub (𝔇.q + 1) 𝔇.N} (hc : ContDiff ℝ (⊤ : ℕ∞) c) {s₁ : ℂ}
    (hs₁ : s₁ ∉ uc 𝔇 c '' cube (𝔇.q + 1)) :
    DifferentiableAt ℂ (fun s => ∫ x in cube (𝔇.q + 1), 𝔇.perDens c s x) s₁ := by
  set K := uc 𝔇 c '' cube (𝔇.q + 1) with hK
  have hKc : IsCompact K := (isCompact_cube _).image (continuous_uc hc)
  have hKne : K.Nonempty := (cube_nonempty _).image _
  have hm : 0 < infDist s₁ K := (hKc.isClosed.notMem_iff_infDist_pos hKne).1 hs₁
  set m := infDist s₁ K with hmdef
  have hlow : ∀ s ∈ ball s₁ (m / 2), ∀ x ∈ cube (𝔇.q + 1), m / 2 ≤ ‖s - uc 𝔇 c x‖ := by
    intro s hs x hx
    have h1 : m ≤ dist s₁ (uc 𝔇 c x) := infDist_le_dist_of_mem (mem_image_of_mem _ hx)
    have h2 : dist s s₁ < m / 2 := hs
    have h3 : dist s₁ (uc 𝔇 c x) ≤ dist s s₁ + ‖s - uc 𝔇 c x‖ := by
      rw [← dist_eq_norm, dist_comm s s₁]; exact dist_triangle _ _ _
    linarith
  have hne : ∀ s ∈ ball s₁ (m / 2), ∀ x ∈ cube (𝔇.q + 1), s - uc 𝔇 c x ≠ 0 := by
    intro s hs x hx h0
    have := hlow s hs x hx
    rw [h0, norm_zero] at this
    linarith
  obtain ⟨C, hC⟩ := (isCompact_cube (𝔇.q + 1)).exists_bound_of_continuousOn
    (continuous_Ac (𝔇 := 𝔇) hc).continuousOn
  have hms : MeasurableSet (cube (𝔇.q + 1)) := measurableSet_Icc
  set F' : ℂ → (Fin (𝔇.q + 1) → ℝ) → ℂ := fun s x => -((s - uc 𝔇 c x) ^ 2)⁻¹ * Ac 𝔇 c x
  have hcontOn : ∀ s ∈ ball s₁ (m / 2), ContinuousOn (fun x => 𝔇.perDens c s x) (cube (𝔇.q + 1)) :=
    by
    intro s hs
    simp_rw [perDens_eq]
    refine ContinuousOn.mul ?_ (continuous_Ac hc).continuousOn
    exact (continuousOn_const.sub (continuous_uc hc).continuousOn).inv₀ fun x hx => hne s hs x hx
  have hball : ball s₁ (m / 2) ∈ 𝓝 s₁ := ball_mem_nhds _ (half_pos hm)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (cube (𝔇.q + 1)))
    (F := fun s x => 𝔇.perDens c s x) (F' := F') (x₀ := s₁)
    (bound := fun _ => C / (m / 2) ^ 2) hball
    (Filter.mem_of_superset hball fun s hs => (hcontOn s hs).aestronglyMeasurable hms)
    ((hcontOn s₁ (mem_ball_self (half_pos hm))).integrableOn_compact (isCompact_cube _))
    (by
      refine ContinuousOn.aestronglyMeasurable ?_ hms
      refine ContinuousOn.mul (ContinuousOn.neg ?_) (continuous_Ac hc).continuousOn
      exact ((continuousOn_const.sub (continuous_uc hc).continuousOn).pow 2).inv₀ fun x hx =>
        pow_ne_zero 2 (hne s₁ (mem_ball_self (half_pos hm)) x hx))
    (by
      refine (ae_restrict_iff' hms).2 (Eventually.of_forall fun x hx s hs => ?_)
      have hl := hlow s hs x hx
      have hm2 : 0 < m / 2 := half_pos hm
      simp only [F', norm_mul, norm_neg, norm_inv, norm_pow]
      rw [inv_mul_eq_div]
      have hp : (m / 2) ^ 2 ≤ ‖s - uc 𝔇 c x‖ ^ 2 := pow_le_pow_left₀ hm2.le hl 2
      calc ‖Ac 𝔇 c x‖ / ‖s - uc 𝔇 c x‖ ^ 2 ≤ C / ‖s - uc 𝔇 c x‖ ^ 2 :=
            div_le_div_of_nonneg_right (hC x hx) (by positivity)
        _ ≤ C / (m / 2) ^ 2 := by
            have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC x hx)
            exact div_le_div_of_nonneg_left hC0 (by positivity) hp)
    (by
      rw [integrable_const_iff]
      right
      exact ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_cube _).measure_lt_top⟩)
    (by
      refine (ae_restrict_iff' hms).2 (Eventually.of_forall fun x hx s hs => ?_)
      have h0 := hne s hs x hx
      have hd : HasDerivAt (fun s => s - uc 𝔇 c x) 1 s := (hasDerivAt_id s).sub_const _
      have := (hd.inv h0).mul_const (Ac 𝔇 c x)
      simp_rw [perDens_eq]
      convert this using 1
      simp only [F']
      ring)
  exact key.2.differentiableAt

/-- **Periods are holomorphic** where the chain avoids the fibre. -/
theorem analyticAt_per (Z : Chain (𝔇.q + 1) 𝔇.N) (hZ : ∀ c ∈ Z.support, ContDiff ℝ (⊤ : ℕ∞) c)
    {s : ℂ} (hs : ∀ c ∈ Z.support, ∀ x ∈ cube (𝔇.q + 1), MvPolynomial.eval (c x) 𝔇.U ≠ s) :
    AnalyticAt ℂ (𝔇.per Z) s := by
  have hfun : 𝔇.per Z = fun s => ∑ c ∈ Z.support,
      (Z c : ℂ) * ∫ x in cube (𝔇.q + 1), 𝔇.perDens c s x := funext fun s => LerayCalc.per_eq_sum 𝔇 Z s
  rw [hfun]
  refine Finset.analyticAt_fun_sum _ fun c hc => analyticAt_const.mul ?_
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  have hcl : IsClosed (uc 𝔇 c '' cube (𝔇.q + 1)) :=
    ((isCompact_cube _).image (continuous_uc (hZ c hc))).isClosed
  have hmem : s ∈ (uc 𝔇 c '' cube (𝔇.q + 1))ᶜ := by
    rintro ⟨x, hx, hxs⟩
    exact hs c hc x hx hxs
  filter_upwards [hcl.isOpen_compl.mem_nhds hmem] with s' hs'
  exact differentiableAt_integral (hZ c hc) hs'

end TrivPer

end SemialgMoments.ArithVar.VarN
