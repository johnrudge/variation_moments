module

public import SemialgMoments.Jump
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# Approximation of `C¹` test functions by smooth ones

`c1_approx`: a compactly supported `C¹` function `X` is the pointwise limit of test functions `Y_j`,
with `∂̄Y_j → ∂̄X`, uniform bounds and supports in a fixed compact set.
-/

open MeasureTheory Metric Set Filter Topology Problem26 Problem26.Thimble
open scoped Convolution

@[expose] public section
noncomputable section

namespace SemialgMoments

theorem c1_approx {X : ℂ → ℂ} (hX : ContDiff ℝ 1 X) (hc : HasCompactSupport X) {V : Set ℂ}
    (hV : IsOpen V) (ht : tsupport X ⊆ V) :
    ∃ (K : Set ℂ) (Y : ℕ → ℂ → ℂ) (C : ℝ), IsCompact K ∧ K ⊆ V ∧
      (∀ j, IsTestFn V (Y j) ∧ tsupport (Y j) ⊆ K) ∧
      (∀ j s, ‖Y j s‖ ≤ C ∧ ‖dbar (Y j) s‖ ≤ C) ∧
      ∀ s, Tendsto (fun j => Y j s) atTop (𝓝 (X s)) ∧
        Tendsto (fun j => dbar (Y j) s) atTop (𝓝 (dbar X s)) := by
  obtain ⟨δ, hδ, hδV⟩ := hc.isCompact.exists_cthickening_subset_open hV ht
  let φ : ℕ → ContDiffBump (0 : ℂ) := fun j =>
    { rIn := δ / (j + 1) / 2, rOut := δ / (j + 1), rIn_pos := by positivity,
      rIn_lt_rOut := half_lt_self (by positivity) }
  have hφ : Tendsto (fun j => (φ j).rOut) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul δ
    rw [mul_zero] at this
    refine this.congr fun j => ?_
    simp only [φ]; ring
  have hφδ : ∀ j, (φ j).rOut ≤ δ := fun j => by
    simp only [φ]
    exact div_le_self hδ.le (by linarith [Nat.cast_nonneg (α := ℝ) j])
  let Y : ℕ → ℂ → ℂ := fun j => (φ j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] X
  have hD : Continuous (fderiv ℝ X) := hX.continuous_fderiv one_ne_zero
  obtain ⟨C₁, hC₁⟩ := hX.continuous.bounded_above_of_compact_support hc
  obtain ⟨C₂, hC₂⟩ := hD.bounded_above_of_compact_support (hc.fderiv ℝ)
  have hb : ∀ {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
      {g : ℂ → E'} {C : ℝ} (_ : Continuous g) (_ : ∀ s, ‖g s‖ ≤ C) (j : ℕ) (s : ℂ),
      ‖((φ j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) s‖ ≤ 3 * C := by
    intro E' _ _ _ g C hg hC j s
    have h1 := (φ j).dist_normed_convolution_le (μ := volume) (x₀ := s) (g := g) (ε := 2 * C)
      hg.aestronglyMeasurable (fun x _ => by
        rw [dist_eq_norm]
        exact (norm_sub_le _ _).trans (by linarith [hC x, hC s]))
    rw [dist_eq_norm] at h1
    have h2 := norm_le_norm_add_norm_sub' (((φ j).normed volume
      ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) s) (g s)
    linarith [hC s]
  have hfd : ∀ j s, fderiv ℝ (Y j) s =
      ((φ j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fderiv ℝ X) s := by
    intro j s
    rw [(hc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
      ((φ j).continuous_normed.locallyIntegrable) hX s).fderiv]
    rfl
  have hts : ∀ j, tsupport (Y j) ⊆ cthickening δ (tsupport X) := by
    intro j
    refine closure_minimal ((support_convolution_subset _).trans ?_) isClosed_cthickening
    rintro _ ⟨a, ha, b, hb, rfl⟩
    rw [(φ j).support_normed_eq, mem_ball_zero_iff] at ha
    refine mem_cthickening_of_dist_le _ b δ _ (subset_tsupport _ hb) ?_
    rw [dist_eq_norm, add_sub_cancel_right]
    exact ha.le.trans (hφδ j)
  have hK : IsCompact (cthickening δ (tsupport X)) := hc.isCompact.cthickening
  refine ⟨_, Y, 3 * C₁ + 3 * C₂, hK, hδV, fun j => ⟨⟨?_, ?_, (hts j).trans hδV⟩, hts j⟩,
    fun j s => ⟨?_, ?_⟩, fun s => ⟨?_, ?_⟩⟩
  · exact (φ j).hasCompactSupport_normed.contDiff_convolution_left _ (φ j).contDiff_normed
      hX.continuous.locallyIntegrable
  · exact hK.of_isClosed_subset (isClosed_tsupport _) (hts j)
  · have := hb hX.continuous hC₁ j s
    have := (norm_nonneg _).trans (hC₂ 0)
    linarith
  · have h1 := hb hD hC₂ j s
    rw [← hfd] at h1
    have h3 := (norm_nonneg _).trans (hC₁ 0)
    have e1 : ‖fderiv ℝ (Y j) s 1‖ ≤ 3 * C₂ := by
      have := (fderiv ℝ (Y j) s).le_opNorm 1
      rw [norm_one, mul_one] at this; linarith
    have e2 : ‖fderiv ℝ (Y j) s Complex.I‖ ≤ 3 * C₂ := by
      have := (fderiv ℝ (Y j) s).le_opNorm Complex.I
      rw [Complex.norm_I, mul_one] at this; linarith
    rw [dbar, norm_div, Complex.norm_ofNat, div_le_iff₀ two_pos]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul]
    linarith
  · exact ContDiffBump.convolution_tendsto_right_of_continuous hφ hX.continuous s
  · have h1 := ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume) hφ hD s
    have h2 : Tendsto (fun j => fderiv ℝ (Y j) s) atTop (𝓝 (fderiv ℝ X s)) :=
      h1.congr fun j => (hfd j s).symm
    have h3 := fun v : ℂ => (ContinuousLinearMap.apply ℝ ℂ v).continuous.continuousAt.tendsto.comp h2
    exact ((h3 1).add ((h3 Complex.I).const_mul Complex.I)).div_const 2

theorem continuous_dbar_c1 {X : ℂ → ℂ} (hX : ContDiff ℝ 1 X) : Continuous (dbar X) := by
  have hD : Continuous (fderiv ℝ X) := hX.continuous_fderiv one_ne_zero
  unfold dbar
  exact ((hD.clm_apply continuous_const).add
    (continuous_const.mul (hD.clm_apply continuous_const))).div_const _

/-- `∂̄ φ(u) = φ'(u) ∂̄u` for real `u` and real `φ`. -/
theorem dbar_comp_real {u : ℂ → ℝ} {φ : ℝ → ℝ} {φ' : ℝ} {s : ℂ} (hu : DifferentiableAt ℝ u s)
    (hφ : HasDerivAt φ φ' (u s)) :
    dbar (fun z => ((φ (u z) : ℝ) : ℂ)) s = φ' * dbar (fun z => ((u z : ℝ) : ℂ)) s := by
  have h1 : HasFDerivAt (fun z => ((u z : ℝ) : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ u s)) s :=
    Complex.ofRealCLM.hasFDerivAt.comp s hu.hasFDerivAt
  have h2 : HasFDerivAt (fun z => ((φ (u z) : ℝ) : ℂ))
      (Complex.ofRealCLM.comp (φ' • fderiv ℝ u s)) s :=
    Complex.ofRealCLM.hasFDerivAt.comp s (hφ.comp_hasFDerivAt s hu.hasFDerivAt)
  simp only [dbar, h1.fderiv, h2.fderiv]
  simp
  ring

end SemialgMoments

end
