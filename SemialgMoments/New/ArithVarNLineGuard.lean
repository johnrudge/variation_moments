module

public import SemialgMoments.New.ArithVarNLineLift
public import SemialgMoments.New.ArithVarNLineTransport
public import SemialgMoments.New.ArithVarNMain

/-!
# Guard for `LerayHyp`: the boundary condition is needed

For the line datum, the period of the standard cube itself (which is *not* a relative boundary)
is `log(s/(s-1))`, not `2πi` times a fibre period: `not_afib_line_σc`.  So `LerayHyp` would be
false without its hypothesis `Z = ∂e + d`, and the difference system `Afib` is a proper
restriction (for the line datum its germs are the constants `2πi k`, `line_afib`).
-/

@[expose] public section
noncomputable section

open Filter Topology Metric Set

namespace SemialgMoments.ArithVar.VarN

/-- The moment series of the line datum. -/
def lineSer (t : ℂ) : ℂ := ∑' m : ℕ, ((m : ℂ) + 1)⁻¹ * t ^ m

theorem lineSer_hasSum {t : ℂ} (ht : ‖t‖ < 1) :
    HasSum (fun m : ℕ => ((m : ℂ) + 1)⁻¹ * t ^ m) (lineSer t) := by
  refine Summable.hasSum ?_
  refine Summable.of_norm_bounded (g := fun m : ℕ => ‖t‖ ^ m)
    (summable_geometric_of_lt_one (norm_nonneg _) ht) fun m => ?_
  rw [norm_mul, norm_pow]
  have h1 : ‖((m : ℂ) + 1)⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    have : (1 : ℝ) ≤ ‖(m : ℂ) + 1‖ := by
      have : ((m : ℂ) + 1) = ((m + 1 : ℕ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_natCast]; exact_mod_cast Nat.succ_pos m
    exact inv_le_one_of_one_le₀ this
  calc ‖((m : ℂ) + 1)⁻¹‖ * ‖t‖ ^ m ≤ 1 * ‖t‖ ^ m :=
        mul_le_mul_of_nonneg_right h1 (pow_nonneg (norm_nonneg _) _)
    _ = ‖t‖ ^ m := one_mul _

theorem lineSer_zero : lineSer 0 = 1 := by
  unfold lineSer
  rw [tsum_eq_single 0]
  · simp
  · intro m hm; simp [hm]

/-- **Guard**: far out, the period of the standard cube of the line datum is not in `Afib`. -/
theorem not_afib_line_σc {s₀ : ℂ} (hs : 2 < ‖s₀‖) :
    ¬ lineDatum.Afib s₀ (lineDatum.per lineDatum.σc) := by
  intro h
  obtain ⟨K, hK⟩ := line_afib h
  set c : ℂ := 2 * Real.pi * Complex.I * (K : ℂ) with hc
  set t₀ : ℂ := s₀⁻¹ with ht₀
  have hs0 : s₀ ≠ 0 := norm_pos_iff.1 (by linarith)
  have ht00 : t₀ ≠ 0 := inv_ne_zero hs0
  have ht0n : ‖t₀‖ < 1 := by
    rw [ht₀, norm_inv]
    exact inv_lt_one_of_one_lt₀ (by linarith)
  have hGa : AnalyticOnNhd ℂ lineSer (ball 0 1) :=
    chk_analytic one_pos fun t ht => lineSer_hasSum ht
  have hK' : (fun z => lineDatum.per lineDatum.σc z⁻¹) =ᶠ[𝓝 t₀] fun _ => c := by
    have := eventuallyEq_comp_inv ht00 (a := lineDatum.per lineDatum.σc) (a' := fun _ => c)
      (by rw [ht₀, inv_inv]; exact hK)
    exact this
  have hball : ∀ᶠ t in 𝓝 t₀, ‖t‖ < 1 ∧ t ≠ 0 :=
    (continuous_norm.continuousAt.eventually_lt continuousAt_const ht0n).and
      (continuousAt_id.eventually_ne ht00)
  have hloc : ∀ᶠ t in 𝓝 t₀, lineSer t = t⁻¹ * c := by
    filter_upwards [hK', hball] with t h1 h2
    rw [← h1]
    exact (lineSer_hasSum h2.1).unique (lineDatum_hasSum h2.1 h2.2)
  have ht₀b : t₀ ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 ht0n
  -- first `c = 0`
  have h1 : EqOn (fun t => t * lineSer t - c) 0 (ball 0 1) := by
    refine AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (fun t ht => (analyticAt_id.mul (hGa t ht)).sub analyticAt_const)
      (convex_ball _ _).isPreconnected ht₀b ?_
    filter_upwards [hloc, hball] with t h h'
    simp only [Pi.zero_apply]
    rw [h, ← mul_assoc, mul_inv_cancel₀ h'.2, one_mul, sub_self]
  have hc0 : c = 0 := by
    have := h1 (mem_ball_self one_pos)
    simp only [zero_mul, zero_sub, Pi.zero_apply, neg_eq_zero] at this
    exact this
  -- then the series vanishes identically, contradicting `lineSer 0 = 1`
  have h2 : EqOn lineSer 0 (ball 0 1) := by
    refine hGa.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball _ _).isPreconnected
      ht₀b ?_
    filter_upwards [hloc] with t h
    rw [h, hc0, mul_zero]; rfl
  have := h2 (mem_ball_self one_pos)
  rw [lineSer_zero] at this
  exact one_ne_zero this

end SemialgMoments.ArithVar.VarN
