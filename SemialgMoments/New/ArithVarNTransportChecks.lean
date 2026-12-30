module

public import SemialgMoments.New.ArithVarNTransportMain
public import SemialgMoments.New.ArithVarCor

/-!
# Checks for the transport inputs

* **Guard** `not_rayFibHypNoAfib_line`: the transport statement without the hypothesis that the
  germ at the start of the ray is a fibre period (`Afib`) is false, already for the line datum:
  `t ↦ -2πi·π/t` is analytic along every ray but not in `2πi ℐ_0` (`π` is transcendental).  So the
  arithmetic content of `RayFibHyp` sits in `Afib` (cycles and forms over `ℚ̄`), as in the paper.
* Non-vacuity is in `ArithVarNTransportMain`: `rayFibHyp_of_q_zero` (all curve data),
  `fibLocSysHyp_line`, `transport_line_of_fib`.
-/

@[expose] public section
noncomputable section

open Filter Topology Set Complex

namespace SemialgMoments.ArithVar.VarN

open CubeDatum

/-- `RayFibHyp` with the premise `Afib` dropped. -/
def RayFibHypNoAfib (𝔇 : CubeDatum) : Prop :=
  ∃ E : Set ℂ, E.Finite ∧ ∀ (x₁ : ℝ) (g : ℂ → ℂ), 0 < x₁ →
    (∀ x : ℝ, 0 < x → x ≤ x₁ → (x : ℂ)⁻¹ ∉ E) →
    (∀ x : ℝ, 0 < x → x ≤ x₁ → AnalyticAt ℂ g x) → InTwoPiI (𝔇.q + 1) fun r => g r

/-- **Guard.** -/
theorem not_rayFibHypNoAfib_line : ¬ RayFibHypNoAfib lineDatum := by
  rintro ⟨E, hE, h⟩
  set Bad : Set ℝ := (fun x : ℝ => ((x : ℂ))⁻¹) ⁻¹' E with hBad
  have hBadf : Bad.Finite :=
    hE.preimage fun x _ y _ hxy => Complex.ofReal_injective (inv_injective hxy)
  obtain ⟨ε, hε, -, hεB⟩ := Incl.exists_Ioo_avoid hBadf one_pos
  have := h (ε / 2) (fun z => -(2 * Real.pi * I * ((Real.pi : ℂ) / z))) (by positivity)
    (fun x hx hx' hxE => hεB x ⟨hx, by linarith⟩ hxE)
    (fun x hx _ => by
      have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx.ne'
      exact (analyticAt_const.mul (analyticAt_const.div analyticAt_id hx0)).neg)
  exact not_inTwoPiI_one_pi this

/-- `RayFibHyp` is not vacuous for the line datum, while its weakening is false. -/
theorem rayFibHyp_line_and_guard : RayFibHyp lineDatum ∧ ¬ RayFibHypNoAfib lineDatum :=
  ⟨rayFibHyp_line, not_rayFibHypNoAfib_line⟩

end SemialgMoments.ArithVar.VarN
