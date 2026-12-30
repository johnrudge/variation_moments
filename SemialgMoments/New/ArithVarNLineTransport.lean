module

public import SemialgMoments.New.ArithVarNLine
public import SemialgMoments.New.ArithVarParam
public import SemialgMoments.New.ArithVarTwoConfig
public import SemialgMoments.New.ArithVarBranches

/-!
# The line datum satisfies the transport hypothesis

For `lineDatum` (`q = 0`, `Y = ℂ`, `U = z`, `b = 1`) a fibre family consists of points
`Ψ_j(s) = s`, so the fibre period is locally the constant `Σ_j n_j ∈ ℤ` and every `Afib` germ is
`2πi k` near its base point.  Hence a function analytic along `(0, x₁]` which near `x₁` equals
`Σ_j z⁻¹ a_j(z⁻¹)` is `2πi k / r` on `(0, x₁]`, which lies in `2πi ℐ_0`.

* `line_fibPer`, `line_afib`: the fibre periods of the line datum are locally integer constants.
* `transportHyp_line_fam`: the body of `TransportHyp 1` for `J` copies of the line datum.
* `transportHyp_line`, `transportHyp_line'`: the case `J = 1`.
-/

@[expose] public section
noncomputable section

open Filter Topology Metric Set MeasureTheory Problem26 OAI.NumberTheory.Transcendence

namespace SemialgMoments.ArithVar.VarN
open CubeDatum

theorem cube_zero_eq_univ : cube 0 = (univ : Set (Fin 0 → ℝ)) :=
  eq_univ_of_forall fun x => by
    rw [Subsingleton.elim x 0]; exact ⟨le_rfl, zero_le_one⟩

theorem setIntegral_cube_zero (f : (Fin 0 → ℝ) → ℂ) : ∫ x in cube 0, f x = f 0 := by
  rw [cube_zero_eq_univ, Measure.restrict_univ, par_integral_fin_zero]
  exact congrArg f (Subsingleton.elim _ _)

theorem line_fibPer {s₀ : ℂ} (Φ : lineDatum.FibFam s₀) :
    lineDatum.fibPer Φ =ᶠ[𝓝 s₀] fun _ => ((∑ j, Φ.coef j : ℤ) : ℂ) := by
  have hx : ∀ x : Fin lineDatum.q → ℝ, x ∈ cube lineDatum.q := fun x => by
    change x ∈ cube 0
    rw [cube_zero_eq_univ]; trivial
  filter_upwards [Φ.mem.eventually_nhds] with s hs
  have hd : ∀ j x, lineDatum.fibDens (Φ.Ψ j) s x = 1 := by
    intro j x
    have he : (fun s' : ℂ => lineDatum.z (Φ.Ψ j s' x) 0) =ᶠ[𝓝 s] fun s' => s' := by
      filter_upwards [hs] with s' hs'
      have key : ∀ y : Fin 1 → ℂ,
          MvPolynomial.eval y (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℂ) = y 0 :=
        fun _ => MvPolynomial.eval_X _
      exact (key (Φ.Ψ j s' x)).symm.trans (hs' j x (hx x)).2
    have hdet : ∀ M : Matrix (Fin (lineDatum.q + 1)) (Fin (lineDatum.q + 1)) ℂ, M.det = M 0 0 :=
      fun M => Matrix.det_fin_one M
    rw [CubeDatum.fibDens, hdet]
    simp only [Matrix.of_apply, Fin.cases_zero]
    rw [he.fderiv_eq, fderiv_fun_id]
    simp only [ContinuousLinearMap.id_apply, mul_one]
    exact map_one _
  simp only [CubeDatum.fibPer]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : ∫ x in cube lineDatum.q, lineDatum.fibDens (Φ.Ψ j) s x =
      lineDatum.fibDens (Φ.Ψ j) s 0 := setIntegral_cube_zero _
  rw [h1, hd, mul_one]

theorem line_afib {s₀ : ℂ} {a : ℂ → ℂ} (ha : lineDatum.Afib s₀ a) :
    ∃ K : ℤ, a =ᶠ[𝓝 s₀] fun _ => 2 * Real.pi * Complex.I * (K : ℂ) := by
  obtain ⟨Φ, hΦ⟩ := ha
  refine ⟨∑ j, Φ.coef j, ?_⟩
  filter_upwards [hΦ, line_fibPer Φ] with s h1 h2
  rw [h1, h2]

theorem inI_zero_zsmul_inv (K : ℤ) : InI 0 (fun r : ℝ => (K : ℂ) * ((r : ℂ))⁻¹) := by
  have h : InI 0 (fun r : ℝ => ((r : ℂ))⁻¹) := by
    rw [inI_zero_iff]
    exact ⟨_, by sadef, Eventually.of_forall fun _ => rfl⟩
  exact h.zsmul K

theorem transportHyp_line_fam (J : ℕ) :
    ∃ E : Set ℂ, E.Finite ∧ ∀ (x₁ : ℝ) (g : ℂ → ℂ) (a : Fin J → ℂ → ℂ), 0 < x₁ →
      ((x₁ : ℂ)⁻¹ ∉ E) → (∀ j, lineDatum.Afib (x₁ : ℂ)⁻¹ (a j)) →
      g =ᶠ[𝓝 (x₁ : ℂ)] (fun z => ∑ j, z⁻¹ * a j z⁻¹) →
      (∀ x : ℝ, 0 < x → x ≤ x₁ → AnalyticAt ℂ g x) → InTwoPiI 1 fun r => g r := by
  refine ⟨∅, finite_empty, fun x₁ g a hx₁ _ ha hg hana => ?_⟩
  choose K hK using fun j => line_afib (ha j)
  set c : ℂ := 2 * Real.pi * Complex.I * ((∑ j, K j : ℤ) : ℂ) with hc
  have hx₁0 : (x₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx₁.ne'
  have hall : ∀ᶠ z in 𝓝 (x₁ : ℂ), ∀ j, a j z⁻¹ = 2 * Real.pi * Complex.I * (K j : ℂ) :=
    (tendsto_inv₀ hx₁0).eventually (eventually_all.2 hK)
  have h1 : ∀ᶠ z in 𝓝 (x₁ : ℂ), g z - z⁻¹ * c = 0 := by
    filter_upwards [hg, hall] with z h1 h2
    rw [h1, hc]
    simp only [h2, Int.cast_sum, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_eq_zero fun j _ => by ring
  have hseg := chk_segment (D := fun z => g z - z⁻¹ * c) (fun x hx _ =>
    (hana x hx (by assumption)).sub
      ((analyticAt_inv (Complex.ofReal_ne_zero.2 hx.ne')).mul analyticAt_const)) h1 hx₁
  refine ⟨fun r => ((∑ j, K j : ℤ) : ℂ) * ((r : ℂ))⁻¹, inI_zero_zsmul_inv _,
    chk_germ hx₁ fun x hx hx' => ?_⟩
  have := hseg x hx hx'
  rw [sub_eq_zero] at this
  show g x = _
  rw [this, hc]
  ring

/-- Non-vacuity of `TransportHyp` on the line datum (`J = 1`). -/
theorem transportHyp_line :
    ∃ E : Set ℂ, E.Finite ∧ ∀ (x₁ : ℝ) (g : ℂ → ℂ) (a : Fin 1 → ℂ → ℂ), 0 < x₁ →
      ((x₁ : ℂ)⁻¹ ∉ E) → (∀ j, lineDatum.Afib (x₁ : ℂ)⁻¹ (a j)) →
      g =ᶠ[𝓝 (x₁ : ℂ)] (fun z => ∑ j, z⁻¹ * a j z⁻¹) →
      (∀ x : ℝ, 0 < x → x ≤ x₁ → AnalyticAt ℂ g x) → InTwoPiI 1 fun r => g r :=
  transportHyp_line_fam 1

/-- The same, in the literal shape of the body of `TransportHyp 1`, for `𝔇 = fun _ => lineDatum`. -/
theorem transportHyp_line' :
    ∃ E : Set ℂ, E.Finite ∧ ∀ (x₁ : ℝ) (g : ℂ → ℂ) (a : Fin 1 → ℂ → ℂ), 0 < x₁ →
      ((x₁ : ℂ)⁻¹ ∉ E) → (∀ j, ((fun _ : Fin 1 => lineDatum) j).Afib (x₁ : ℂ)⁻¹ (a j)) →
      g =ᶠ[𝓝 (x₁ : ℂ)] (fun z => ∑ j, z⁻¹ * a j z⁻¹) →
      (∀ x : ℝ, 0 < x → x ≤ x₁ → AnalyticAt ℂ g x) → InTwoPiI 1 fun r => g r :=
  transportHyp_line

end SemialgMoments.ArithVar.VarN
