module

public import SemialgMoments.New.ArithVarNLine
public import SemialgMoments.New.ArithVarUpper
public import SemialgMoments.New.OneVarPieces

/-!
# The line datum: non-vacuity of `LiftHyp`

For the moments `M m = 1/(m+1) = ∫_0^1 x^m dx` of Lebesgue measure on `[0, 1]` (a presentation of
dimension `1`), the moment series is `t⁻¹ ∫_{σ} ω_{1/t}` for the single cube datum `lineDatum`
(`New/ArithVarNLine.lean`), with zero rational part: `liftHyp_lebesgue`.
-/

@[expose] public section
noncomputable section

open Filter Topology Metric Set MeasureTheory Problem26

namespace SemialgMoments.ArithVar.VarN

open CubeDatum

theorem lineDatum_perDens (s : ℂ) (x : Fin 1 → ℝ) :
    lineDatum.perDens lineDatum.σ s x = 1 / (s - (x 0 : ℂ)) := by
  change MvPolynomial.eval (fun _ => (x 0 : ℂ)) (1 : MvPolynomial (Fin 1) ℂ) /
      (s - MvPolynomial.eval (fun _ => (x 0 : ℂ)) (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℂ)) *
      (Matrix.of fun i j : Fin 1 =>
        fderiv ℝ (fun x' : Fin 1 → ℝ => ((x' 0 : ℝ) : ℂ)) x (Pi.single j 1)).det = _
  have hf : (fun x' : Fin 1 → ℝ => ((x' 0 : ℝ) : ℂ)) =
      Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0) := by
    funext x'; rfl
  rw [hf, ContinuousLinearMap.fderiv, Matrix.det_unique]
  simp

theorem lineDatum_per (s : ℂ) :
    lineDatum.per lineDatum.σc s = ∫ x in (0 : ℝ)..1, 1 / (s - (x : ℂ)) := by
  rw [per, σc, Finsupp.sum_single_index (by simp)]
  simp only [Int.cast_one, one_mul]
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  have hmp := MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
  have := hmp.setIntegral_preimage_emb (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding
    (fun y : ℝ => 1 / (s - (y : ℂ))) (Icc 0 1)
  have hpre : (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Icc 0 1 = cube (lineDatum.q + 1) := by
    ext x
    show _ ↔ x ∈ (Icc 0 1 : Set (Fin 1 → ℝ))
    simp only [mem_preimage, mem_Icc, Pi.le_def, Fin.forall_fin_one]
    rfl
  rw [hpre] at this
  rw [← this]
  congr 1
  funext x
  exact lineDatum_perDens s x

theorem lineDatum_hasSum {t : ℂ} (ht : ‖t‖ < 1) (ht0 : t ≠ 0) :
    HasSum (fun m : ℕ => ((m : ℂ) + 1)⁻¹ * t ^ m) (t⁻¹ * lineDatum.per lineDatum.σc t⁻¹) := by
  have h := OneVar.hasSum_momGen (φ := fun z : ℂ => z) (ρ := fun _ => 1) (a := 0) (b := 1)
    zero_le_one Complex.continuous_ofReal.continuousOn continuousOn_const (B := 1)
    (fun x hx => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx.1]; exact hx.2)
    (t := t) (by simpa using ht)
  rw [OneVar.momGen_eq _ _ _ _ ht0] at h
  rw [lineDatum_per]
  convert h using 1
  · funext m
    rw [mul_comm]
    congr 1
    simp only [mul_one]
    rw [show (fun x : ℝ => ((x : ℂ)) ^ m) = fun x : ℝ => ((x ^ m : ℝ) : ℂ) from by
      funext x; push_cast; rfl, intervalIntegral.integral_ofReal, integral_pow]
    push_cast
    field_simp
    simp
  · simp [OneVar.cau, OneVar.pathK]

theorem liftHyp_lebesgue :
    HasPres 1 (fun m : ℕ => ((m : ℂ) + 1)⁻¹) ∧
    ∃ (J : ℕ) (𝔇 : Fin J → CubeDatum) (Pn Pd : Polynomial ℂ), Pd ≠ 0 ∧
      (∀ j, (𝔇 j).q + 1 ≤ 1) ∧
      ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∑' m, (fun m : ℕ => ((m : ℂ) + 1)⁻¹) m * t ^ m =
        Pn.eval t / Pd.eval t + ∑ j, t⁻¹ * (𝔇 j).per (𝔇 j).σc t⁻¹ := by
  refine ⟨?_, 1, fun _ => lineDatum, 0, 1, one_ne_zero, fun _ => le_rfl, ?_⟩
  · have h := hasPres_div_shift_pow (one_mem_saSpan 0) (a := 1) one_pos 1
    simpa [one_div] using h
  · have hball : ball (0 : ℂ) 1 ∈ 𝓝[≠] (0 : ℂ) := mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ one_pos)
    filter_upwards [hball, self_mem_nhdsWithin] with t ht ht0
    rw [mem_ball_zero_iff] at ht
    simp only [Polynomial.eval_zero, Polynomial.eval_one, zero_div, zero_add,
      Finset.univ_unique, Finset.sum_singleton]
    exact (lineDatum_hasSum ht ht0).tsum_eq

end SemialgMoments.ArithVar.VarN
