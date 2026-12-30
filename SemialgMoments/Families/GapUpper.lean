module

public import SemialgMoments.New.Gap
public import SemialgMoments.New.ArithVarRealise
public import SemialgMoments.New.ArithVarParam
public import SemialgMoments.New.MassHypCor

/-!
# Proposition `gap`: the upper bound

`Δ_q(t) = 2πi A (log(1+t))^q` with `A ∈ 𝒮_ℓ` lies in `𝒱_{q+1+ℓ}` (`gap_upper`), hence in every
`𝒱_n` with `n ≥ q + 1 + ℓ` (`InV.mono`).  The proof is the manuscript's: formula (log),
`log(1+r) = ∫_0^1 r/(1 + r v) dv`, puts `A (log(1+r))^q` in `ℐ_{ℓ+q}` with the mass bound
(`InIM.mul_log1p_pow`), the germ extends holomorphically to the slit disc, and the realisation
half of Theorem A (`thmA_superset`) applies.

`gap_lower_uncond` is `gap_lower` with the mass bound `massHyp` discharged.
-/

open Complex Filter Topology Set MeasureTheory OAI.NumberTheory.Transcendence

@[expose] public section
noncomputable section

namespace SemialgMoments.ArithVar

/-- The integrand of `log(1 + r) = ∫_0^1 r/(1 + r v) dv`, cut off to `0 < v < 1`. -/
def parLog1pK (r v : ℝ) : ℝ := if 0 < v ∧ v < 1 then r / (1 + v * r) else 0

theorem par_log1p_integral {r : ℝ} (h0 : 0 < r) :
    IntegrableOn (fun v : ℝ => r / (1 + v * r)) (Ioo 0 1) ∧
      ∫ v in Ioo (0 : ℝ) 1, r / (1 + v * r) = Real.log (1 + r) := by
  have hpos : ∀ v ∈ Icc (0 : ℝ) 1, 0 < 1 + v * r := by
    intro v hv
    nlinarith [hv.1, hv.2]
  have hcont : ContinuousOn (fun v : ℝ => r / (1 + v * r)) (Icc 0 1) :=
    ContinuousOn.div continuousOn_const (by fun_prop) fun v hv => (hpos v hv).ne'
  have hint : IntegrableOn (fun v : ℝ => r / (1 + v * r)) (Icc 0 1) := hcont.integrableOn_Icc
  refine ⟨hint.mono_set Ioo_subset_Icc_self, ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have hd : ∀ v ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun v : ℝ => Real.log (1 + v * r))
      (r / (1 + v * r)) v := by
    intro v hv
    rw [uIcc_of_le zero_le_one] at hv
    have h2 : HasDerivAt (fun v : ℝ => 1 + v * r) r v := by
      simpa using ((hasDerivAt_id v).mul_const r).const_add 1
    exact h2.log (hpos v hv).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
  · simp
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
    exact hint

theorem par_log1p_g {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    Integrable (fun v : ℝ => ((parLog1pK r v : ℝ) : ℂ)) ∧
      ∫ v : ℝ, ((parLog1pK r v : ℝ) : ℂ) = ((Real.log (1 + r) : ℝ) : ℂ) ∧
      r ^ 0 * ∫ v : ℝ, ‖((parLog1pK r v : ℝ) : ℂ)‖ ≤ 1 := by
  obtain ⟨hi, hv⟩ := par_log1p_integral h0
  have he : parLog1pK r = (Ioo (0 : ℝ) 1).indicator (fun v => r / (1 + v * r)) := by
    funext v
    by_cases hv : v ∈ Ioo (0 : ℝ) 1
    · rw [indicator_of_mem hv]
      exact ite_eq_left hv
    · rw [indicator_of_notMem hv]
      exact ite_eq_right hv
  have hI : Integrable (parLog1pK r) := by
    rw [he, integrable_indicator_iff measurableSet_Ioo]
    exact hi
  have hint : ∫ v : ℝ, parLog1pK r v = Real.log (1 + r) := by
    rw [he, integral_indicator measurableSet_Ioo, hv]
  refine ⟨hI.ofReal, ?_, ?_⟩
  · rw [← hint]
    exact integral_ofReal
  · have hn : ∀ v : ℝ, ‖((parLog1pK r v : ℝ) : ℂ)‖ = parLog1pK r v := by
      intro v
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
      unfold parLog1pK
      split_ifs with h
      · exact div_nonneg h0.le (by nlinarith [h.1, h.2])
      · exact le_rfl
    simp only [hn]
    rw [hint, pow_zero, one_mul]
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + r by linarith)
    linarith

theorem InIM.mul_log1p {q : ℕ} {P : ℝ → ℂ} (h : InIM q P) :
    InIM (q + 1) (fun r => ((Real.log (1 + r) : ℝ) : ℂ) * P r) := by
  obtain ⟨K, hK, hM⟩ := h
  have s1 := hK.sa
  have hsa : Geo.SA ∅ (parExt K fun r v => ((parLog1pK r v : ℝ) : ℂ)) := by
    unfold parExt parLog1pK
    sadef
  obtain ⟨h1, h2⟩ := par_ext (g := fun r v => ((parLog1pK r v : ℝ) : ℂ))
    (G := fun r => ((Real.log (1 + r) : ℝ) : ℂ)) hK hM hsa 0 1 1 one_pos
    (fun r h0 h1 => par_log1p_g h0 h1)
  exact ⟨_, h1, h2⟩

theorem InIM.mul_log1p_pow {q : ℕ} {P : ℝ → ℂ} (j : ℕ) (h : InIM q P) :
    InIM (q + j) (fun r => ((Real.log (1 + r) : ℝ) : ℂ) ^ j * P r) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    have := ih.mul_log1p
    refine InIM.congr this (Eventually.of_forall fun r => ?_)
    ring

/-- `𝒱_n ⊆ 𝒱_{n'}` for `n ≤ n'`. -/
theorem InV.mono {n n' : ℕ} {Δ : ℝ → ℂ} (h : InV n Δ) (hn : n ≤ n') : InV n' Δ := by
  obtain ⟨M, ⟨P, hN, hM⟩, hV⟩ := h
  exact ⟨M, ⟨P, fun i => (hN i).trans hn, hM⟩, hV⟩

/-- The germ `Δ_q(t) = 2πi A (log(1+t))^q`. -/
def gapDelta (A : ℂ) (q : ℕ) (t : ℝ) : ℂ :=
  2 * Real.pi * I * (A * ((Real.log (1 + t) : ℝ) : ℂ) ^ q)

/-- **Proposition `gap`, upper bound.**  If `A ∈ 𝒮_ℓ`, then `Δ_q ∈ 𝒱_n` for `n ≥ q + 1 + ℓ`. -/
theorem gap_upper {q ℓ n : ℕ} {A : ℂ} (hA : A ∈ saSpan ℓ) (hn : q + 1 + ℓ ≤ n) :
    InV n (gapDelta A q) := by
  obtain ⟨K, hK, hM⟩ := (inIM_const_of_mem_saSpan hA).mul_log1p_pow q
  have hH : HolExt fun r => ((Real.log (1 + r) : ℝ) : ℂ) ^ q * A := by
    refine ⟨1, fun z => Complex.log (1 + z) ^ q * A, one_pos, fun z _ hz => ?_, fun r hr _ => ?_⟩
    · have hs : 1 + z ∈ slitPlane := by
        refine Or.inl ?_
        have : |z.re| < 1 := (Complex.abs_re_le_norm z).trans_lt hz
        simp only [add_re, one_re]
        linarith [neg_abs_le z.re]
      exact ((analyticAt_const.add analyticAt_id).clog hs).pow q |>.mul analyticAt_const
    · simp only
      rw [show (1 : ℂ) + (r : ℂ) = ((1 + r : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_log (by linarith)]
  have := thmA_superset hK hM hH
  have e : gapDelta A q = fun t : ℝ =>
      2 * Real.pi * I * (((Real.log (1 + t) : ℝ) : ℂ) ^ q * A) := by
    funext t; simp only [gapDelta]; ring
  rw [e]
  exact this.mono (by omega)

/-- **Proposition `gap`, lower bound**, with the mass bound proved. -/
theorem gap_lower_uncond {n q : ℕ} {A c : ℂ} (hA : A ≠ 0) (hn : 1 ≤ n)
    (h : InI (n - 1) (gapGerm A c q)) : q + 1 ≤ n ∧ A ∈ saSpan (n - 1 - q) :=
  gap_lower hA hn (massHyp (n - 1)) h

end SemialgMoments.ArithVar
