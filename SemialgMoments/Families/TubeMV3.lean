module

public import SemialgMoments.Families.TubeMV2

/-!
# The tube argument, III: where the homotopies go

On the cube points `y ∈ K` with `ρ/2 < |U y - s| < ρ` (in the relevant sector, where the cutoffs
are `1`), the homotopies `K₂, K₁, Qp, Qm` stay in `Y`, preserve `D` and avoid `F_s`; the arcs
`Ap, Am` do the same on `K' ∩ F_s`.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric Complex

namespace SemialgMoments.ArithVar.VarN.TubeOps

open CubeDatum TrivChains LerayCalc

variable {𝔇 : CubeDatum} {s : ℂ}

/-- What a homotopy point must satisfy. -/
def Good (s : ℂ) (z : Fin 𝔇.N → ℂ) (y : Fin 𝔇.N → ℂ) : Prop :=
  z ∈ 𝔇.Y ∧ (y ∈ 𝔇.D → z ∈ 𝔇.D) ∧ MvPolynomial.eval z 𝔇.U ≠ s

namespace TubeSetup

variable (S : TubeSetup 𝔇 s) (C₁ C₂ : Cut)

theorem good_mv {y : Fin 𝔇.N → ℂ} (hyK : y ∈ S.K) (hy : dist (MvPolynomial.eval y 𝔇.U) s < S.ρ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {a : ℂ} (ha : ‖a‖ ≤ S.ρ)
    (hne : (1 - t : ℂ) * (MvPolynomial.eval y 𝔇.U - s) + t * a ≠ 0) : Good s (S.mv a t y) y := by
  obtain ⟨h1, h2, h3⟩ := S.mv_spec hyK hy ht ha
  refine ⟨h1, h2, fun h => hne ?_⟩
  rw [h] at h3
  linear_combination -h3

theorem norm_rexp_le_ρ {w : ℂ} (hw0 : w ≠ 0) (hw : ‖w‖ < S.ρ) {t γ : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖(S.ρs : ℂ) * Complex.exp ((1 - t : ℂ) * Complex.log (w / S.ρs) + γ * I)‖ ≤ S.ρ :=
  (norm_rexp_le S.ρs_pos hw0 ht).trans (max_le hw.le S.ρs_lt.le)

variable {S} in
theorem w_facts {y : Fin 𝔇.N → ℂ} (hy1 : S.ρ / 2 < dist (MvPolynomial.eval y 𝔇.U) s)
    (hy2 : dist (MvPolynomial.eval y 𝔇.U) s < S.ρ) :
    MvPolynomial.eval y 𝔇.U - s ≠ 0 ∧ ‖MvPolynomial.eval y 𝔇.U - s‖ < S.ρ := by
  rw [← Complex.dist_eq]
  refine ⟨fun h => ?_, hy2⟩
  rw [sub_eq_zero] at h
  rw [h, dist_self] at hy1
  linarith [S.hρ]

theorem K₂_good {y : Fin 𝔇.N → ℂ} (hyK : y ∈ S.K)
    (hy1 : S.ρ / 2 < dist (MvPolynomial.eval y 𝔇.U) s) (hy2 : dist (MvPolynomial.eval y 𝔇.U) s < S.ρ)
    (hχ : C₂.χ (MvPolynomial.eval y 𝔇.U - s) = 1) (hw : MvPolynomial.eval y 𝔇.U - s ∈ slitPlane)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : Good s (S.K₂ C₂ t y) y := by
  obtain ⟨hw0, hwρ⟩ := w_facts hy1 hy2
  have hL : S.L₂ C₂ (MvPolynomial.eval y 𝔇.U - s) =
      Complex.log ((MvPolynomial.eval y 𝔇.U - s) / S.ρs) := lhat_of_one hχ
  refine S.good_mv hyK hy2 ht ?_ ?_
  · simp only [h₂, hL]
    have := S.norm_rexp_le_ρ hw0 hwρ (γ := 0) ht
    simpa using this
  · simp only [h₂, hL]
    exact shift_ne_zero S.ρs_pos hw ht

theorem K₁_good {y : Fin 𝔇.N → ℂ} (hyK : y ∈ S.K)
    (hy1 : S.ρ / 2 < dist (MvPolynomial.eval y 𝔇.U) s) (hy2 : dist (MvPolynomial.eval y 𝔇.U) s < S.ρ)
    (hχ : C₁.χ (-(MvPolynomial.eval y 𝔇.U - s)) = 1)
    (hw : -(MvPolynomial.eval y 𝔇.U - s) ∈ slitPlane)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : Good s (S.K₁ C₁ t y) y := by
  obtain ⟨hw0, hwρ⟩ := w_facts hy1 hy2
  have hL : S.L₁ C₁ (MvPolynomial.eval y 𝔇.U - s) =
      Complex.log (-(MvPolynomial.eval y 𝔇.U - s) / S.ρs) := lhat_of_one hχ
  refine S.good_mv hyK hy2 ht ?_ ?_
  · simp only [h₁, hL, norm_neg]
    have := S.norm_rexp_le_ρ (neg_ne_zero.2 hw0) (by rwa [norm_neg]) (γ := 0) ht
    simpa using this
  · simp only [h₁, hL]
    have := shift_ne_zero S.ρs_pos hw ht
    intro h; apply this
    linear_combination -h

theorem Qp_good {y : Fin 𝔇.N → ℂ} (hyK : y ∈ S.K)
    (hy1 : S.ρ / 2 < dist (MvPolynomial.eval y 𝔇.U) s) (hy2 : dist (MvPolynomial.eval y 𝔇.U) s < S.ρ)
    (hχ₁ : C₁.χ (-(MvPolynomial.eval y 𝔇.U - s)) = 1)
    (hχ₂ : C₂.χ (MvPolynomial.eval y 𝔇.U - s) = 1) (him : 0 < (MvPolynomial.eval y 𝔇.U - s).im)
    {σ t : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    Good s (S.Qp C₁ C₂ σ t y) y := by
  obtain ⟨hw0, hwρ⟩ := w_facts hy1 hy2
  set w := MvPolynomial.eval y 𝔇.U - s with hwdef
  have hL₂ : S.L₂ C₂ w = Complex.log (w / S.ρs) := lhat_of_one hχ₂
  have hL₁ : S.L₁ C₁ w + Real.pi * I = Complex.log (w / S.ρs) := by
    rw [show S.L₁ C₁ w = Complex.log (-w / S.ρs) from lhat_of_one hχ₁]
    exact log_neg_add_pi S.ρs_pos him
  have hq : S.qp C₁ C₂ σ t w = S.ρs * Complex.exp ((1 - t : ℂ) * Complex.log (w / S.ρs) +
      ((t * σ * Real.pi : ℝ) : ℂ) * I) := by
    simp only [qp]; rw [hL₁, hL₂]; push_cast; ring_nf
  refine S.good_mv hyK hy2 ht ?_ ?_
  · rw [hq]; exact S.norm_rexp_le_ρ hw0 hwρ ht
  · rw [hq]
    refine comb_ne_zero ht (rexp_ne_zero (w := w) S.ρs_pos _) (Or.inl ⟨him, ?_⟩)
    rw [im_rexp, arg_div_ofReal S.ρs_pos]
    have h0 : 0 ≤ arg w := arg_nonneg_iff.2 him.le
    have h1 : arg w ≤ Real.pi := arg_le_pi w
    refine mul_nonneg (mul_nonneg S.ρs_pos.le (Real.exp_pos _).le) (Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_)
    · nlinarith [ht.1, ht.2, hσ.1, Real.pi_pos, mul_nonneg ht.1 hσ.1]
    · nlinarith [ht.1, ht.2, hσ.1, hσ.2, Real.pi_pos, mul_nonneg ht.1 hσ.1,
        mul_nonneg ht.1 (sub_nonneg.2 hσ.2)]

theorem Qm_good {y : Fin 𝔇.N → ℂ} (hyK : y ∈ S.K)
    (hy1 : S.ρ / 2 < dist (MvPolynomial.eval y 𝔇.U) s) (hy2 : dist (MvPolynomial.eval y 𝔇.U) s < S.ρ)
    (hχ₁ : C₁.χ (-(MvPolynomial.eval y 𝔇.U - s)) = 1)
    (hχ₂ : C₂.χ (MvPolynomial.eval y 𝔇.U - s) = 1) (him : (MvPolynomial.eval y 𝔇.U - s).im < 0)
    {σ t : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    Good s (S.Qm C₁ C₂ σ t y) y := by
  obtain ⟨hw0, hwρ⟩ := w_facts hy1 hy2
  set w := MvPolynomial.eval y 𝔇.U - s with hwdef
  have hL₂ : S.L₂ C₂ w = Complex.log (w / S.ρs) := lhat_of_one hχ₂
  have hL₁ : S.L₁ C₁ w + Real.pi * I = Complex.log (w / S.ρs) + 2 * Real.pi * I := by
    rw [show S.L₁ C₁ w = Complex.log (-w / S.ρs) from lhat_of_one hχ₁]
    exact log_neg_add_pi' S.ρs_pos him
  have hq : S.qm C₁ C₂ σ t w = S.ρs * Complex.exp ((1 - t : ℂ) * Complex.log (w / S.ρs) +
      ((-(t * σ * Real.pi) : ℝ) : ℂ) * I) := by
    simp only [qm]
    rw [hL₁, hL₂]
    have : (1 - t : ℂ) * ((1 - σ : ℂ) * (Complex.log (w / S.ρs) + 2 * Real.pi * I) +
        σ * (Complex.log (w / S.ρs) + 2 * Real.pi * I)) +
        t * ((1 - σ) * 2 * Real.pi + σ * Real.pi) * I =
        ((1 - t : ℂ) * Complex.log (w / S.ρs) + ((-(t * σ * Real.pi) : ℝ) : ℂ) * I) +
          2 * Real.pi * I := by push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  refine S.good_mv hyK hy2 ht ?_ ?_
  · rw [hq]; exact S.norm_rexp_le_ρ hw0 hwρ ht
  · rw [hq]
    refine comb_ne_zero ht (rexp_ne_zero (w := w) S.ρs_pos _) (Or.inr (Or.inl ⟨him, ?_⟩))
    rw [im_rexp, arg_div_ofReal S.ρs_pos]
    have h0 : arg w < 0 := arg_neg_iff.2 him
    have h1 : -Real.pi < arg w := neg_pi_lt_arg w
    refine mul_nonpos_of_nonneg_of_nonpos (mul_nonneg S.ρs_pos.le (Real.exp_pos _).le)
      (Real.sin_nonpos_of_nonpos_of_neg_pi_le ?_ ?_)
    · nlinarith [ht.1, ht.2, hσ.1, Real.pi_pos, mul_nonneg ht.1 hσ.1]
    · nlinarith [ht.1, ht.2, hσ.1, hσ.2, Real.pi_pos, mul_nonneg ht.1 hσ.1,
        mul_nonneg ht.1 (sub_nonneg.2 hσ.2)]

/-- **Arcs** out of `K' ∩ F_s`. -/
theorem arc_good {y : Fin 𝔇.N → ℂ} (hyK : y ∈ S.K') (hy : y ∈ 𝔇.F s) (γ : ℝ) :
    Good s (S.T.φ (s + S.ρs * Complex.exp (γ * I)) y) y := by
  have hn : ‖(S.ρs : ℂ) * Complex.exp (γ * I)‖ = S.ρs := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_eq_abs,
      abs_of_pos S.ρs_pos]
  obtain ⟨h1, h2, h3⟩ := S.T_spec hyK hy (a := S.ρs * Complex.exp (γ * I))
    (hn.le.trans S.ρs_lt.le)
  refine ⟨h1, h2, fun h => ?_⟩
  rw [h3, add_eq_left] at h
  have := congrArg norm h
  rw [hn, norm_zero] at this
  exact S.ρs_pos.ne' this

theorem Ap_good {y : Fin 𝔇.N → ℂ} (hyK : y ∈ S.K') (hy : y ∈ 𝔇.F s) (σ : ℝ) :
    Good s (S.Ap σ y) y := by
  have := S.arc_good hyK hy (σ * Real.pi)
  simp only [Ap]; push_cast at this ⊢; exact this

theorem Am_good {y : Fin 𝔇.N → ℂ} (hyK : y ∈ S.K') (hy : y ∈ 𝔇.F s) (σ : ℝ) :
    Good s (S.Am σ y) y := by
  have := S.arc_good hyK hy (-(σ * Real.pi))
  simp only [Am]; push_cast at this ⊢; exact this

/-- The end points of the sector homotopies lie in single fibres. -/
theorem end_fibre {y : Fin 𝔇.N → ℂ} (hyK : y ∈ S.K') (hy : y ∈ 𝔇.F s) {a : ℂ} (ha : ‖a‖ ≤ S.ρ) :
    S.T.φ (s + a) y ∈ 𝔇.F (s + a) := by
  obtain ⟨h1, -, h3⟩ := S.T_spec hyK hy ha
  exact ⟨h1, h3⟩

end TubeSetup

end SemialgMoments.ArithVar.VarN.TubeOps
