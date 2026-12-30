module

public import SemialgMoments.Families.TubeSplit

/-!
# Log-polar contractions of slit annuli

For `ρ > 0` and `w` in the slit plane, `t ↦ ρ exp((1 - t) log(w / ρ))` contracts `w` to `ρ`
inside the slit plane, linearly in log-polar coordinates.  This file collects what the tube
argument needs about these paths:

* `lhat χ ρ w = χ(w) log(w / ρ)`, a global smooth version of `log(w / ρ)` (`contDiff_lhat`), for a
  cutoff `χ` supported in the slit plane;
* the avoidance lemma `comb_ne_zero`: `(1 - t) w + t z ≠ 0` when `w` and `z` lie in the same
  closed half plane, as for the shifted paths;
* `norm_rexp_le`: these paths stay in the disc of radius `max ‖w‖ ρ`;
* `log_neg_add_pi`: `log(-w/ρ) + πi = log(w/ρ)` above the real axis (and `+ 2πi` below).
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric Complex

namespace SemialgMoments.ArithVar.VarN.TubeOps

/-- A smooth version of `log(w / ρ)`, cut off away from the slit. -/
def lhat (χ : ℂ → ℝ) (ρ : ℝ) (w : ℂ) : ℂ := (χ w : ℂ) * Complex.log (w / ρ)

theorem div_ofReal_mem_slitPlane {w : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hw : w ∈ slitPlane) :
    w / ρ ∈ slitPlane := by
  rw [mem_slitPlane_iff] at hw ⊢
  rw [div_ofReal_re, div_ofReal_im]
  rcases hw with h | h
  · left; exact div_pos h hρ
  · right; exact div_ne_zero h hρ.ne'

theorem contDiff_lhat {χ : ℂ → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hC : ∀ w ∉ slitPlane, χ =ᶠ[𝓝 w] 0) {ρ : ℝ} (hρ : 0 < ρ) :
    ContDiff ℝ (⊤ : ℕ∞) (lhat χ ρ) := by
  rw [contDiff_iff_contDiffAt]
  intro w
  by_cases hw : w ∈ slitPlane
  · have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℂ => Complex.log (w / ρ)) w := by
      have hl : ContDiffAt ℂ (⊤ : ℕ∞) Complex.log (w / ρ) :=
        contDiffAt_log (div_ofReal_mem_slitPlane hρ hw)
      exact (hl.restrict_scalars ℝ).comp w (contDiffAt_id.div_const (ρ : ℂ))
    exact ((ofRealCLM.contDiff.comp hχ).contDiffAt).mul h1
  · have h0 : lhat χ ρ =ᶠ[𝓝 w] fun _ => 0 := by
      filter_upwards [hC w hw] with w' hw'
      simp [lhat, hw']
    exact (contDiffAt_const).congr_of_eventuallyEq h0

theorem lhat_of_one {χ : ℂ → ℝ} {ρ : ℝ} {w : ℂ} (h : χ w = 1) :
    lhat χ ρ w = Complex.log (w / ρ) := by
  simp [lhat, h]

/-! ## Elementary geometry -/

theorem comb_ne_zero {w z : ℂ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hz : z ≠ 0)
    (h : (0 < w.im ∧ 0 ≤ z.im) ∨ (w.im < 0 ∧ z.im ≤ 0) ∨
      (w.im = 0 ∧ 0 < w.re ∧ z.im = 0 ∧ 0 < z.re)) :
    (1 - t : ℂ) * w + t * z ≠ 0 := by
  intro h0
  have him := congrArg Complex.im h0
  have hre := congrArg Complex.re h0
  simp only [add_im, add_re, mul_im, mul_re, sub_re, sub_im, one_re, one_im, ofReal_re,
    ofReal_im, zero_im, zero_re, sub_zero, zero_mul, add_zero, zero_sub, mul_zero] at him hre
  rcases eq_or_lt_of_le ht.2 with h1 | h1
  · subst h1
    simp at him hre
    exact hz (Complex.ext hre him)
  rcases h with ⟨hw, hz'⟩ | ⟨hw, hz'⟩ | ⟨hw, hwr, hzi, hzr⟩
  · nlinarith [ht.1, mul_nonneg ht.1 hz']
  · nlinarith [ht.1, mul_nonneg ht.1 (neg_nonneg.2 hz')]
  · nlinarith [ht.1, mul_nonneg ht.1 hzr.le]

theorem norm_rexp_le {w : ℂ} {ρ t γ : ℝ} (hρ : 0 < ρ) (hw : w ≠ 0) (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖(ρ : ℂ) * Complex.exp ((1 - t : ℂ) * Complex.log (w / ρ) + γ * I)‖ ≤ max ‖w‖ ρ := by
  rw [norm_mul, Complex.norm_exp, norm_real, Real.norm_eq_abs, abs_of_pos hρ]
  have hre : ((1 - t : ℂ) * Complex.log (w / ρ) + γ * I).re = (1 - t) * Real.log (‖w‖ / ρ) := by
    simp [log_re, norm_div, norm_real, Real.norm_eq_abs, abs_of_pos hρ]
  rw [hre]
  have hwρ : 0 < ‖w‖ / ρ := div_pos (norm_pos_iff.2 hw) hρ
  have h1 : (1 - t) * Real.log (‖w‖ / ρ) ≤ max (Real.log (‖w‖ / ρ)) 0 := by
    rcases le_total 0 (Real.log (‖w‖ / ρ)) with h | h
    · exact le_trans (by nlinarith [ht.1, ht.2]) (le_max_left _ _)
    · exact le_trans (by nlinarith [ht.1, ht.2]) (le_max_right _ _)
  calc ρ * Real.exp ((1 - t) * Real.log (‖w‖ / ρ))
      ≤ ρ * Real.exp (max (Real.log (‖w‖ / ρ)) 0) := by gcongr
    _ = max ‖w‖ ρ := by
      rcases le_total 0 (Real.log (‖w‖ / ρ)) with h | h
      · rw [max_eq_left h, Real.exp_log hwρ, mul_div_cancel₀ _ hρ.ne']
        rw [max_eq_left]
        have := (Real.log_nonneg_iff hwρ).1 h
        rw [le_div_iff₀ hρ, one_mul] at this
        exact this
      · rw [max_eq_right h, Real.exp_zero, mul_one, max_eq_right]
        have := (Real.log_nonpos_iff hwρ.le).1 h
        rw [div_le_iff₀ hρ, one_mul] at this
        exact this

theorem im_rexp {w : ℂ} {ρ t γ : ℝ} :
    ((ρ : ℂ) * Complex.exp ((1 - t : ℂ) * Complex.log (w / ρ) + γ * I)).im =
      ρ * Real.exp ((1 - t) * Real.log ‖w / ρ‖) * Real.sin ((1 - t) * arg (w / ρ) + γ) := by
  rw [im_ofReal_mul, Complex.exp_im]
  simp [log_re, log_im]
  ring_nf

theorem rexp_ne_zero {w : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (x : ℂ) : (ρ : ℂ) * Complex.exp x ≠ 0 :=
  mul_ne_zero (ofReal_ne_zero.2 hρ.ne') (Complex.exp_ne_zero x)

theorem arg_div_ofReal {w : ℂ} {ρ : ℝ} (hρ : 0 < ρ) : arg (w / ρ) = arg w := by
  rw [div_eq_inv_mul, ← ofReal_inv, arg_real_mul _ (inv_pos.2 hρ)]

theorem log_neg_add_pi {w : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hw : 0 < w.im) :
    Complex.log (-w / ρ) + Real.pi * I = Complex.log (w / ρ) := by
  apply Complex.ext
  · simp [log_re, norm_div, norm_neg]
  · simp only [add_im, log_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero,
      add_zero]
    rw [neg_div, arg_neg_eq_arg_sub_pi_of_im_pos (by rw [div_ofReal_im]; exact div_pos hw hρ)]
    ring

theorem log_neg_add_pi' {w : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hw : w.im < 0) :
    Complex.log (-w / ρ) + Real.pi * I = Complex.log (w / ρ) + 2 * Real.pi * I := by
  apply Complex.ext
  · simp [log_re, norm_div, norm_neg]
  · simp only [add_im, log_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero,
      add_zero, re_ofNat, im_ofNat, zero_mul, sub_zero]
    rw [neg_div, arg_neg_eq_arg_add_pi_of_im_neg (by
      rw [div_ofReal_im]; exact div_neg_of_neg_of_pos hw hρ)]
    simp
    ring

/-- **The contraction path avoids `0`** (base case: `w` in the slit plane, angle offset `0`). -/
theorem shift_ne_zero {w : ℂ} {ρ t : ℝ} (hρ : 0 < ρ) (hw : w ∈ slitPlane) (ht : t ∈ Icc (0 : ℝ) 1) :
    (1 - t : ℂ) * w + t * ((ρ : ℂ) * Complex.exp ((1 - t : ℂ) * Complex.log (w / ρ))) ≠ 0 := by
  have hz := rexp_ne_zero (w := w) hρ ((1 - t : ℂ) * Complex.log (w / ρ))
  have e : (ρ : ℂ) * Complex.exp ((1 - t : ℂ) * Complex.log (w / ρ)) =
      (ρ : ℂ) * Complex.exp ((1 - t : ℂ) * Complex.log (w / ρ) + (0 : ℝ) * I) := by simp
  refine comb_ne_zero ht hz ?_
  have hθ := arg_div_ofReal (w := w) hρ
  have hpos : 0 < ρ * Real.exp ((1 - t) * Real.log ‖w / ρ‖) := by positivity
  rcases lt_trichotomy w.im 0 with h | h | h
  · right; left
    refine ⟨h, ?_⟩
    rw [e, im_rexp, hθ, add_zero]
    have h1 : arg w < 0 := arg_neg_iff.2 h
    have h2 : -Real.pi < arg w := neg_pi_lt_arg w
    exact mul_nonpos_of_nonneg_of_nonpos hpos.le (Real.sin_nonpos_of_nonpos_of_neg_pi_le
      (by nlinarith [ht.1, ht.2]) (by nlinarith [ht.1, ht.2, Real.pi_pos]))
  · right; right
    have hre : 0 < w.re := by
      rcases (mem_slitPlane_iff.1 hw) with h' | h'
      · exact h'
      · exact absurd h h'
    have harg : arg w = 0 := arg_eq_zero_iff.2 ⟨hre.le, h⟩
    refine ⟨h, hre, ?_, ?_⟩
    · rw [e, im_rexp, hθ, harg]; simp
    · rw [e, re_ofReal_mul, Complex.exp_re]
      simp only [add_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero,
        log_im, sub_re, one_re, sub_im, one_im, zero_mul, sub_zero, ofReal_zero, zero_mul]
      rw [arg_div_ofReal hρ, harg]
      simp only [mul_zero, Real.cos_zero, mul_one]
      positivity
  · left
    refine ⟨h, ?_⟩
    rw [e, im_rexp, hθ, add_zero]
    have h1 : 0 ≤ arg w := arg_nonneg_iff.2 h.le
    exact mul_nonneg hpos.le (Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [ht.1, ht.2])
      (by nlinarith [ht.1, ht.2, arg_le_pi w]))

end SemialgMoments.ArithVar.VarN.TubeOps
