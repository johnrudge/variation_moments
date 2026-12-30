module

public import SemialgMoments.Families.LocTriv
public import SemialgMoments.New.ArithVarNTubeTriv
public import SemialgMoments.New.ArithVarNLine

/-!
# `VarInclusion n` with the controlled-lift hypothesis

* `varInclusion_all_ctrl`: `∀ n, VarInclusion n` from `LiftHyp`, `CtrlLiftHyp` (in place of the
  Thom–Ehresmann isotopy `LocTrivHyp`), `TubeHypAt`, `PlaneRepHyp`, `RayFibHyp`.
* Non-vacuity: `ctrlLiftHyp_line` (the line datum `U = z`, faces `z ∈ {0, 1}`), and
  `locTrivHyp_line_of_ctrl`, which recovers the hand-made isotopy of `locTrivHyp_line` from the
  general flow construction.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric
open scoped ContDiff

namespace SemialgMoments.ArithVar.VarN

open CubeDatum LerayCalc

/-- **`∀ n, VarInclusion n` with controlled lifts in place of the Thom–Ehresmann isotopy.** -/
theorem varInclusion_all_ctrl (hL : ∀ n, LiftHyp n) (hC : ∀ 𝔇 : CubeDatum, CtrlLiftHyp 𝔇)
    (hTube : ∀ 𝔇 : CubeDatum, TubeHypAt 𝔇)
    (hP : ∀ 𝔇 : CubeDatum, 𝔇.q = 1 → RayOne.PlaneRepHyp 𝔇)
    (hRF : ∀ 𝔇 : CubeDatum, 2 ≤ 𝔇.q → RayFibHyp 𝔇) : ∀ n, VarInclusion n :=
  varInclusion_all_current''' hL (fun 𝔇 => locTrivHyp_of_ctrlLift (hC 𝔇)) hTube hP (fun 𝔇 _ => hRF 𝔇)

/-! ## Non-vacuity: the line datum -/

theorem polyD_X0 (y v : Fin 1 → ℂ) : polyD (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℂ) y v = v 0 := by
  simp [polyD_apply, MvPolynomial.pderiv_X, Pi.single_apply]

theorem polyD_one1 (y v : Fin 1 → ℂ) : polyD (1 : MvPolynomial (Fin 1) ℂ) y v = 0 := by
  simp [polyD_apply]

/-- A controlled lift for the line datum off `{0, 1}`: the constant field `∂/∂z`. -/
theorem ctrlLiftHyp_line : CtrlLiftHyp lineDatum := by
  refine ⟨{0, 1}, by simp, fun s₀ hs₀ => ?_⟩
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hs₀
  set r : ℝ := min ‖s₀‖ ‖s₀ - 1‖ / 4 with hr
  have hr0 : 0 < r := by
    have h1 : 0 < ‖s₀‖ := norm_pos_iff.2 hs₀.1
    have h2 : 0 < ‖s₀ - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hs₀.2)
    positivity
  have hfar : ∀ w : ℂ, dist w s₀ < 4 * r → w ≠ 0 ∧ w ≠ 1 := fun w hw => by
    have h4 : 4 * r = min ‖s₀‖ ‖s₀ - 1‖ := by rw [hr]; ring
    rw [h4, dist_eq_norm] at hw
    constructor
    · rintro rfl
      simp only [zero_sub, norm_neg] at hw
      exact absurd (hw.trans_le (min_le_left _ _)) (lt_irrefl _)
    · rintro rfl
      rw [norm_sub_rev] at hw
      exact absurd (hw.trans_le (min_le_right _ _)) (lt_irrefl _)
  refine ⟨r, hr0, ⟨?_⟩⟩
  exact
    { G₀ := {y | dist (y 0) s₀ < 4 * r}
      ξ := fun _ => fun _ => 1
      b := fun _ y => (y 0 * (y 0 - 1))⁻¹
      C := 1
      isOpen := isOpen_lt ((continuous_apply 0).dist continuous_const) continuous_const
      smooth := contDiffOn_const
      cont_b := fun _ => by
        refine ContinuousOn.inv₀ (((continuous_apply 0).mul
          ((continuous_apply 0).sub continuous_const)).continuousOn) fun y hy => ?_
        obtain ⟨h0, h1⟩ := hfar _ hy
        exact mul_ne_zero h0 (sub_ne_zero.2 h1)
      h_ne := fun y _ => by show MvPolynomial.eval y lineDatum.h ≠ 0; rw [show lineDatum.h = 1 from rfl, map_one]; exact one_ne_zero
      cover := fun y _ hy => by
        show dist (y 0) s₀ < 4 * r
        have : MvPolynomial.eval y lineDatum.U = y 0 := MvPolynomial.eval_X (f := y) 0
        rw [this] at hy; linarith
      tangent := fun _ _ i => Fin.elim0 i
      lift := fun y _ => by
        rw [polyD_apply]
        change ∑ l : Fin 1, MvPolynomial.eval (y : Fin 1 → ℂ)
          (MvPolynomial.pderiv l (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℂ)) * 1 = 1
        simp only [Fin.sum_univ_one, MvPolynomial.pderiv_X, Pi.single_eq_same, mul_one]
        exact map_one _
      face := fun y hy j => by
        have hj : j = 0 := Fin.fin_one_eq_zero j
        subst hj
        obtain ⟨h0, h1⟩ := hfar _ hy
        show (1 : ℂ) = y 0 * (y 0 - 1) * (y 0 * (y 0 - 1))⁻¹
        rw [mul_inv_cancel₀ (mul_ne_zero h0 (sub_ne_zero.2 h1))]
      growth := fun y _ _ => by
        have hh : polyD lineDatum.h y (fun _ => 1) = 0 := polyD_one1 y _
        rw [hh, norm_zero, mul_zero, add_zero]
        have : ‖(fun _ => (1 : ℂ) : Fin lineDatum.N → ℂ)‖ ≤ 1 :=
          (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => by simp
        rw [one_mul]
        linarith [norm_nonneg y, norm_nonneg (MvPolynomial.eval y lineDatum.h)⁻¹] }

/-- The line datum's isotopy, recovered from the general construction. -/
theorem locTrivHyp_line_of_ctrl : LocTrivHyp lineDatum := locTrivHyp_of_ctrlLift ctrlLiftHyp_line

end SemialgMoments.ArithVar.VarN
