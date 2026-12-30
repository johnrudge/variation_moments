module

public import SemialgMoments.ThmE.Analytic.ODEChain
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Scalar linear equations as companion systems

For `y^{(m)} = ∑_{j<m} c_j y^{(j)}`, the vector `(y, y', …, y^{(m-1)})` solves the first-order
system with the companion matrix `comp c` (`companion_sol`). `comp` is holomorphic where the
`c_j` are (`comp_diff`), and close to `comp c'` where the `c_j` are close to the `c'_j`
(`norm_comp_sub`).
-/

@[expose] public section
noncomputable section

open Filter Topology Set Metric Complex

namespace SemialgMoments.ThmE.Analytic.ODE

variable {m : ℕ}

/-- The matrix unit as an operator. -/
def unitOp (i j : Fin m) : (Fin m → ℂ) →L[ℂ] (Fin m → ℂ) :=
  (ContinuousLinearMap.single ℂ (fun _ : Fin m => ℂ) i).comp (ContinuousLinearMap.proj j)

theorem unitOp_apply (i j : Fin m) (u : Fin m → ℂ) : unitOp i j u = Pi.single i (u j) := rfl

theorem norm_unitOp_le (i j : Fin m) : ‖unitOp i j‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
  rw [unitOp_apply, one_mul]
  calc ‖(Pi.single i (u j) : Fin m → ℂ)‖ = ‖u j‖ := by
        rw [Pi.norm_single]
    _ ≤ ‖u‖ := norm_le_pi_norm u j

/-- The entries of the companion matrix. -/
def coef (c : Fin m → ℂ → ℂ) (i j : Fin m) (w : ℂ) : ℂ :=
  if i.val + 1 < m then (if j.val = i.val + 1 then 1 else 0) else c j w

/-- The companion matrix of `y^{(m)} = ∑ c_j y^{(j)}`. -/
def comp (c : Fin m → ℂ → ℂ) (w : ℂ) : (Fin m → ℂ) →L[ℂ] (Fin m → ℂ) :=
  ∑ i, ∑ j, coef c i j w • unitOp i j

theorem comp_apply (c : Fin m → ℂ → ℂ) (w : ℂ) (u : Fin m → ℂ) (i : Fin m) :
    comp c w u i = ∑ j, coef c i j w * u j := by
  simp only [comp, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, unitOp_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Pi.single_apply, ite_eq_right (Ne.symm hb), mul_zero]
  · simp

theorem comp_diff {c : Fin m → ℂ → ℂ} {U : Set ℂ} (hc : ∀ j, DifferentiableOn ℂ (c j) U) :
    DifferentiableOn ℂ (comp c) U := by
  unfold comp
  refine DifferentiableOn.fun_sum fun i _ => DifferentiableOn.fun_sum fun j _ => ?_
  refine DifferentiableOn.smul_const ?_ _
  unfold coef
  split_ifs
  · exact differentiableOn_const _
  · exact differentiableOn_const _
  · exact hc j

theorem norm_comp_sub (c c' : Fin m → ℂ → ℂ) (w : ℂ) :
    ‖comp c w - comp c' w‖ ≤ m * ∑ j, ‖c j w - c' j w‖ := by
  have e : comp c w - comp c' w = ∑ i, ∑ j, (coef c i j w - coef c' i j w) • unitOp i j := by
    simp only [comp, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (sub_smul _ _ _).symm
  rw [e]
  have hb : ∀ i j, ‖(coef c i j w - coef c' i j w) • unitOp i j‖ ≤ ‖c j w - c' j w‖ := by
    intro i j
    rw [norm_smul]
    refine (mul_le_mul_of_nonneg_left (norm_unitOp_le i j) (norm_nonneg _)).trans ?_
    rw [mul_one]; unfold coef
    split_ifs <;> simp
  calc ‖∑ i, ∑ j, (coef c i j w - coef c' i j w) • unitOp i j‖
      ≤ ∑ i : Fin m, ∑ j, ‖c j w - c' j w‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hb i j))
    _ = m * ∑ j, ‖c j w - c' j w‖ := by simp

/-- The vector of derivatives. -/
def jet (m : ℕ) (y : ℂ → ℂ) (w : ℂ) : Fin m → ℂ := fun i => iteratedDeriv i y w

/-- **A solution of the scalar equation gives a solution of the system.** -/
theorem companion_sol {c : Fin m → ℂ → ℂ} {y : ℂ → ℂ} {z : ℂ} (hy : AnalyticAt ℂ y z)
    (hL : ∀ᶠ w in 𝓝 z, iteratedDeriv m y w = ∑ j, c j w * iteratedDeriv j y w) :
    ∀ᶠ w in 𝓝 z, HasDerivAt (jet m y) (comp c w (jet m y w)) w := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 (isOpen_analyticAt ℂ y) z hy
  have han : AnalyticOnNhd ℂ y (ball z ρ) := fun w hw => hball hw
  filter_upwards [hL, ball_mem_nhds z hρ] with w hw hwb
  rw [hasDerivAt_pi]
  intro i
  have hd : HasDerivAt (iteratedDeriv i y) (iteratedDeriv (i + 1) y w) w := by
    rw [iteratedDeriv_succ]
    have := ((han.iterated_deriv i) w hwb).differentiableAt.hasDerivAt
    rwa [← iteratedDeriv_eq_iterate] at this
  show HasDerivAt (fun w => iteratedDeriv i y w) _ w
  convert hd using 1
  rw [comp_apply]
  unfold coef
  by_cases hi : i.val + 1 < m
  · simp only [hi, ite_true]
    rw [Finset.sum_eq_single ⟨i.val + 1, hi⟩]
    · simp [jet]
    · intro b _ hb
      rw [ite_eq_right (fun h => hb (Fin.ext h)), zero_mul]
    · simp
  · simp only [hi, ite_false]
    have him : i.val + 1 = m := by omega
    rw [him, hw]; rfl

end SemialgMoments.ThmE.Analytic.ODE
