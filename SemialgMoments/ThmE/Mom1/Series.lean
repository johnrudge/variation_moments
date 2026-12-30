module

public import SemialgMoments.ThmE.Concrete
public import SemialgMoments.New.PowerSeriesEval
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.Algebra.Polynomial

/-!
# The one-variable moment series as an integral

`eval_moment_one`: for `‖t‖ M < 1`, `G_{f,h}(t) = ∫₀¹ H(x) / (1 - t F(x)) dx`, with `F, H` the
one-variable polynomials of `f, h`.
-/

@[expose] public section
noncomputable section

open Complex Real Polynomial Set MeasureTheory
open scoped Classical

namespace SemialgMoments.ThmE.Mom1

open SemialgMoments.ThmE.Concrete

/-- The one-variable polynomial of `f`. -/
def F1 (f : MvPolynomial (Fin 1) ℂ) : ℂ[X] := MvPolynomial.aeval (fun _ => (X : ℂ[X])) f

theorem eval_F1 (f : MvPolynomial (Fin 1) ℂ) (x : ℂ) :
    (F1 f).eval x = MvPolynomial.eval (fun _ => x) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [F1]
  | add p q hp hq => simp [F1] at *; rw [hp, hq]
  | mul_X p i hp => simp [F1] at *; rw [hp]; exact Or.inl rfl

theorem integral_cube_one' (g : (Fin 1 → ℝ) → ℂ) :
    ∫ x in Icc (0 : Fin 1 → ℝ) 1, g x = ∫ t in (0:ℝ)..1, g fun _ => t := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  convert!
    (((volume_preserving_funUnique (Fin 1) ℝ).symm _).setIntegral_preimage_emb
        (MeasurableEquiv.measurableEmbedding _) g _).symm
  exact ((OrderIso.funUnique (Fin 1) ℝ).symm.preimage_Icc 0 1).symm

theorem cubeMoment_one (f h : MvPolynomial (Fin 1) ℂ) (m : ℕ) :
    cubeMoment 1 f h m = ∫ y in (0:ℝ)..1, (F1 f).eval (y : ℂ) ^ m * (F1 h).eval (y : ℂ) := by
  rw [cubeMoment, integral_cube_one']
  simp only [eval_F1]

/-- A bound for a polynomial on the unit disc. -/
def pbound (F : ℂ[X]) : ℝ := ∑ k ∈ Finset.range (F.natDegree + 1), ‖F.coeff k‖

theorem pbound_nonneg (F : ℂ[X]) : 0 ≤ pbound F := Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem norm_eval_le {F : ℂ[X]} {x : ℂ} (hx : ‖x‖ ≤ 1) : ‖F.eval x‖ ≤ pbound F := by
  rw [eval_eq_sum_range]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)

theorem norm_ofReal_le {y : ℝ} (hy : y ∈ uIcc (0 : ℝ) 1) : ‖(y : ℂ)‖ ≤ 1 := by
  rw [uIcc_of_le zero_le_one] at hy
  rw [Complex.norm_real, Real.norm_of_nonneg hy.1]; exact hy.2

/-- **The moment series as an integral.** -/
theorem eval_moment_one (f h : MvPolynomial (Fin 1) ℂ) {t : ℂ}
    (ht : ‖t‖ * pbound (F1 f) < 1) :
    PSEval.eval (momentSeries 1 f h) t =
      ∫ y in (0:ℝ)..1, (F1 h).eval (y : ℂ) / (1 - t * (F1 f).eval (y : ℂ)) := by
  set F := F1 f
  set H := F1 h
  set q := ‖t‖ * pbound F
  have hq0 : 0 ≤ q := mul_nonneg (norm_nonneg _) (pbound_nonneg _)
  have hsmall : ∀ y ∈ uIcc (0 : ℝ) 1, ‖t * F.eval (y : ℂ)‖ ≤ q := fun y hy => by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (norm_eval_le (norm_ofReal_le hy)) (norm_nonneg _)
  have hsum := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := volume) (a := (0 : ℝ)) (b := 1)
    (F := fun n (y : ℝ) => (t * F.eval (y : ℂ)) ^ n * H.eval (y : ℂ))
    (f := fun y : ℝ => H.eval (y : ℂ) / (1 - t * F.eval (y : ℂ)))
    (fun n (_ : ℝ) => q ^ n * pbound H)
    (fun n => (Continuous.aestronglyMeasurable (by fun_prop)))
    (fun n => Filter.Eventually.of_forall fun y hy => by
      have hy' : y ∈ uIcc (0 : ℝ) 1 := uIoc_subset_uIcc hy
      rw [norm_mul, norm_pow]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hsmall y hy') n)
        (norm_eval_le (norm_ofReal_le hy')) (norm_nonneg _) (pow_nonneg hq0 _))
    (Filter.Eventually.of_forall fun y _ =>
      (summable_geometric_of_lt_one hq0 ht).mul_right _)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun y hy => by
      have hy' : y ∈ uIcc (0 : ℝ) 1 := uIoc_subset_uIcc hy
      have hlt : ‖t * F.eval (y : ℂ)‖ < 1 := lt_of_le_of_lt (hsmall y hy') ht
      have := (hasSum_geometric_of_norm_lt_one hlt).mul_right (H.eval (y : ℂ))
      simpa [div_eq_mul_inv, mul_comm] using this)
  rw [PSEval.eval, ← hsum.tsum_eq]
  refine tsum_congr fun n => ?_
  rw [momentSeries, PowerSeries.coeff_mk, cubeMoment_one, ← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_congr fun y _ => ?_
  simp only [F, H]; ring

end SemialgMoments.ThmE.Mom1
