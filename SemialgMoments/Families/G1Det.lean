module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.Determinant
public import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Basic.Real.Basic

/-!
# Two determinants for the straightening of a fibration

* `det_row_zero`: if `(L v)₀ = v₀` for all `v`, then `det L = det L'`, where
  `L' v = tail (L (0, v))`.
* `abs_det_straight`: if `L v = (ℓ v, v ∘ j.succAbove)`, then `|det L| = |ℓ e_j|`.
-/

@[expose] public section
noncomputable section

open Real

namespace SemialgMoments.Growth1Gen

variable {M : ℕ}

theorem cons_zero_single (l : Fin M) :
    (Fin.cons (0 : ℝ) (Pi.single l (1 : ℝ)) : Fin (M + 1) → ℝ) = Pi.single l.succ 1 := by
  ext i
  refine Fin.cases ?_ (fun k => ?_) i
  · simp [Pi.single_apply, (Fin.succ_ne_zero l).symm]
  · simp only [Fin.cons_succ, Pi.single_apply, Fin.succ_inj]

theorem det_eq_toMatrix {n : ℕ} (L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) :
    L.det = (LinearMap.toMatrix' (L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))).det := by
  rw [ContinuousLinearMap.det, LinearMap.det_toMatrix']

/-- **Row zero.** -/
theorem det_row_zero (L : (Fin (M + 1) → ℝ) →L[ℝ] (Fin (M + 1) → ℝ))
    (L' : (Fin M → ℝ) →L[ℝ] (Fin M → ℝ)) (h0 : ∀ v, L v 0 = v 0)
    (h' : ∀ v, L' v = Fin.tail (L (Fin.cons 0 v))) : L.det = L'.det := by
  rw [det_eq_toMatrix, det_eq_toMatrix, Matrix.det_succ_row_zero,
    Finset.sum_eq_single (0 : Fin (M + 1))]
  · simp only [Fin.val_zero, pow_zero, one_mul, LinearMap.toMatrix'_apply,
      ContinuousLinearMap.coe_coe, h0, Pi.single_eq_same]
    congr 1
    ext k l
    simp only [Matrix.submatrix_apply, LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe,
      Fin.succAbove_zero, h', Fin.tail, cons_zero_single]
  · intro i _ hi
    simp only [LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe, h0,
      Pi.single_apply, (Ne.symm hi), ite_false, mul_zero, zero_mul]
  · simp

/-- **The straightening map.** -/
theorem abs_det_straight (j : Fin (M + 1)) (ℓ : (Fin (M + 1) → ℝ) →L[ℝ] ℝ)
    (L : (Fin (M + 1) → ℝ) →L[ℝ] (Fin (M + 1) → ℝ))
    (hL : ∀ v, L v = Fin.cons (ℓ v) (fun k => v (j.succAbove k))) :
    |L.det| = |ℓ (Pi.single j 1)| := by
  classical
  rw [det_eq_toMatrix, Matrix.det_succ_row_zero, Finset.sum_eq_single j]
  · have hsub : (LinearMap.toMatrix' (L : (Fin (M + 1) → ℝ) →ₗ[ℝ] (Fin (M + 1) → ℝ))).submatrix
        Fin.succ j.succAbove = 1 := by
      ext k l
      simp only [Matrix.submatrix_apply, LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe,
        hL, Fin.cons_succ, Pi.single_apply, Matrix.one_apply, Fin.succAbove_right_inj]
    rw [hsub, Matrix.det_one, mul_one, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    simp only [LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe, hL, Fin.cons_zero]
  · intro i _ hij
    obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq (Ne.symm hij)
    rw [Matrix.det_eq_zero_of_column_eq_zero l, mul_zero]
    intro k
    simp only [Matrix.submatrix_apply, LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe,
      hL, Fin.cons_succ, hl, Pi.single_apply, Fin.succAbove_ne, ite_false]
  · simp

end SemialgMoments.Growth1Gen

end
