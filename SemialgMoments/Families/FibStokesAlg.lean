module

public import SemialgMoments.Families.RaySimplex

/-!
# Linear algebra for Stokes' theorem on the fibre

Two determinant identities used to show that `d(b · ι_v dz) = 0` on tangent vectors of `F_s`:

* `det_cases_scale`: if the columns `C` lie in the hyperplane `g^⊥`, then
  `det(v | C) = (g · v) det(v₀ | C)` for any `v₀` with `g · v₀ = 1`;
* `sum_alt_det_eq_zero`: if `ℓ_j = a · Z_j` and `g · Z_j = 0` for `q + 1` columns `Z_j`, then
  `Σ_i (-1)^i ℓ_i det(v₀ | Z_{≠ i}) = 0`.
-/

@[expose] public section
noncomputable section

open Matrix

namespace SemialgMoments.ArithVar.VarN

variable {q : ℕ}

theorem det_cases_zero (g : Fin (q + 1) → ℂ) (hg : g ≠ 0) (w : Fin (q + 1) → ℂ)
    (C : Fin (q + 1) → Fin q → ℂ) (hw : ∑ i, g i * w i = 0) (hC : ∀ j, ∑ i, g i * C i j = 0) :
    (Matrix.of fun i : Fin (q + 1) => Fin.cases (w i) (C i)).det = 0 := by
  refine (Matrix.exists_vecMul_eq_zero_iff).1 ⟨g, hg, ?_⟩
  funext c
  refine Fin.cases ?_ (fun j => ?_) c
  · simpa [vecMul, dotProduct] using hw
  · simpa [vecMul, dotProduct] using hC j

theorem det_cases_scale (g : Fin (q + 1) → ℂ) (hg : g ≠ 0) (v v₀ : Fin (q + 1) → ℂ)
    (C : Fin (q + 1) → Fin q → ℂ) (hv₀ : ∑ i, g i * v₀ i = 1) (hC : ∀ j, ∑ i, g i * C i j = 0) :
    (Matrix.of fun i : Fin (q + 1) => Fin.cases (v i) (C i)).det =
      (∑ i, g i * v i) * (Matrix.of fun i : Fin (q + 1) => Fin.cases (v₀ i) (C i)).det := by
  set t := ∑ i, g i * v i
  set M : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ := Matrix.of fun i => Fin.cases (v₀ i) (C i)
  have hu : ∀ w : Fin (q + 1) → ℂ, updateCol M 0 w = Matrix.of fun i => Fin.cases (w i) (C i) :=
    fun w => by
      ext i c
      refine Fin.cases ?_ (fun j => ?_) c
      · simp [updateCol_apply]
      · simp [updateCol_apply, M, Fin.succ_ne_zero]
  have h0 : (Matrix.of fun i : Fin (q + 1) => Fin.cases ((v - t • v₀) i) (C i)).det = 0 := by
    refine det_cases_zero g hg _ C ?_ hC
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
    rw [show ∑ i, g i * (t * v₀ i) = t * ∑ i, g i * v₀ i by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring, hv₀, mul_one, sub_self]
  have hv : v = t • v₀ + (v - t • v₀) := by abel
  rw [← hu v, hv, det_updateCol_add, det_updateCol_smul, hu (v - t • v₀), h0, add_zero, hu v₀]

/-- **The alternating sum vanishes.** -/
theorem sum_alt_det_eq_zero (g a v₀ : Fin (q + 1) → ℂ) (ℓ : Fin (q + 1) → ℂ)
    (Z : Fin (q + 1) → Fin (q + 1) → ℂ) (hv₀ : ∑ k, g k * v₀ k = 1)
    (hZ : ∀ j, ∑ k, g k * Z j k = 0) (hℓ : ∀ j, ℓ j = ∑ k, a k * Z j k) :
    ∑ i : Fin (q + 1), (-1 : ℂ) ^ (i : ℕ) * ℓ i *
      (Matrix.of fun k : Fin (q + 1) => Fin.cases (v₀ k) (fun j : Fin q => Z (i.succAbove j) k)).det
      = 0 := by
  set B : Matrix (Fin (q + 2)) (Fin (q + 2)) ℂ := Matrix.of fun r c =>
    Fin.cases (Fin.cases 0 (fun j => ℓ j) c) (fun k => Fin.cases (v₀ k) (fun j => Z j k) c) r
  set t := ∑ k, a k * v₀ k
  have hB : B.det = 0 := by
    refine LerayCalc.det_eq_zero_of_vecMul B (Fin.cons 1 fun k => t * g k - a k) ?_ fun c => ?_
    · intro h; have := congrFun h 0; simp at this
    · rw [Fin.sum_univ_succ]
      refine Fin.cases ?_ (fun j => ?_) c
      · simp only [B, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Fin.cons_zero, Fin.cons_succ,
          mul_zero, zero_add, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, hv₀,
          mul_one, t, sub_self]
      · simp only [B, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Fin.cons_zero, Fin.cons_succ,
          one_mul, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, hZ j, mul_zero,
          zero_sub, hℓ j, add_neg_cancel]
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ] at hB
  simp only [B, Matrix.of_apply, Fin.cases_zero, mul_zero, zero_mul, zero_add, Fin.cases_succ] at hB
  rw [← neg_eq_zero, ← hB, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsub : (B.submatrix Fin.succ i.succ.succAbove) =
      Matrix.of fun k : Fin (q + 1) => Fin.cases (v₀ k) (fun j : Fin q => Z (i.succAbove j) k) := by
    ext k c
    refine Fin.cases ?_ (fun j => ?_) c
    · simp [B, Fin.succAbove_zero]
    · simp [B, Fin.succ_succAbove_succ]
  simp only [B] at hsub
  rw [hsub, Fin.val_succ, pow_succ]
  ring

end SemialgMoments.ArithVar.VarN
