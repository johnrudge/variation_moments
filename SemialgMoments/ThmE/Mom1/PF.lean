module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Algebra.Polynomial.Div

/-!
# Partial fractions with simple poles, and `∫₀¹ dx / (x - ξ)`

* `pf_simple`: for `deg A < #s`, `A(x) / ∏ (x - ξ) = ∑ A(ξ) / ∏_{η ≠ ξ} (ξ - η) / (x - ξ)`.
* `integral_inv_sub`: `∫₀¹ dx / (x - ξ) = log (1 - 1/ξ)` for `‖ξ‖ > 1`.
-/

@[expose] public section
noncomputable section

open Complex Real Polynomial Set
open scoped Classical

namespace SemialgMoments.ThmE.Mom1

/-- **Lagrange partial fractions.** -/
theorem pf_simple (s : Finset ℂ) (A : ℂ[X]) (hA : A.natDegree < s.card ∨ A = 0) {x : ℂ}
    (hx : x ∉ s) :
    A.eval x / ∏ ξ ∈ s, (x - ξ) =
      ∑ ξ ∈ s, A.eval ξ / (∏ η ∈ s.erase ξ, (ξ - η)) / (x - ξ) := by
  induction s using Finset.induction_on generalizing A with
  | empty =>
    rcases hA with h | rfl
    · simp at h
    · simp
  | insert ξ₀ s hξ₀ ih =>
    have hxs : x ∉ s := fun h => hx (Finset.mem_insert_of_mem h)
    have hx0 : x - ξ₀ ≠ 0 := sub_ne_zero.2 fun h => hx (h ▸ Finset.mem_insert_self _ _)
    set P0 : ℂ[X] := ∏ η ∈ s, (X - C η)
    have hP0 : ∀ y, P0.eval y = ∏ η ∈ s, (y - η) := fun y => by simp [P0, eval_prod]
    have hpne : ∏ η ∈ s, (ξ₀ - η) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun η hη => sub_ne_zero.2 fun h => hξ₀ (h ▸ hη)
    set c := A.eval ξ₀ / ∏ η ∈ s, (ξ₀ - η)
    set B := A - C c * P0
    have hB : B.IsRoot ξ₀ := by
      simp only [B, IsRoot, eval_sub, eval_mul, eval_C, hP0, c]
      field_simp; ring
    set A₁ := B /ₘ (X - C ξ₀)
    have hA₁ : B = (X - C ξ₀) * A₁ := (mul_divByMonic_eq_iff_isRoot.2 hB).symm
    have hdeg : A₁.natDegree < s.card ∨ A₁ = 0 := by
      by_cases h0 : A₁ = 0
      · exact Or.inr h0
      left
      have hP0deg : P0.natDegree = s.card := by
        simp only [P0]
        rw [natDegree_prod_of_monic s (fun η : ℂ => (X - C η : ℂ[X])) fun η _ => monic_X_sub_C η]
        simp
      have hBdeg : B.natDegree ≤ s.card := by
        refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · rcases hA with h | h
          · rw [Finset.card_insert_of_notMem hξ₀] at h; omega
          · simp [h]
        · exact (natDegree_C_mul_le _ _).trans hP0deg.le
      have : B.natDegree = A₁.natDegree + 1 := by
        rw [hA₁, natDegree_mul (X_sub_C_ne_zero ξ₀) h0, natDegree_X_sub_C]; ring
      have hB0 : B ≠ 0 := by rw [hA₁]; exact mul_ne_zero (X_sub_C_ne_zero ξ₀) h0
      omega
    have hAx : A.eval x = (x - ξ₀) * A₁.eval x + c * ∏ η ∈ s, (x - η) := by
      have := congrArg (eval x) hA₁
      simp only [B, eval_sub, eval_mul, eval_C, eval_X, hP0] at this
      linear_combination this
    have h2 : ∏ η ∈ s, (x - η) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun η hη => sub_ne_zero.2 fun h => hxs (h ▸ hη)
    rw [Finset.prod_insert hξ₀, Finset.sum_insert hξ₀, hAx]
    have e1 : ((x - ξ₀) * A₁.eval x + c * ∏ η ∈ s, (x - η)) / ((x - ξ₀) * ∏ ξ ∈ s, (x - ξ)) =
        A₁.eval x / ∏ ξ ∈ s, (x - ξ) + c / (x - ξ₀) := by
      field_simp
    have hsum : ∀ ξ ∈ s, A₁.eval ξ / (∏ η ∈ s.erase ξ, (ξ - η)) / (x - ξ) =
        A.eval ξ / (∏ η ∈ (insert ξ₀ s).erase ξ, (ξ - η)) / (x - ξ) := by
      intro ξ hξ
      have hne : ξ ≠ ξ₀ := fun h => hξ₀ (h ▸ hξ)
      have hz : ∏ η ∈ s, (ξ - η) = 0 := Finset.prod_eq_zero hξ (sub_self ξ)
      have hAξ : A.eval ξ = (ξ - ξ₀) * A₁.eval ξ := by
        have := congrArg (eval ξ) hA₁
        simp only [B, eval_sub, eval_mul, eval_C, eval_X, hP0, hz, mul_zero, sub_zero] at this
        exact this
      rw [Finset.erase_insert_of_ne (Ne.symm hne), Finset.prod_insert
        (fun h => hξ₀ (Finset.mem_of_mem_erase h)), hAξ, mul_div_mul_left _ _ (sub_ne_zero.2 hne)]
    have hc : A.eval ξ₀ / (∏ η ∈ (insert ξ₀ s).erase ξ₀, (ξ₀ - η)) / (x - ξ₀) = c / (x - ξ₀) := by
      rw [Finset.erase_insert hξ₀]
    rw [e1, ih A₁ hdeg hxs, Finset.sum_congr rfl hsum, hc]
    ring

theorem slit_of_norm {ξ : ℂ} (hξ : 1 < ‖ξ‖) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    1 - (x : ℂ) / ξ ∈ slitPlane := by
  have hξ0 : ξ ≠ 0 := by rintro rfl; simp at hξ; linarith
  have : ‖(x : ℂ) / ξ‖ < 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hx.1, div_lt_one (by linarith)]
    linarith [hx.2]
  left
  have hre : |((x : ℂ) / ξ).re| < 1 := lt_of_le_of_lt (Complex.abs_re_le_norm _) this
  simp only [sub_re, one_re]
  linarith [(abs_lt.1 hre).2]

/-- `∫₀¹ dx / (x - ξ) = log (1 - 1/ξ)` for `‖ξ‖ > 1`. -/
theorem integral_inv_sub {ξ : ℂ} (hξ : 1 < ‖ξ‖) :
    ∫ x in (0 : ℝ)..1, ((x : ℂ) - ξ)⁻¹ = Complex.log (1 - 1 / ξ) := by
  have hξ0 : ξ ≠ 0 := by rintro rfl; simp at hξ; linarith
  have hder : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun y : ℝ => Complex.log (1 - (y : ℂ) / ξ))
      (((x : ℂ) - ξ)⁻¹) x := by
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    have hs := slit_of_norm hξ hx
    have h1 : HasDerivAt (fun y : ℝ => 1 - (y : ℂ) / ξ) (-(1 / ξ)) x := by
      have := ((hasDerivAt_id (x : ℂ)).div_const ξ).const_sub 1
      simpa using this.comp_ofReal
    have h2 := ((Complex.hasStrictDerivAt_log hs).hasDerivAt).comp x h1
    have hne : (x : ℂ) - ξ ≠ 0 := by
      intro h; rw [sub_eq_zero] at h
      have : ‖(x : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hx.1]; exact hx.2
      rw [h] at this; linarith
    have hs0 := slitPlane_ne_zero hs
    refine h2.congr_deriv ?_
    have e : (1 : ℂ) - x / ξ = -((x - ξ) / ξ) := by field_simp; ring
    rw [e, inv_neg, ← one_div, one_div_div]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder]
  · simp
  · refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.inv₀ (Continuous.continuousOn (by fun_prop)) fun x hx => ?_
    rw [uIcc_of_le zero_le_one] at hx
    intro h; rw [sub_eq_zero] at h
    have : ‖(x : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hx.1]; exact hx.2
    rw [h] at this; linarith

end SemialgMoments.ThmE.Mom1
