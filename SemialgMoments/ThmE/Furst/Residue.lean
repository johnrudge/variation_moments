module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Topology.Algebra.Polynomial

/-!
# Residues of rational functions with simple poles, and Hermite reduction

* `circ_res`: for distinct `ξ ∈ s` off the circle `|x| = r`,
  `∮ A(x) / ∏ (x - ξ) dx = 2πi ∑_{|ξ| < r} A(ξ) / ∏_{η ≠ ξ} (ξ - η)`.
* `hermite_step`: if `δ = U S + V S'` with `δ ≠ 0`, and `S` has no zero on the circle, then
  `∮ A / S^(M+1) = δ⁻¹ ∮ (U A + (V A)' / M) / S^M`, for `M ≥ 1`.
-/

@[expose] public section
noncomputable section

open Complex Real Metric Set Polynomial
open scoped Classical

namespace SemialgMoments.ThmE.Furst

theorem mem_sphere_ne {r : ℝ} (hr : 0 < r) {x : ℂ} (hx : x ∈ sphere (0 : ℂ) r) {ξ : ℂ}
    (hξ : ‖ξ‖ ≠ r) : x - ξ ≠ 0 := by
  intro h
  rw [sub_eq_zero] at h
  subst h
  exact hξ (by simpa using hx)

theorem circ_inv {r : ℝ} (hr : 0 < r) {w : ℂ} (hw : ‖w‖ ≠ r) :
    (∮ x in C(0, r), (x - w)⁻¹) = if ‖w‖ < r then 2 * π * I else 0 := by
  split_ifs with h
  · exact circleIntegral.integral_sub_inv_of_mem_ball (by simpa using h)
  · have hlt : r < ‖w‖ := lt_of_le_of_ne (not_lt.1 h) (Ne.symm hw)
    refine circleIntegral_eq_zero_of_differentiable_on_off_countable hr.le countable_empty ?_ ?_
    · refine ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) fun x hx => ?_
      rw [sub_ne_zero]; rintro rfl; simp at hx; linarith
    · intro z hz
      refine (differentiableAt_id.sub_const _).inv ?_
      rw [sub_ne_zero]; rintro rfl; simp at hz; linarith

theorem circ_poly {r : ℝ} (hr : 0 < r) (A : ℂ[X]) : (∮ x in C(0, r), A.eval x) = 0 :=
  (Polynomial.differentiable A).diffContOnCl.circleIntegral_eq_zero hr.le

theorem prod_sub_ne {r : ℝ} (hr : 0 < r) (s : Finset ℂ) (hs : ∀ ξ ∈ s, ‖ξ‖ ≠ r) {x : ℂ}
    (hx : x ∈ sphere (0 : ℂ) r) : ∏ ξ ∈ s, (x - ξ) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun ξ hξ => mem_sphere_ne hr hx (hs ξ hξ)

theorem cint_rat' {r : ℝ} (hr : 0 < r) (c : ℂ) (A : ℂ[X]) {g : ℂ → ℂ} (hg : Continuous g)
    (hg0 : ∀ x ∈ sphere (0 : ℂ) r, g x ≠ 0) :
    CircleIntegrable (fun x => c * (A.eval x / g x)) 0 r :=
  ContinuousOn.circleIntegrable hr.le
    (continuousOn_const.mul (A.continuous.continuousOn.div hg.continuousOn hg0))

theorem cint_rat {r : ℝ} (hr : 0 < r) (A : ℂ[X]) {g : ℂ → ℂ} (hg : Continuous g)
    (hg0 : ∀ x ∈ sphere (0 : ℂ) r, g x ≠ 0) : CircleIntegrable (fun x => A.eval x / g x) 0 r :=
  ContinuousOn.circleIntegrable hr.le (A.continuous.continuousOn.div hg.continuousOn hg0)

/-- **Residue formula** for simple poles. -/
theorem circ_res {r : ℝ} (hr : 0 < r) (s : Finset ℂ) (hs : ∀ ξ ∈ s, ‖ξ‖ ≠ r) (A : ℂ[X]) :
    (∮ x in C(0, r), A.eval x / ∏ ξ ∈ s, (x - ξ)) =
      2 * π * I * ∑ ξ ∈ s with ‖ξ‖ < r, A.eval ξ / ∏ η ∈ s.erase ξ, (ξ - η) := by
  induction s using Finset.induction_on generalizing A with
  | empty =>
    simp only [Finset.prod_empty, div_one, Finset.filter_empty, Finset.sum_empty, mul_zero]
    exact circ_poly hr A
  | insert ξ₀ s hξ₀ ih =>
    have hs' : ∀ ξ ∈ s, ‖ξ‖ ≠ r := fun ξ h => hs ξ (Finset.mem_insert_of_mem h)
    have hξ₀r : ‖ξ₀‖ ≠ r := hs ξ₀ (Finset.mem_insert_self _ _)
    set P0 : ℂ[X] := ∏ η ∈ s, (X - C η)
    have hP0 : ∀ x, P0.eval x = ∏ η ∈ s, (x - η) := fun x => by
      simp [P0, eval_prod]
    set c := A.eval ξ₀ / ∏ η ∈ s, (ξ₀ - η)
    have hpne : ∏ η ∈ s, (ξ₀ - η) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun η hη => sub_ne_zero.2 fun h => hξ₀ (h ▸ hη)
    set B := A - C c * P0
    have hB : B.IsRoot ξ₀ := by
      simp only [B, IsRoot, eval_sub, eval_mul, eval_C, hP0, c]
      field_simp; ring
    set A₁ := B /ₘ (X - C ξ₀)
    have hA₁ : B = (X - C ξ₀) * A₁ := (mul_divByMonic_eq_iff_isRoot.2 hB).symm
    -- the decomposition on the circle
    have hdec : ∀ x ∈ sphere (0 : ℂ) r,
        A.eval x / ∏ ξ ∈ insert ξ₀ s, (x - ξ) = A₁.eval x / ∏ ξ ∈ s, (x - ξ) + c * (x - ξ₀)⁻¹ := by
      intro x hx
      have h1 := mem_sphere_ne hr hx hξ₀r
      have h2 := prod_sub_ne hr s hs' hx
      have hAx : A.eval x = (x - ξ₀) * A₁.eval x + c * ∏ η ∈ s, (x - η) := by
        have := congrArg (eval x) hA₁
        simp only [B, eval_sub, eval_mul, eval_C, eval_X, hP0] at this
        linear_combination this
      rw [Finset.prod_insert hξ₀, hAx]
      field_simp
    have i1 : CircleIntegrable (fun x => A₁.eval x / ∏ ξ ∈ s, (x - ξ)) 0 r :=
      cint_rat hr A₁ (continuous_finsetProd _ fun η _ => continuous_id.sub continuous_const)
        (fun x hx => prod_sub_ne hr s hs' hx)
    have i2 : CircleIntegrable (fun x => c * (x - ξ₀)⁻¹) 0 r :=
      ContinuousOn.circleIntegrable hr.le (continuousOn_const.mul
        (ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const)
          fun x hx => mem_sphere_ne hr hx hξ₀r))
    rw [circleIntegral.integral_congr hr.le hdec, circleIntegral.integral_add i1 i2,
      ih hs' A₁, circleIntegral.integral_const_mul, circ_inv hr hξ₀r]
    -- compare the sums
    rw [Finset.filter_insert]
    have hterm : ∀ ξ ∈ s, A₁.eval ξ / ∏ η ∈ s.erase ξ, (ξ - η) =
        A.eval ξ / ∏ η ∈ (insert ξ₀ s).erase ξ, (ξ - η) := by
      intro ξ hξ
      have hne : ξ ≠ ξ₀ := fun h => hξ₀ (h ▸ hξ)
      have hz : ∏ η ∈ s, (ξ - η) = 0 := Finset.prod_eq_zero hξ (sub_self ξ)
      have hAξ : A.eval ξ = (ξ - ξ₀) * A₁.eval ξ := by
        have := congrArg (eval ξ) hA₁
        simp only [B, eval_sub, eval_mul, eval_C, eval_X, hP0, hz, mul_zero, sub_zero] at this
        exact this
      rw [Finset.erase_insert_of_ne (Ne.symm hne), Finset.prod_insert
        (fun h => hξ₀ (Finset.mem_of_mem_erase h)), hAξ, mul_div_mul_left _ _ (sub_ne_zero.2 hne)]
    have hsum : ∑ ξ ∈ s with ‖ξ‖ < r, A₁.eval ξ / ∏ η ∈ s.erase ξ, (ξ - η) =
        ∑ ξ ∈ s with ‖ξ‖ < r, A.eval ξ / ∏ η ∈ (insert ξ₀ s).erase ξ, (ξ - η) :=
      Finset.sum_congr rfl fun ξ hξ => hterm ξ (Finset.mem_filter.1 hξ).1
    have hc : A.eval ξ₀ / ∏ η ∈ (insert ξ₀ s).erase ξ₀, (ξ₀ - η) = c := by
      rw [Finset.erase_insert hξ₀]
    split_ifs with h
    · rw [Finset.sum_insert (fun h' => hξ₀ (Finset.mem_filter.1 h').1), hc, hsum]; ring
    · rw [hsum]; ring

/-- **Hermite reduction**: one step. -/
theorem hermite_step {r : ℝ} (hr : 0 < r) (S U V A : ℂ[X]) {δ : ℂ} (hδ : δ ≠ 0)
    (hUV : ∀ x, U.eval x * S.eval x + V.eval x * (derivative S).eval x = δ)
    (hS : ∀ x ∈ sphere (0 : ℂ) r, S.eval x ≠ 0) {M : ℕ} (hM : 1 ≤ M) :
    (∮ x in C(0, r), A.eval x / S.eval x ^ (M + 1)) =
      δ⁻¹ * ∮ x in C(0, r), (U * A + C (M : ℂ)⁻¹ * derivative (V * A)).eval x / S.eval x ^ M := by
  have hM0 : (M : ℂ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
  set G : ℂ → ℂ := fun x => (V * A).eval x / S.eval x ^ M
  set G' : ℂ → ℂ := fun x =>
    (derivative (V * A)).eval x / S.eval x ^ M -
      M * ((V * A).eval x * (derivative S).eval x) / S.eval x ^ (M + 1)
  have hder : ∀ z ∈ sphere (0 : ℂ) r, HasDerivWithinAt G (G' z) (sphere (0 : ℂ) r) z := by
    intro z hz
    have hSz := hS z hz
    have h1 := (V * A).hasDerivAt z
    have h2 := (S.hasDerivAt z).pow M
    have h3 := h1.div h2 (pow_ne_zero _ hSz)
    refine HasDerivAt.hasDerivWithinAt ?_
    convert h3 using 1
    simp only [G', Pi.pow_apply]
    rcases Nat.exists_eq_add_of_le hM with ⟨k, rfl⟩
    rw [show 1 + k - 1 = k by omega]
    field_simp
    push_cast
    ring
  have hzero := circleIntegral.integral_eq_zero_of_hasDerivWithinAt hr.le hder
  have hcont : ∀ (B : ℂ[X]) (n : ℕ), CircleIntegrable (fun x => B.eval x / S.eval x ^ n) 0 r :=
    fun B n => cint_rat hr B (S.continuous.pow n) fun x hx => pow_ne_zero _ (hS x hx)
  have hdec : ∀ x ∈ sphere (0 : ℂ) r, A.eval x / S.eval x ^ (M + 1) =
      δ⁻¹ * ((U * A + C (M : ℂ)⁻¹ * derivative (V * A)).eval x / S.eval x ^ M) -
        (δ⁻¹ * (M : ℂ)⁻¹) * G' x := by
    intro x hx
    have hSx := hS x hx
    have hU := hUV x
    simp only [G', eval_add, eval_mul, eval_C]
    field_simp
    linear_combination (-(A.eval x) * S.eval x ^ M * M) * hU
  have hG' : CircleIntegrable (fun x => (δ⁻¹ * (M : ℂ)⁻¹) * G' x) 0 r := by
    refine ContinuousOn.circleIntegrable hr.le (continuousOn_const.mul ?_)
    refine ContinuousOn.sub ((derivative (V * A)).continuous.continuousOn.div
      (S.continuous.pow M).continuousOn fun x hx => pow_ne_zero _ (hS x hx)) ?_
    refine ContinuousOn.div (continuousOn_const.mul (((V * A).continuous.mul
      (derivative S).continuous).continuousOn))
      (S.continuous.pow (M + 1)).continuousOn fun x hx => pow_ne_zero _ (hS x hx)
  have i1 : CircleIntegrable (fun x => δ⁻¹ *
      ((U * A + C (M : ℂ)⁻¹ * derivative (V * A)).eval x / S.eval x ^ M)) 0 r :=
    cint_rat' hr _ _ (S.continuous.pow M) fun x hx => pow_ne_zero _ (hS x hx)
  rw [circleIntegral.integral_congr hr.le hdec, circleIntegral.integral_sub i1 hG',
    circleIntegral.integral_const_mul, circleIntegral.integral_const_mul (δ⁻¹ * (M : ℂ)⁻¹),
    hzero, mul_zero, sub_zero]

end SemialgMoments.ThmE.Furst
