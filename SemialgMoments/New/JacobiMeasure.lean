module

public import SemialgMoments.New.Conseq3
public import SemialgMoments.New.JacobiExist

/-!
# Where positive definite moment functionals come from

`JacobiExist` constructs the orthogonal polynomials and the Jacobi coefficients of a positive
definite real moment functional.  This file supplies the standard source of such functionals:
a finite measure on a bounded interval that is **not finitely atomic** — exactly the hypothesis
`hna` of `prop3_1`.

`posDef_of_measure` is the positive definiteness; `integral_opP_mul` records that the resulting
polynomials really are orthogonal in `L²(ν)`, and `opB_pos_of_measure` that the off-diagonal
Jacobi coefficients are strictly positive.
-/

open MeasureTheory Set Filter

@[expose] public section
noncomputable section

namespace SemialgMoments

variable {ν : Measure ℝ} [IsFiniteMeasure ν] {R : ℝ}

theorem integrable_of_supp_real (hsupp : ν (Icc (-R) R)ᶜ = 0) {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable g ν := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn hg.continuousOn
  refine Integrable.of_bound hg.aestronglyMeasurable C ?_
  rw [ae_iff]
  refine measure_mono_null (fun x hx => ?_) hsupp
  intro h
  exact hx (hC x h)

/-- The moment functional of `ν` evaluates polynomials. -/
theorem integral_poly_real (hsupp : ν (Icc (-R) R)ᶜ = 0) (q : Polynomial ℝ) :
    ∫ x, q.eval x ∂ν = Jacobi.momLR (fun m => ∫ x, x ^ m ∂ν) q := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
      simp only [Polynomial.eval_add, map_add]
      rw [integral_add (integrable_of_supp_real hsupp (by fun_prop))
        (integrable_of_supp_real hsupp (by fun_prop)), hp, hq]
  | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Jacobi.momLR_C_mul_X_pow]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      exact integral_const_mul c _

/-- **A measure that is not finitely atomic has a positive definite moment functional.**
This is the hypothesis `hna` of `prop3_1`, and the input the orthogonal polynomials need. -/
theorem posDef_of_measure (hsupp : ν (Icc (-R) R)ᶜ = 0) (hna : ∀ F : Finset ℝ, ν (↑F)ᶜ ≠ 0) :
    Jacobi.PosDef (Jacobi.momLR (fun m => ∫ x, x ^ m ∂ν)) := by
  classical
  intro q hq
  have hev : ∀ x : ℝ, (q * q).eval x = q.eval x ^ 2 := fun x => by
    rw [Polynomial.eval_mul, sq]
  have hL : Jacobi.momLR (fun m => ∫ x, x ^ m ∂ν) (q * q) = ∫ x, q.eval x ^ 2 ∂ν := by
    rw [← integral_poly_real hsupp]
    exact integral_congr_ae (Eventually.of_forall fun x => hev x)
  have hint : Integrable (fun x => q.eval x ^ 2) ν :=
    integrable_of_supp_real hsupp (by fun_prop)
  rw [hL]
  rcases lt_or_eq_of_le (integral_nonneg (f := fun x => q.eval x ^ 2) fun x => sq_nonneg _)
    with h | h
  · exact h
  -- the integral vanishes, so `ν` is carried by the roots of `q` — a finite set
  exfalso
  have hae := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (q.eval x)) hint).1 h.symm
  rw [Filter.EventuallyEq, ae_iff] at hae
  refine hna q.roots.toFinset (measure_mono_null (fun x hx => ?_) hae)
  show ¬ q.eval x ^ 2 = 0
  rw [pow_eq_zero_iff two_ne_zero]
  intro h0
  exact hx (Finset.mem_coe.2 (Multiset.mem_toFinset.2 (Polynomial.mem_roots'.2 ⟨hq, h0⟩)))

variable (hsupp : ν (Icc (-R) R)ᶜ = 0) (hna : ∀ F : Finset ℝ, ν (↑F)ᶜ ≠ 0)

include hsupp hna in
/-- **The orthogonal polynomials of a measure.**  For a finite measure on `[-R, R]` that is not
carried by a finite set, the monic polynomials `opP` are pairwise orthogonal in `L²(ν)`. -/
theorem integral_opP_mul (j k : ℕ) (hjk : j ≠ k) :
    ∫ x, (Jacobi.opP (Jacobi.momLR (fun m => ∫ x, x ^ m ∂ν)) j).eval x *
      (Jacobi.opP (Jacobi.momLR (fun m => ∫ x, x ^ m ∂ν)) k).eval x ∂ν = 0 := by
  set L := Jacobi.momLR (fun m => ∫ x, x ^ m ∂ν) with hL
  have hpd := posDef_of_measure hsupp hna
  have key : ∀ j k : ℕ, j < k →
      ∫ x, (Jacobi.opP L j).eval x * (Jacobi.opP L k).eval x ∂ν = 0 := by
    intro j k hjk
    have h1 : ∫ x, (Jacobi.opP L j).eval x * (Jacobi.opP L k).eval x ∂ν
        = L (Jacobi.opP L j * Jacobi.opP L k) := by
      rw [← integral_poly_real hsupp]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      show (Jacobi.opP L j).eval x * (Jacobi.opP L k).eval x
        = (Jacobi.opP L j * Jacobi.opP L k).eval x
      rw [Polynomial.eval_mul]
    rw [h1, Jacobi.opP_orth hpd k j hjk]
  rcases lt_or_gt_of_ne hjk with h | h
  · exact key j k h
  · rw [integral_congr_ae (Eventually.of_forall fun x => mul_comm
      ((Jacobi.opP L j).eval x) ((Jacobi.opP L k).eval x))]
    exact key k j h

include hsupp hna in
/-- The off-diagonal Jacobi coefficients of such a measure are strictly positive. -/
theorem opB_pos_of_measure (k : ℕ) :
    0 < Jacobi.opB (Jacobi.momLR (fun m => ∫ x, x ^ m ∂ν)) (k + 1) :=
  Jacobi.opB_pos (posDef_of_measure hsupp hna) k

omit [IsFiniteMeasure ν] in
/-- The three-term recurrence, in full: `p_{k+2} = (X - a_{k+1}) p_{k+1} - b_{k+1} p_k`, with
`b_{k+1} > 0`, for every finite measure on a bounded interval that is not finitely atomic. -/
theorem jacobi_recurrence (k : ℕ) :
    Jacobi.opP (Jacobi.momLR (fun m => ∫ x, x ^ m ∂ν)) (k + 2)
      = (Polynomial.X - Polynomial.C (Jacobi.opA (Jacobi.momLR (fun m => ∫ x, x ^ m ∂ν)) (k + 1)))
          * Jacobi.opP (Jacobi.momLR (fun m => ∫ x, x ^ m ∂ν)) (k + 1)
        - Polynomial.C (Jacobi.opB (Jacobi.momLR (fun m => ∫ x, x ^ m ∂ν)) (k + 1))
          * Jacobi.opP (Jacobi.momLR (fun m => ∫ x, x ^ m ∂ν)) k :=
  Jacobi.opP_add_two _ k

end SemialgMoments
