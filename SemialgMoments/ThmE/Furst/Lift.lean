module

public import SemialgMoments.ThmE.Furst.Residue
public import SemialgMoments.ThmE.Furst.Eval2
public import SemialgMoments.Monodromy.AlgCurve

/-!
# The integrand as a family of rational functions; iterated Hermite reduction

* `liftP d P ∈ ℂ[t][x]` with `liftP d P (t, x) = x^d P(x, t/x)`.
* `red`, `hermite_iter`: `∮ A / S^(n+1) = δ⁻ⁿ ∮ red n A / S`.
* `redF`, `spec_redF`: the same reduction over `ℂ[t]`, compatible with specialisation.
-/

@[expose] public section
noncomputable section

open Complex Real Metric Set Polynomial
open scoped Classical

namespace SemialgMoments.ThmE.Furst

open SemialgMoments.Monodromy

/-- `x^d P(x, t/x)` as a polynomial in `x` over `ℂ[t]`. -/
def liftP (d : ℕ) (P : MvPolynomial (Fin 2) ℂ) : ℂ[X][X] :=
  ∑ α ∈ P.support, C (C (P.coeff α) * X ^ α 1) * X ^ (α 0 + d - α 1)

theorem spec_liftP (d : ℕ) (P : MvPolynomial (Fin 2) ℂ) (t x : ℂ) :
    (spec (liftP d P) t).eval x = ∑ α ∈ P.support, P.coeff α * t ^ α 1 * x ^ (α 0 + d - α 1) := by
  simp [liftP, spec, Polynomial.map_sum, eval_finsetSum]

theorem eval_liftP {d : ℕ} {P : MvPolynomial (Fin 2) ℂ} (hd : ∀ α ∈ P.support, α 1 ≤ d)
    (t : ℂ) {x : ℂ} (hx : x ≠ 0) :
    (spec (liftP d P) t).eval x = x ^ d * MvPolynomial.eval ![x, t / x] P := by
  rw [spec_liftP, MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, div_pow]
  have h1 := hd α hα
  have : x ^ (α 0 + d - α 1) * x ^ α 1 = x ^ α 0 * x ^ d := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  field_simp
  linear_combination (P.coeff α * t ^ α 1) * this

theorem le_of_mem_support {P : MvPolynomial (Fin 2) ℂ} {α : Fin 2 →₀ ℕ} (hα : α ∈ P.support) :
    α 1 ≤ P.totalDegree := by
  have := MvPolynomial.le_totalDegree hα
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this
  omega

/-- Iterated Hermite reduction. -/
def red (U V : ℂ[X]) : ℕ → ℂ[X] → ℂ[X]
  | 0, A => A
  | n + 1, A => red U V n (U * A + C (((n + 1 : ℕ) : ℂ))⁻¹ * derivative (V * A))

theorem hermite_iter {r : ℝ} (hr : 0 < r) (S U V : ℂ[X]) {δ : ℂ} (hδ : δ ≠ 0)
    (hUV : ∀ x, U.eval x * S.eval x + V.eval x * (derivative S).eval x = δ)
    (hS : ∀ x ∈ sphere (0 : ℂ) r, S.eval x ≠ 0) (n : ℕ) (A : ℂ[X]) :
    (∮ x in C(0, r), A.eval x / S.eval x ^ (n + 1)) =
      δ⁻¹ ^ n * ∮ x in C(0, r), (red U V n A).eval x / S.eval x := by
  induction n generalizing A with
  | zero => simp [red]
  | succ n ih =>
    rw [hermite_step hr S U V A hδ hUV hS (M := n + 1) (by omega), ih, red]
    ring

/-- The reduction over `ℂ[t]`. -/
def redF (U V : ℂ[X][X]) : ℕ → ℂ[X][X] → ℂ[X][X]
  | 0, A => A
  | n + 1, A => redF U V n (U * A + C (C (((n + 1 : ℕ) : ℂ))⁻¹) * derivative (V * A))

theorem spec_mul' (p q : ℂ[X][X]) (t : ℂ) : spec (p * q) t = spec p t * spec q t :=
  Polynomial.map_mul _
theorem spec_add' (p q : ℂ[X][X]) (t : ℂ) : spec (p + q) t = spec p t + spec q t :=
  Polynomial.map_add _
theorem spec_C' (c : ℂ[X]) (t : ℂ) : spec (C c) t = C (c.eval t) := by simp [spec]
theorem spec_derivative (p : ℂ[X][X]) (t : ℂ) : spec (derivative p) t = derivative (spec p t) := by
  simp [spec, derivative_map]

theorem spec_redF (U V : ℂ[X][X]) (t : ℂ) (n : ℕ) (A : ℂ[X][X]) :
    spec (redF U V n A) t = red (spec U t) (spec V t) n (spec A t) := by
  induction n generalizing A with
  | zero => rfl
  | succ n ih =>
    rw [redF, red, ih, spec_add', spec_mul', spec_mul', spec_C', spec_derivative, spec_mul']
    simp

end SemialgMoments.ThmE.Furst
