module

public import SemialgMoments.ThmE.Analytic.CertGen
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Geometric coefficient bounds

`GBnd C R f`: `‖coeff N f‖ ≤ C R^N` for all `N`. Such series converge absolutely on discs of
radius `< 1/R` (`GBnd.absConv`); the class is closed under sums, products and the derivative.
On the disc `‖t‖ < 1/R` the sum has derivative the sum of the derivative (`GBnd.hasDerivAt`).
For families with uniform bounds and convergent coefficients the sums converge
(`tendsto_eval_of_gbnd`, Tannery's theorem).
-/

@[expose] public section
noncomputable section

open Filter Topology Set Metric Complex
open scoped PowerSeries

namespace SemialgMoments.ThmE.Analytic

open SemialgMoments.PSEval
open PowerSeries (coeff coeff_mul coeff_C coeff_X coeff_derivative)

/-- Geometric coefficient bound. -/
def GBnd (C R : ℝ) (f : ℂ⟦X⟧) : Prop := ∀ N, ‖coeff N f‖ ≤ C * R ^ N

variable {C R D : ℝ} {f g : ℂ⟦X⟧}

theorem GBnd.nonneg (h : GBnd C R f) : 0 ≤ C := by simpa using (norm_nonneg _).trans (h 0)

theorem GBnd.mono (h : GBnd C R f) {C' R' : ℝ} (hC : C ≤ C') (hR0 : 0 ≤ R) (hR : R ≤ R') :
    GBnd C' R' f := fun N =>
  (h N).trans (mul_le_mul hC (pow_le_pow_left₀ hR0 hR N) (by positivity) (h.nonneg.trans hC))

theorem GBnd.add (hf : GBnd C R f) (hg : GBnd D R g) : GBnd (C + D) R (f + g) := fun N => by
  rw [map_add, add_mul]; exact (norm_add_le _ _).trans (add_le_add (hf N) (hg N))

theorem GBnd.neg (hf : GBnd C R f) : GBnd C R (-f) := fun N => by
  rw [map_neg, norm_neg]; exact hf N

theorem GBnd.mul (hR : 0 ≤ R) (hf : GBnd C R f) (hg : GBnd D R g) :
    GBnd (C * D) (2 * R) (f * g) := fun N => by
  rw [coeff_mul]
  refine (norm_sum_le _ _).trans ?_
  have hC := hf.nonneg
  have hD := hg.nonneg
  have hb : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal N,
      ‖coeff p.1 f * coeff p.2 g‖ ≤ C * D * R ^ N := by
    intro p hp
    rw [norm_mul, ← Finset.HasAntidiagonal.mem_antidiagonal.1 hp, pow_add]
    calc ‖coeff p.1 f‖ * ‖coeff p.2 g‖ ≤ (C * R ^ p.1) * (D * R ^ p.2) :=
          mul_le_mul (hf _) (hg _) (norm_nonneg _) (by positivity)
      _ = C * D * (R ^ p.1 * R ^ p.2) := by ring
  refine (Finset.sum_le_sum hb).trans ?_
  rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
  calc ((N + 1 : ℕ) : ℝ) * (C * D * R ^ N) ≤ 2 ^ N * (C * D * R ^ N) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast Nat.lt_two_pow_self
    _ = C * D * (2 * R) ^ N := by rw [mul_pow]; ring

theorem GBnd.const (hR : 0 ≤ R) (a : ℂ) : GBnd ‖a‖ R (PowerSeries.C a) := fun N => by
  rw [coeff_C]; split_ifs with h
  · subst h; simp
  · simp only [norm_zero]; positivity

theorem GBnd.X (hR1 : 1 ≤ R) : GBnd 1 R (PowerSeries.X : ℂ⟦X⟧) := fun N => by
  rw [coeff_X]; split_ifs with h
  · subst h; simpa using hR1
  · simp only [norm_zero]; positivity

/-- The derivative. -/
theorem GBnd.derivative (hR : 0 ≤ R) (hf : GBnd C R f) :
    GBnd (C * R) (2 * R) (PowerSeries.derivative (R := ℂ) f) := fun N => by
  rw [coeff_derivative, norm_mul]
  have h1 : ‖((N : ℂ) + 1)‖ ≤ 2 ^ N := by
    rw [show ((N : ℂ) + 1) = ((N + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
    exact_mod_cast Nat.lt_two_pow_self
  calc ‖coeff (N + 1) f‖ * ‖((N : ℂ) + 1)‖ ≤ (C * R ^ (N + 1)) * 2 ^ N :=
        mul_le_mul (hf _) h1 (norm_nonneg _) (by have := hf.nonneg; positivity)
    _ = C * R * (2 * R) ^ N := by rw [mul_pow, pow_succ]; ring

theorem GBnd.dt (hR : 0 ≤ R) (hf : GBnd C R f) (k : ℕ) :
    ∃ C' R', 0 ≤ R' ∧ GBnd C' R' (Concrete.dt k f) ∧ (R ≤ R') := by
  induction k with
  | zero => exact ⟨C, R, hR, hf, le_rfl⟩
  | succ k ih =>
    obtain ⟨C', R', hR', h, hle⟩ := ih
    refine ⟨C' * R', 2 * R', by positivity, ?_, by linarith⟩
    have : Concrete.dt (k + 1) f = PowerSeries.derivative (R := ℂ) (Concrete.dt k f) := by
      simp only [Concrete.dt, Function.iterate_succ_apply']
    rw [this]; exact h.derivative hR'

/-- Absolute convergence inside the disc of radius `1/R`. -/
theorem GBnd.absConv (hf : GBnd C R f) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρR : ρ * R < 1) (hR : 0 ≤ R) :
    AbsConv f ρ := by
  refine Summable.of_nonneg_of_le (fun N => by positivity) (fun N => ?_)
    ((summable_geometric_of_lt_one (by positivity) hρR).mul_left C)
  rw [mul_pow, ← mul_assoc]
  calc ‖coeff N f‖ * ρ ^ N ≤ C * R ^ N * ρ ^ N := mul_le_mul_of_nonneg_right (hf N) (by positivity)
    _ = C * ρ ^ N * R ^ N := by ring


theorem GBnd.deriv_term_le (hf : GBnd C R f) (hR : 0 ≤ R) {r : ℝ} (hr : 0 < r) (n : ℕ) {z : ℂ}
    (hz : ‖z‖ < r) :
    ‖coeff n f * ((n : ℂ) * z ^ (n - 1))‖ ≤ C / r * ((n : ℝ) ^ 1 * (r * R) ^ n) := by
  have hC := hf.nonneg
  rcases n with _ | n
  · simp
  · rw [norm_mul, norm_mul, norm_pow, Nat.add_sub_cancel, Complex.norm_natCast, pow_one]
    calc ‖coeff (n + 1) f‖ * (((n + 1 : ℕ) : ℝ) * ‖z‖ ^ n)
        ≤ (C * R ^ (n + 1)) * (((n + 1 : ℕ) : ℝ) * r ^ n) :=
          mul_le_mul (hf _) (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) hz.le n) (by positivity)) (by positivity)
            (by positivity)
      _ = C / r * (((n + 1 : ℕ) : ℝ) * (r * R) ^ (n + 1)) := by
          field_simp; ring

/-- **The sum has the sum of the derivative as derivative.** -/
theorem GBnd.hasDerivAt (hf : GBnd C R f) (hR : 0 ≤ R) {r : ℝ} (hr : 0 < r) (hrR : r * R < 1)
    {y : ℂ} (hy : ‖y‖ < r) :
    HasDerivAt (eval f) (eval (PowerSeries.derivative (R := ℂ) f) y) y := by
  have hC := hf.nonneg
  have hu : Summable fun n : ℕ => C / r * ((n : ℝ) ^ 1 * (r * R) ^ n) :=
    have h1 : ‖r * R‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hrR
    have h2 : Summable fun n : ℕ => (n : ℝ) ^ 1 * (r * R) ^ n :=
      summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 h1
    h2.mul_left (C / r)
  have hD := hasDerivAt_tsum_of_isPreconnected (g := fun n z => coeff n f * z ^ n)
    (g' := fun n z => coeff n f * ((n : ℂ) * z ^ (n - 1))) hu isOpen_ball
    (convex_ball (0 : ℂ) r).isPreconnected
    (fun n z _ => (hasDerivAt_pow n z).const_mul _)
    (fun n z hz => hf.deriv_term_le hR hr n (mem_ball_zero_iff.1 hz)) (mem_ball_self hr)
    ((summable_norm (hf.absConv le_rfl (by simp) hR) (t := 0) (by simp)).of_norm)
    (mem_ball_zero_iff.2 hy)
  have hs : Summable fun n : ℕ => coeff n f * ((n : ℂ) * y ^ (n - 1)) :=
    Summable.of_norm_bounded hu fun n => hf.deriv_term_le hR hr n hy
  have e : (∑' n : ℕ, coeff n f * ((n : ℂ) * y ^ (n - 1))) =
      eval (PowerSeries.derivative (R := ℂ) f) y := by
    unfold eval
    rw [hs.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, Nat.add_sub_cancel]
    refine tsum_congr fun n => ?_
    rw [coeff_derivative]; push_cast; ring
  rw [← e]
  exact hD

/-- **Iterated derivatives of the sum.** -/
theorem GBnd.iteratedDeriv_eval (k : ℕ) : ∀ {C R : ℝ} {f : ℂ⟦X⟧}, GBnd C R f → 0 ≤ R →
    ∀ y : ℂ, ‖y‖ * (2 ^ k * R) < 1 → iteratedDeriv k (eval f) y = eval (Concrete.dt k f) y := by
  induction k with
  | zero => intro C R f _ _ y _; simp [Concrete.dt]
  | succ k ih =>
    intro C R f hf hR y hy
    have hopen : IsOpen {w : ℂ | ‖w‖ * (2 * R) < 1} :=
      isOpen_lt (continuous_norm.mul continuous_const) continuous_const
    have hle : ‖y‖ * (2 * R) ≤ ‖y‖ * (2 ^ (k + 1) * R) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hR) (norm_nonneg _)
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hderiv : deriv (eval f) =ᶠ[𝓝 y] eval (PowerSeries.derivative (R := ℂ) f) := by
      filter_upwards [hopen.mem_nhds (show ‖y‖ * (2 * R) < 1 by linarith)] with w hw
      -- use a radius between `‖w‖` and `1/R`
      have hw' : ‖w‖ * R < 1 := by
        have : ‖w‖ * R ≤ ‖w‖ * (2 * R) := by nlinarith [norm_nonneg w]
        linarith
      obtain ⟨r, hr1, hr2⟩ : ∃ r, ‖w‖ < r ∧ r * R < 1 := by
        refine ⟨‖w‖ + (1 - ‖w‖ * R) / (2 * (R + 1)), ?_, ?_⟩
        · have : 0 < (1 - ‖w‖ * R) / (2 * (R + 1)) := by
            apply div_pos <;> [linarith; linarith]
          linarith
        · have h0 : (1 - ‖w‖ * R) / (2 * (R + 1)) * R ≤ (1 - ‖w‖ * R) / 2 := by
            rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
          nlinarith
      exact (hf.hasDerivAt hR (lt_of_le_of_lt (norm_nonneg w) hr1) hr2 hr1).deriv
    rw [iteratedDeriv_succ', hderiv.iteratedDeriv_eq]
    have hy' : ‖y‖ * (2 ^ k * (2 * R)) < 1 := by
      calc ‖y‖ * (2 ^ k * (2 * R)) = ‖y‖ * (2 ^ (k + 1) * R) := by ring
        _ < 1 := hy
    rw [ih (hf.derivative hR) (by positivity) y hy']
    simp only [Concrete.dt, Function.iterate_succ_apply]

/-- **Sums of families with uniform bounds converge** (Tannery). -/
theorem tendsto_eval_of_gbnd {P : Type*} {l : Filter P} {F : P → ℂ⟦X⟧} {f : ℂ⟦X⟧}
    (hR : 0 ≤ R) (hF : ∀ᶠ p in l, GBnd C R (F p))
    (hc : ∀ N, Tendsto (fun p => coeff N (F p)) l (𝓝 (coeff N f))) {t : ℂ} (ht : ‖t‖ * R < 1) :
    Tendsto (fun p => eval (F p) t) l (𝓝 (eval f t)) := by
  unfold eval
  refine tendsto_tsum_of_dominated_convergence (bound := fun N => max C 0 * (‖t‖ * R) ^ N)
    ((summable_geometric_of_lt_one (by positivity) ht).mul_left _)
    (fun N => (hc N).mul_const _) ?_
  filter_upwards [hF] with p hp N
  rw [norm_mul, norm_pow, mul_pow]
  calc ‖coeff N (F p)‖ * ‖t‖ ^ N ≤ (C * R ^ N) * ‖t‖ ^ N :=
        mul_le_mul_of_nonneg_right (hp N) (by positivity)
    _ ≤ max C 0 * (‖t‖ ^ N * R ^ N) := by
        rw [show C * R ^ N * ‖t‖ ^ N = C * (‖t‖ ^ N * R ^ N) by ring]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

end SemialgMoments.ThmE.Analytic
