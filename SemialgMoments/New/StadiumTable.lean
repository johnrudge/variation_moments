module

public import SemialgMoments.New.StadiumGeom
public import SemialgMoments.New.PathFamily

/-!
# The stadium `S_r`: area `π`, moments in `π ℚ[π²]`, and the moment table as polynomials in `π⁻²`

For rational `0 < r < 1`:

* `volume_stadium`: `|S_r| = π`;
* `stadium_moment_mem`: `∫_{S_r} x^i y^j dA ∈ π ℚ[π²]`;
* `domTable_stadium`: `∫_{S_r} x^i y^j dA = π^{i+1} P_{ij}(π⁻²)` with `P_{ij} = tablePoly r (i,j) ∈ ℚ[u]`,
  and `tablePoly_eval_zero`: `P_{ij}(0) = coefT r i j 0 + coefT r i j 1`.
-/

open MeasureTheory Set

@[expose] public section
noncomputable section

namespace SemialgMoments.Stadium

theorem stadium_moment_mem {r : ℚ} (hr : 0 < r) (hr1 : r < 1) (i j : ℕ) :
    ∃ p : Polynomial ℚ, ∫ z in stadium (r : ℝ), z.re ^ i * z.im ^ j
      = Real.pi * (p.map (algebraMap ℚ ℝ)).eval (Real.pi ^ 2) := by
  refine ⟨∑ l ∈ Finset.range (i + 2), Polynomial.C (coefT r i j l) * Polynomial.X ^ (i / 2 - l / 2),
    ?_⟩
  rw [integral_stadium_moment hr hr1, Polynomial.map_sum, Polynomial.eval_finsetSum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl' : l ≤ i + 1 := by have := Finset.mem_range.1 hl; omega
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    eq_ratCast]
  rcases Nat.even_or_odd i with hi | hi
  · obtain ⟨u, rfl⟩ := hi
    have he : u + u + 1 - l + l % 2 = 1 + 2 * ((u + u) / 2 - l / 2) := by omega
    rw [he, pow_add, pow_mul]; ring
  · rw [coefT, kappa_odd hi]; simp

theorem qI_zero_zero {r : ℚ} (hr : 0 < r) : qI r 0 0 = 2 * r := by
  have h := qI_spec hr 0 0
  simp only [pow_zero, mul_one, intervalIntegral.integral_const, smul_eq_mul, Nat.zero_mod] at h
  have : ((qI r 0 0 : ℚ) : ℝ) = ((2 * r : ℚ) : ℝ) := by rw [← h]; push_cast; ring
  exact_mod_cast this

theorem qI_zero_one {r : ℚ} (hr : 0 < r) : qI r 0 1 = r ^ 2 / 2 := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have h := qI_spec hr 0 1
  simp only [pow_zero, one_mul, pow_one, Nat.one_mod] at h
  have h2 := integral_pow_sqrt_scale hr' 0
  simp only [pow_zero, one_mul] at h2
  have h3 : ∫ x in (-2 : ℝ)..2, Real.sqrt (4 - x ^ 2) = 2 * Real.pi := by
    have := Semicircle.moment_even 0
    simp only [mul_zero, pow_zero, one_mul, catalan_zero, Nat.cast_one] at this
    have e : ∀ x, Real.sqrt (4 - x ^ 2) = (2 * Real.pi) * Semicircle.density x := by
      intro x; rw [Semicircle.density]; field_simp
    simp only [e, intervalIntegral.integral_const_mul, this, mul_one]
  rw [h3, h] at h2
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have : ((qI r 0 1 : ℚ) : ℝ) = ((r ^ 2 / 2 : ℚ) : ℝ) := by
    push_cast
    have := mul_right_cancel₀ hpi (h2.trans (by ring : (r / 2 : ℝ) ^ (0 + 2) * (2 * Real.pi)
      = ((r : ℝ) ^ 2 / 2) * Real.pi))
    exact this
  exact_mod_cast this

theorem isBounded_stadium (r : ℝ) : Bornology.IsBounded (stadium r) := by
  refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := |stadiumC r * Real.pi| + |r|)).subset ?_
  rintro z ⟨t, ht, hz⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  calc ‖z‖ = ‖(z - t) + (t : ℂ)‖ := by ring_nf
    _ ≤ ‖z - t‖ + ‖(t : ℂ)‖ := norm_add_le _ _
    _ ≤ |r| + |stadiumC r * Real.pi| := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact add_le_add (hz.le.trans (le_abs_self r)) (ht.trans (le_abs_self _))
    _ = _ := add_comm _ _

/-- **`|S_r| = π`.** -/
theorem volume_stadium {r : ℚ} (hr : 0 < r) (hr1 : r < 1) :
    volume (stadium (r : ℝ)) = ENNReal.ofReal Real.pi := by
  have h := integral_stadium_moment hr hr1 0 0
  simp only [pow_zero, mul_one, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Nat.zero_mod, Nat.one_mod, zero_add] at h
  rw [setIntegral_const, smul_eq_mul, mul_one] at h
  have hfin : volume (stadium (r : ℝ)) ≠ ⊤ := (isBounded_stadium _).measure_lt_top.ne
  rw [← ENNReal.ofReal_toReal hfin]
  congr 1
  rw [← measureReal_def, h, coefT, coefT, qI_zero_zero hr, qI_zero_one hr, kappa]
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  simp only [Nat.choose_zero_right, Nat.choose_self]
  push_cast
  field_simp
  ring

/-- The polynomial `P_{ij} ∈ ℚ[u]` with `∫_{S_r} x^i y^j = π^{i+1} P_{ij}(π⁻²)`. -/
def tablePoly (r : ℚ) (s : Fin 2 →₀ ℕ) : Polynomial ℚ :=
  ∑ l ∈ Finset.range (s 0 + 2), Polynomial.C (coefT r (s 0) (s 1) l) * Polynomial.X ^ (l / 2)

theorem domTable_stadium {r : ℚ} (hr : 0 < r) (hr1 : r < 1) (s : Fin 2 →₀ ℕ) :
    Path.domTable (stadium (r : ℝ)) s
      = (Real.pi : ℂ) ^ (s 0 + 1) * Polynomial.aeval ((Real.pi : ℂ) ^ 2)⁻¹ (tablePoly r s) := by
  have h1 : Path.domTable (stadium (r : ℝ)) s
      = ((∫ z in stadium (r : ℝ), z.re ^ (s 0) * z.im ^ (s 1) : ℝ) : ℂ) := by
    rw [Path.domTable, ← integral_complex_ofReal]; push_cast; rfl
  rw [h1, integral_stadium_moment hr hr1, tablePoly, map_sum, Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl' : l ≤ s 0 + 1 := by have := Finset.mem_range.1 hl; omega
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have he : s 0 + 1 = (s 0 + 1 - l + l % 2) + 2 * (l / 2) := by omega
  simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, eq_ratCast]
  conv_rhs => rw [he, pow_add, pow_mul]
  rw [inv_pow]
  field_simp

theorem tablePoly_eval_zero (r : ℚ) (s : Fin 2 →₀ ℕ) :
    Polynomial.aeval (0 : ℂ) (tablePoly r s)
      = (coefT r (s 0) (s 1) 0 : ℂ) + (coefT r (s 0) (s 1) 1 : ℂ) := by
  rw [tablePoly, map_sum, Finset.sum_range_succ' _ (s 0 + 1), Finset.sum_range_succ']
  simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, eq_ratCast]
  have : ∀ l ∈ Finset.range (s 0), (coefT r (s 0) (s 1) (l + 1 + 1) : ℂ) * 0 ^ ((l + 1 + 1) / 2) = 0 :=
    fun l _ => by rw [show (l + 1 + 1) / 2 = l / 2 + 1 by omega, zero_pow (by omega), mul_zero]
  rw [Finset.sum_eq_zero this]
  simp [add_comm]

end SemialgMoments.Stadium

end
