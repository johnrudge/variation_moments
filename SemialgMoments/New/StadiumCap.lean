module

public import SemialgMoments.New.StadiumCapCT
public import SemialgMoments.New.Semicircle

/-!
# The caps of the stadium: a semicircle-weighted moment series is algebraic

`capInt ρ q = ∫_{-ρ}^{ρ} q(y) √(ρ² - y²) dy`.  For every complex polynomial `q` the series
`Σ_m capInt ρ (q^m) t^m` is algebraic over `ℂ(t)` (`capInt_isAlgebraic`).

The proof: `capInt ρ (y^k) = 2π (ρ/2)^{k+2} Cat_{k/2}` (`capInt_X_pow`, from the semicircle law of
`New/Semicircle.lean`), and `Cat_{k/2} = CT[(z + z⁻¹)^k (1 - z²)]` (`ct_semicircle`), so
`capInt ρ p = (πρ²/2) CT[p(Y)(1 - z²)]` with `Y = ρ(z + z⁻¹)/2` (`capInt_eq_ct`).  For `q` of
degree `n ≥ 1`, `R = q(Y) = z^{-n} A(z)` with `A(0) ≠ 0` and `deg A = 2n`; then
`Σ CT(R^m) t^m` is algebraic by `Laurent.core` and `Σ CT(z² R^m) t^m` by
`Laurent.ct_two_isAlgebraic`.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments.Stadium

open PowerSeries LaurentPolynomial Real

local notation "L" => LaurentPolynomial ℂ

/-- `∫_{-ρ}^{ρ} q(y) √(ρ² - y²) dy`. -/
def capInt (ρ : ℝ) (q : Polynomial ℂ) : ℂ :=
  ∫ y in (-ρ)..ρ, q.eval (y : ℂ) * (Real.sqrt (ρ ^ 2 - y ^ 2) : ℂ)

theorem intervalIntegrable_cap (ρ : ℝ) (q : Polynomial ℂ) :
    IntervalIntegrable (fun y : ℝ => q.eval (y : ℂ) * (Real.sqrt (ρ ^ 2 - y ^ 2) : ℂ))
      MeasureTheory.volume (-ρ) ρ :=
  (Continuous.intervalIntegrable (by fun_prop) _ _)

theorem capInt_add (ρ : ℝ) (p q : Polynomial ℂ) : capInt ρ (p + q) = capInt ρ p + capInt ρ q := by
  rw [capInt, capInt, capInt, ← intervalIntegral.integral_add (intervalIntegrable_cap ρ p)
    (intervalIntegrable_cap ρ q)]
  refine intervalIntegral.integral_congr fun y _ => ?_
  simp only [Polynomial.eval_add]; ring

theorem capInt_C_mul (ρ : ℝ) (a : ℂ) (p : Polynomial ℂ) :
    capInt ρ (Polynomial.C a * p) = a * capInt ρ p := by
  rw [capInt, capInt, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun y _ => ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C]; ring

theorem integral_pow_sqrt_scaled {ρ : ℝ} (hρ : 0 < ρ) (k : ℕ) :
    (∫ y in (-ρ)..ρ, y ^ k * Real.sqrt (ρ ^ 2 - y ^ 2))
      = (ρ / 2) ^ (k + 2) * ∫ x in (-2 : ℝ)..2, x ^ k * Real.sqrt (4 - x ^ 2) := by
  have hc : ρ / 2 ≠ 0 := by positivity
  have h := intervalIntegral.integral_comp_mul_left
    (fun y : ℝ => y ^ k * Real.sqrt (ρ ^ 2 - y ^ 2)) (a := -2) (b := 2) hc
  rw [show ρ / 2 * -2 = -ρ by ring, show ρ / 2 * 2 = ρ by ring, smul_eq_mul] at h
  have hpt : ∀ x : ℝ, (ρ / 2 * x) ^ k * Real.sqrt (ρ ^ 2 - (ρ / 2 * x) ^ 2)
      = (ρ / 2) ^ (k + 1) * (x ^ k * Real.sqrt (4 - x ^ 2)) := fun x => by
    rw [show ρ ^ 2 - (ρ / 2 * x) ^ 2 = (ρ / 2) ^ 2 * (4 - x ^ 2) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    ring
  simp only [hpt, intervalIntegral.integral_const_mul] at h
  have h2 : (∫ y in (-ρ)..ρ, y ^ k * Real.sqrt (ρ ^ 2 - y ^ 2))
      = ρ / 2 * ((ρ / 2) ^ (k + 1) * ∫ x in (-2 : ℝ)..2, x ^ k * Real.sqrt (4 - x ^ 2)) := by
    rw [h]; field_simp
  rw [h2]; ring

/-- **The moments of the cap weight.** -/
theorem capInt_X_pow {ρ : ℝ} (hρ : 0 < ρ) (k : ℕ) :
    capInt ρ (Polynomial.X ^ k)
      = 2 * (π : ℂ) * ((ρ / 2 : ℝ) : ℂ) ^ (k + 2) * semicircleMoment k := by
  have h1 : capInt ρ (Polynomial.X ^ k)
      = ((∫ y in (-ρ)..ρ, y ^ k * Real.sqrt (ρ ^ 2 - y ^ 2) : ℝ) : ℂ) := by
    rw [capInt, ← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp
  have h2 : (∫ x in (-2 : ℝ)..2, x ^ k * Real.sqrt (4 - x ^ 2))
      = 2 * π * ∫ x in (-2 : ℝ)..2, x ^ k * Semicircle.density x := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [Semicircle.density]
    field_simp
  rw [h1, integral_pow_sqrt_scaled hρ, h2, ← Semicircle.moment_eq]
  push_cast; ring

theorem expand_joukowski (k : ℕ) :
    (T 1 + T (-1) : L) ^ k * (1 - T 2) = ∑ i ∈ Finset.range (k + 1),
      (LaurentPolynomial.C ((k.choose i : ℕ) : ℂ) * T (2 * (i : ℤ) - k)
        - LaurentPolynomial.C ((k.choose i : ℕ) : ℂ) * T (2 * (i : ℤ) - k + 2)) := by
  rw [add_pow, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [T_pow, T_pow, ← T_add,
    show ((i : ℕ) : ℤ) * 1 + ((k - i : ℕ) : ℤ) * (-1) = 2 * (i : ℤ) - k by
      push_cast [Nat.cast_sub hik]; ring,
    T_add (2 * (i : ℤ) - k) 2, ← map_natCast (LaurentPolynomial.C (R := ℂ))]
  ring

theorem catalan_eq_sub (j : ℕ) :
    (catalan j : ℂ) = (Nat.choose (2 * j) j : ℂ) - if 1 ≤ j then (Nat.choose (2 * j) (j - 1) : ℂ)
      else 0 := by
  have hcat : ((j : ℂ) + 1) * (catalan j : ℂ) = (Nat.choose (2 * j) j : ℂ) := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom j
  have hj : ((j : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  rw [← mul_right_inj' hj, hcat]
  split_ifs with h1
  · obtain ⟨l, rfl⟩ : ∃ l, j = l + 1 := ⟨j - 1, by omega⟩
    have h := Nat.choose_succ_right_eq (2 * (l + 1)) l
    rw [show 2 * (l + 1) - l = l + 2 by omega] at h
    have h' : ((Nat.choose (2 * (l + 1)) (l + 1) : ℕ) : ℂ) * ((l : ℂ) + 1)
        = ((Nat.choose (2 * (l + 1)) l : ℕ) : ℂ) * ((l : ℂ) + 2) := by exact_mod_cast h
    simp only [Nat.add_sub_cancel]
    push_cast at h' ⊢
    linear_combination (-1 : ℂ) * h'
  · obtain rfl : j = 0 := by omega
    simp

/-- `CT[(z + z⁻¹)^k (1 - z²)]` is the `k`-th semicircle moment. -/
theorem ct_semicircle (k : ℕ) :
    ((T 1 + T (-1) : L) ^ k * (1 - T 2)).coeff 0 = semicircleMoment k := by
  have hsum : ∀ (s : Finset ℕ) (f : ℕ → L), (∑ i ∈ s, f i).coeff 0 = ∑ i ∈ s, (f i).coeff 0 := by
    intro s f
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        ← ih]
  have hsub : ∀ f g : L, (f - g).coeff 0 = f.coeff 0 - g.coeff 0 := fun f g => by simp
  rw [expand_joukowski, hsum]
  simp only [hsub, Laurent.ct_C_mul_T]
  rw [Finset.sum_sub_distrib]
  rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [show j + j = 2 * j by ring, semicircleMoment, ite_eq_left (dvd_mul_right 2 j),
      Nat.mul_div_cancel_left j two_pos, catalan_eq_sub]
    congr 1
    · rw [Finset.sum_eq_single j]
      · rw [ite_eq_left (by push_cast; ring)]
      · intro i _ hij
        rw [ite_eq_right (by push_cast; omega)]
      · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
    · split_ifs with hj
      · rw [Finset.sum_eq_single (j - 1)]
        · rw [ite_eq_left (by push_cast [Nat.cast_sub hj]; ring)]
        · intro i _ hij
          rw [ite_eq_right (by push_cast; omega)]
        · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
      · refine Finset.sum_eq_zero fun i _ => ?_
        rw [ite_eq_right (by push_cast; omega)]
  · rw [semicircleMoment, ite_eq_right (by omega)]
    rw [Finset.sum_eq_zero fun i _ => ite_eq_right (by push_cast; omega),
      Finset.sum_eq_zero fun i _ => ite_eq_right (by push_cast; omega), sub_zero]

theorem coeff_C_mul' (c : ℂ) (F : L) (n : ℤ) : (LaurentPolynomial.C c * F).coeff n = c * F.coeff n := by
  rw [← LaurentPolynomial.smul_eq_C_mul]; rfl

/-- `capInt ρ (y^k)` is `π` times a rational multiple of `ρ^{k+2}`. -/
theorem capInt_X_pow_rat {ρ : ℝ} (hρ : 0 < ρ) (k : ℕ) :
    ∃ c : ℚ, capInt ρ (Polynomial.X ^ k) = (π : ℂ) * (c : ℂ) * (ρ : ℂ) ^ (k + 2) := by
  refine ⟨2 * (1 / 2) ^ (k + 2) * (if 2 ∣ k then (catalan (k / 2) : ℚ) else 0), ?_⟩
  rw [capInt_X_pow hρ, semicircleMoment]
  split_ifs <;> push_cast <;> ring

theorem capInt_X_pow_odd {ρ : ℝ} (hρ : 0 < ρ) {k : ℕ} (hk : ¬ 2 ∣ k) :
    capInt ρ (Polynomial.X ^ k) = 0 := by
  rw [capInt_X_pow hρ, semicircleMoment, ite_eq_right hk, mul_zero]

/-- The Joukowski variable `Y = ρ (z + z⁻¹) / 2`. -/
def capY (ρ : ℝ) : L := LaurentPolynomial.C ((ρ : ℂ) / 2) * (T 1 + T (-1))

/-- **The cap integral as a constant term.** -/
theorem capInt_eq_ct {ρ : ℝ} (hρ : 0 < ρ) (p : Polynomial ℂ) :
    capInt ρ p = (π : ℂ) * (ρ : ℂ) ^ 2 / 2 * (Polynomial.aeval (capY ρ) p * (1 - T 2)).coeff 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [capInt_add, hp, hq, map_add, add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      mul_add]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, capInt_C_mul, capInt_X_pow hρ, map_mul, map_pow,
      Polynomial.aeval_C, Polynomial.aeval_X, ← LaurentPolynomial.C_eq_algebraMap, capY, mul_pow, ← map_pow,
      show ∀ x y z w : L, x * (y * z) * w = x * (y * (z * w)) from fun _ _ _ _ => by ring,
      coeff_C_mul', coeff_C_mul', ct_semicircle]
    push_cast; ring

/-- The polynomial `A` with `q(Y) = z^{-n} A(z)`, `n = deg q`. -/
def capA (ρ : ℝ) (q : Polynomial ℂ) : Polynomial ℂ :=
  ∑ i ∈ Finset.range (q.natDegree + 1), Polynomial.C (q.coeff i * ((ρ : ℂ) / 2) ^ i) *
    (Polynomial.X ^ (q.natDegree - i) * (Polynomial.X ^ 2 + Polynomial.C 1) ^ i)

theorem aeval_capY (ρ : ℝ) (q : Polynomial ℂ) :
    Polynomial.aeval (capY ρ) q = T (-(q.natDegree : ℤ)) * Polynomial.toLaurent (capA ρ q) := by
  rw [Polynomial.aeval_eq_sum_range, capA, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hin : i ≤ q.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hJ : (T 1 + T (-1) : L) = T (-1) * (T 2 + 1) := by
    rw [mul_add, mul_one, ← T_add]; norm_num
  have hT : (T (-1) : L) ^ i = T (-(q.natDegree : ℤ)) * T ((q.natDegree - i : ℕ) : ℤ) := by
    rw [T_pow, ← T_add]; congr 1; push_cast [Nat.cast_sub hin]; ring
  rw [capY, mul_pow, hJ, mul_pow, hT, LaurentPolynomial.smul_eq_C_mul]
  simp only [map_mul, map_pow, map_add, Polynomial.toLaurent_C, map_one,
    Polynomial.toLaurent_X, T_pow]
  push_cast
  ring_nf

theorem capA_coeff_zero {ρ : ℝ} (hρ : 0 < ρ) {q : Polynomial ℂ} (hq : q ≠ 0) :
    (capA ρ q).coeff 0 ≠ 0 := by
  rw [capA, Polynomial.finsetSum_coeff, Finset.sum_eq_single q.natDegree]
  · rw [Polynomial.coeff_C_mul, Nat.sub_self, pow_zero, one_mul, Polynomial.coeff_zero_eq_eval_zero]
    simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    have hρ' : (ρ : ℂ) / 2 ≠ 0 := by
      have : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
      exact div_ne_zero this two_ne_zero
    simp [Polynomial.leadingCoeff_ne_zero.2 hq, hρ']
  · intro i hi hne
    have hlt : i < q.natDegree := lt_of_le_of_ne (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) hne
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', ite_eq_right (by omega), mul_zero]
  · intro h; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self _)) h

theorem capA_natDegree {ρ : ℝ} (hρ : 0 < ρ) {q : Polynomial ℂ} (hq : 0 < q.natDegree) :
    q.natDegree < (capA ρ q).natDegree := by
  have hq0 : q ≠ 0 := by rintro rfl; simp at hq
  have hmon : (Polynomial.X ^ 2 + Polynomial.C (1 : ℂ)).Monic :=
    Polynomial.monic_X_pow_add_C 1 two_ne_zero
  have hdeg : ∀ i, ((Polynomial.X ^ 2 + Polynomial.C (1 : ℂ)) ^ i).natDegree = 2 * i := fun i => by
    rw [hmon.natDegree_pow, Polynomial.natDegree_X_pow_add_C]; ring
  have hc : (capA ρ q).coeff (2 * q.natDegree) ≠ 0 := by
    rw [capA, Polynomial.finsetSum_coeff, Finset.sum_eq_single q.natDegree]
    · rw [Polynomial.coeff_C_mul, Nat.sub_self, pow_zero, one_mul, ← hdeg,
        (hmon.pow _).coeff_natDegree, mul_one]
      have hρ' : (ρ : ℂ) / 2 ≠ 0 := by
        have : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
        exact div_ne_zero this two_ne_zero
      exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.2 hq0) (pow_ne_zero _ hρ')
    · intro i hi hne
      have hlt : i < q.natDegree := lt_of_le_of_ne (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) hne
      have hz : ((Polynomial.X ^ 2 + Polynomial.C (1 : ℂ)) ^ i).coeff
          (2 * q.natDegree - (q.natDegree - i)) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hdeg]; omega)
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', ite_eq_left (by omega), hz, mul_zero]
    · intro h; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self _)) h
  have := Polynomial.le_natDegree_of_ne_zero hc
  omega

theorem isAlgebraic_geom (a b : ℂ) :
    IsAlgebraic (Polynomial ℂ) (PowerSeries.mk fun m => a ^ m * b) := by
  have hmul : ((1 - Polynomial.C a * Polynomial.X : Polynomial ℂ) : ℂ⟦X⟧) *
      PowerSeries.mk (fun m => a ^ m * b) = ((Polynomial.C b : Polynomial ℂ) : ℂ⟦X⟧) := by
    ext n
    rcases n with _ | n
    · simp
    · rw [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C,
        Polynomial.coe_X, sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk, Polynomial.coe_C,
        PowerSeries.coeff_C, ite_eq_right (Nat.succ_ne_zero n), pow_succ]
      ring
  have h0 : ((1 - Polynomial.C a * Polynomial.X : Polynomial ℂ) : ℂ⟦X⟧) ≠ 0 := by
    intro h
    have := congrArg PowerSeries.constantCoeff h
    simp at this
  exact PS.alg_of_mul h0 (PS.alg_coe _) (hmul ▸ PS.alg_coe _)

/-- **The cap series is algebraic.** -/
theorem capInt_isAlgebraic {ρ : ℝ} (hρ : 0 < ρ) (q : Polynomial ℂ) :
    IsAlgebraic (Polynomial ℂ) (PowerSeries.mk fun m => capInt ρ (q ^ m)) := by
  rcases Nat.eq_zero_or_pos q.natDegree with hq | hq
  · rw [Polynomial.eq_C_of_natDegree_eq_zero hq]
    have h : ∀ m, capInt ρ (Polynomial.C (q.coeff 0) ^ m) = (q.coeff 0) ^ m * capInt ρ 1 := fun m => by
      rw [← map_pow, ← capInt_C_mul, mul_one]
    simp_rw [h]
    exact isAlgebraic_geom _ _
  · set c : ℂ := (π : ℂ) * (ρ : ℂ) ^ 2 / 2
    set P : L := T (-(q.natDegree : ℤ)) * Polynomial.toLaurent (capA ρ q)
    have hsub : ∀ f g : L, (f - g).coeff 0 = f.coeff 0 - g.coeff 0 := fun f g => by simp
    have hval : ∀ m, capInt ρ (q ^ m) = c * ((P ^ m).coeff 0 - (T 2 * P ^ m).coeff 0) := fun m => by
      rw [capInt_eq_ct hρ, map_pow, aeval_capY, mul_sub, mul_one, hsub, mul_comm (P ^ m)]
    have hser : (PowerSeries.mk fun m => capInt ρ (q ^ m)) = PowerSeries.C c *
        (PowerSeries.mk (Laurent.ctSeq P) - PowerSeries.mk fun m => (T 2 * P ^ m).coeff 0) := by
      ext m
      simp [hval, Laurent.ctSeq]
    rw [hser]
    have h1 := (Laurent.core q.natDegree (capA ρ q) hq
      (capA_coeff_zero hρ (by rintro rfl; simp at hq)) (capA_natDegree hρ hq)).1
    have h2 := Laurent.ct_two_isAlgebraic q.natDegree (capA ρ q)
    have h3 := PS.alg_coe (Polynomial.C c)
    rw [Polynomial.coe_C] at h3
    exact h3.mul (h1.sub h2)

end SemialgMoments.Stadium

end
