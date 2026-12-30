module

public import SemialgMoments.ThmE.Analytic.FamBound
public import SemialgMoments.PolyThms
public import SemialgMoments.New.ArithVarDefs
public import Mathlib.Algebra.Algebra.Field

/-!
# Lemma diagpres: diagonals as moments

For `R = P/Q` with `Q(0) = 1` and `ρ > 0` small, the diagonal coefficients `a_m` of `R` satisfy
`(2πi)^n a_m = Σ_ε ∫_{[0,1]^n} f_ε^m b_ε`, where `c(v) = (1+i(2v-1))/(1-i(2v-1))` runs over the
half circle `|x| = 1`, `Re x ≥ 0`, `f_ε(v) = ∏ (ρ ε_i c(v_i))⁻¹` and
`b_ε(v) = R(ρ ε c(v)) ∏ 4i/(1+(2v_i-1)²)`.

* `En`, `En_div`: Taylor series of `P/Q` in `n` variables sum to `P/Q` on a small polydisc.
* `halfCircle_integral`: `Σ_{ε=±1} ∫₀¹ (ρ ε c)^k · c'/c = 2πi δ_{k0}`.
* `diag_moment`: the identity above.
* `hasPres_diag`: for algebraic coefficients, `((2πi)^n a_m)_m` has a presentation of
  dimension `n`.
-/

@[expose] public section
noncomputable section

open Filter Topology Set Complex MeasureTheory Finset

namespace SemialgMoments.DiagPres

variable {n : ℕ}

/-! ### Taylor series in `n` variables -/

/-- The monomial `x^α`. -/
def monE (α : Fin n →₀ ℕ) (x : Fin n → ℂ) : ℂ := ∏ i, x i ^ α i

theorem monE_add (α β : Fin n →₀ ℕ) (x : Fin n → ℂ) :
    monE (α + β) x = monE α x * monE β x := by
  simp only [monE, Finsupp.add_apply, pow_add, Finset.prod_mul_distrib]

/-- The sum of a power series in `n` variables. -/
def En (g : MvPowerSeries (Fin n) ℂ) (x : Fin n → ℂ) : ℂ :=
  ∑' α, MvPowerSeries.coeff α g * monE α x

/-- Absolute convergence. -/
def ACn (g : MvPowerSeries (Fin n) ℂ) (x : Fin n → ℂ) : Prop :=
  Summable fun α => ‖MvPowerSeries.coeff α g * monE α x‖

theorem En_mul {g h : MvPowerSeries (Fin n) ℂ} {x : Fin n → ℂ} (hg : ACn g x) (hh : ACn h x) :
    En (g * h) x = En g x * En h x := by
  rw [En, En, En, hg.of_norm.tsum_mul_tsum_eq_tsum_sum_antidiagonal hh.of_norm
    (summable_mul_of_summable_norm hg hh)]
  refine tsum_congr fun α => ?_
  rw [MvPowerSeries.coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun kl hkl => ?_
  rw [← (Finset.HasAntidiagonal.mem_antidiagonal.1 hkl), monE_add]; ring

theorem En_coe (P : MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) :
    En (P : MvPowerSeries (Fin n) ℂ) x = MvPolynomial.eval x P := by
  rw [En, tsum_eq_sum (s := P.support) fun α hα => by
    rw [MvPolynomial.coeff_coe, MvPolynomial.notMem_support_iff.1 hα, zero_mul],
    MvPolynomial.eval_eq']
  rfl

theorem acn_coe (P : MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) :
    ACn (P : MvPowerSeries (Fin n) ℂ) x :=
  summable_of_ne_finset_zero (s := P.support) fun α hα => by
    rw [MvPolynomial.coeff_coe, MvPolynomial.notMem_support_iff.1 hα, zero_mul, norm_zero]

/-- Products of geometric series. -/
theorem summable_pi_pow : ∀ (n : ℕ) {r : ℝ}, 0 ≤ r → r < 1 →
    Summable fun a : Fin n → ℕ => ∏ i, r ^ a i
  | 0, r, _, _ => Summable.of_finite
  | n + 1, r, h0, h1 => by
    have hg : Summable fun k : ℕ => ‖r ^ k‖ := by
      simpa [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h0 _)] using
        summable_geometric_of_lt_one h0 h1
    have hrec := summable_pi_pow n h0 h1
    have hrec' : Summable fun a : Fin n → ℕ => ‖∏ i, r ^ a i‖ := by
      refine hrec.congr fun a => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun i _ => pow_nonneg h0 _)]
    have hp := summable_mul_of_summable_norm hg hrec'
    rw [← (Fin.consEquiv fun _ : Fin (n + 1) => ℕ).summable_iff]
    refine hp.congr fun p => ?_
    simp [Fin.consEquiv, Fin.prod_univ_succ]

theorem summable_deg_pow {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    Summable fun α : Fin n →₀ ℕ => r ^ Finsupp.degree α := by
  rw [← (Finsupp.equivFunOnFinite (α := Fin n) (M := ℕ)).symm.summable_iff]
  refine (summable_pi_pow n h0 h1).congr fun a => ?_
  simp only [Function.comp_apply, Finsupp.degree_eq_sum, Finset.prod_pow_eq_pow_sum]
  rfl

theorem norm_monE_le {x : Fin n → ℂ} {s : ℝ} (hx : ∀ i, ‖x i‖ ≤ s) (α : Fin n →₀ ℕ) :
    ‖monE α x‖ ≤ s ^ Finsupp.degree α := by
  rw [monE, norm_prod, Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
  gcongr with i
  rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hx i) _

theorem acn_of_bound {g : MvPowerSeries (Fin n) ℂ} {C K : ℝ} (hK : 0 ≤ K)
    (hC : ∀ α, ‖MvPowerSeries.coeff α g‖ ≤ C * K ^ Finsupp.degree α) {x : Fin n → ℂ} {s : ℝ}
    (hx : ∀ i, ‖x i‖ ≤ s) (hs0 : 0 ≤ s) (hs : s * K < 1) : ACn g x := by
  have hq : 0 ≤ s * K := mul_nonneg hs0 hK
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun α => ?_)
    ((summable_deg_pow hq hs).mul_left C)
  rw [norm_mul, mul_pow]
  have hC0 : 0 ≤ C := (norm_nonneg _).trans ((hC 0).trans (by simp))
  calc ‖MvPowerSeries.coeff α g‖ * ‖monE α x‖ ≤ C * K ^ Finsupp.degree α * s ^ Finsupp.degree α :=
        mul_le_mul (hC α) (norm_monE_le hx α) (norm_nonneg _) (by positivity)
    _ = C * (s ^ Finsupp.degree α * K ^ Finsupp.degree α) := by ring

/-- Coefficients of `P/Q`. -/
theorem norm_coeff_div_le (P Q : MvPolynomial (Fin n) ℂ) (hQ : MvPolynomial.constantCoeff Q = 1)
    (α : Fin n →₀ ℕ) :
    ‖MvPowerSeries.coeff α ((P : MvPowerSeries (Fin n) ℂ) * (Q : MvPowerSeries (Fin n) ℂ)⁻¹)‖ ≤
      ThmE.Analytic.l1 P * max 1 (ThmE.Analytic.l1 (1 - Q)) ^ Finsupp.degree α := by
  classical
  set K := max 1 (ThmE.Analytic.l1 (1 - Q))
  have hK1 : 1 ≤ K := le_max_left _ _
  rw [MvPowerSeries.coeff_mul]
  refine (norm_sum_le _ _).trans ?_
  have hb : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal α,
      ‖MvPowerSeries.coeff p.1 (P : MvPowerSeries (Fin n) ℂ) *
        MvPowerSeries.coeff p.2 ((Q : MvPowerSeries (Fin n) ℂ)⁻¹)‖ ≤
          ‖P.coeff p.1‖ * K ^ Finsupp.degree α := by
    intro p hp
    rw [norm_mul, MvPolynomial.coeff_coe]
    refine mul_le_mul_of_nonneg_left ((ThmE.Analytic.norm_coeff_inv_le Q hQ p.2).trans
      (pow_le_pow_right₀ hK1 ?_)) (norm_nonneg _)
    have hsum := congrArg Finsupp.degree (Finset.HasAntidiagonal.mem_antidiagonal.1 hp)
    rw [map_add] at hsum
    omega
  refine (Finset.sum_le_sum hb).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (ThmE.Analytic.sum_antidiag_le_l1 P α) (by positivity)

/-- **The Taylor series of `P/Q` sums to `P/Q`** on a small polydisc. -/
theorem En_div (P Q : MvPolynomial (Fin n) ℂ) (hQ : MvPolynomial.constantCoeff Q = 1)
    {x : Fin n → ℂ} {s : ℝ} (hx : ∀ i, ‖x i‖ ≤ s) (hs0 : 0 ≤ s)
    (hs : s * max 1 (ThmE.Analytic.l1 (1 - Q)) < 1) :
    MvPolynomial.eval x Q ≠ 0 ∧
      ACn ((P : MvPowerSeries (Fin n) ℂ) * (Q : MvPowerSeries (Fin n) ℂ)⁻¹) x ∧
      En ((P : MvPowerSeries (Fin n) ℂ) * (Q : MvPowerSeries (Fin n) ℂ)⁻¹) x =
        MvPolynomial.eval x P / MvPolynomial.eval x Q := by
  have hac : ACn ((Q : MvPowerSeries (Fin n) ℂ)⁻¹) x :=
    acn_of_bound (C := 1) (by positivity) (fun α => by
      rw [one_mul]; exact ThmE.Analytic.norm_coeff_inv_le Q hQ α) hx hs0 hs
  have hc1 : MvPowerSeries.constantCoeff (Q : MvPowerSeries (Fin n) ℂ) ≠ 0 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe,
      ← MvPolynomial.constantCoeff_eq, hQ]; exact one_ne_zero
  have h1 : MvPolynomial.eval x Q * En ((Q : MvPowerSeries (Fin n) ℂ)⁻¹) x = 1 := by
    rw [← En_coe, ← En_mul (acn_coe Q x) hac, MvPowerSeries.mul_inv_cancel _ hc1]
    rw [En, tsum_eq_single 0 fun α hα => by
      rw [MvPowerSeries.coeff_one, ite_eq_right hα, zero_mul]]
    simp [monE]
  have hQ0 : MvPolynomial.eval x Q ≠ 0 := left_ne_zero_of_mul_eq_one h1
  refine ⟨hQ0, acn_of_bound (ThmE.Analytic.l1_nonneg P |> fun _ => by positivity)
    (norm_coeff_div_le P Q hQ) hx hs0 hs, ?_⟩
  rw [En_mul (acn_coe P x) hac, En_coe, eq_div_iff hQ0, mul_assoc, mul_comm (En _ x), h1, mul_one]

/-! ### The half circle -/

/-- `c(v) = (1 + i(2v-1))/(1 - i(2v-1))`. -/
def cH (v : ℝ) : ℂ := (1 + I * (2 * v - 1)) / (1 - I * (2 * v - 1))

/-- `c'/c = 4i/(1+(2v-1)²)`. -/
def jH (v : ℝ) : ℂ := 4 * I / (1 + ((2 * v - 1 : ℝ) : ℂ) ^ 2)

theorem den_ne (v : ℝ) : (1 - I * (2 * v - 1) : ℂ) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this

theorem num_ne (v : ℝ) : (1 + I * (2 * v - 1) : ℂ) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this

theorem one_add_sq_ne (v : ℝ) : (1 + ((2 * v - 1 : ℝ) : ℂ) ^ 2 : ℂ) ≠ 0 := by
  rw [← ofReal_one, ← ofReal_pow, ← ofReal_add]
  exact_mod_cast (by positivity : (0 : ℝ) < 1 + (2 * v - 1) ^ 2).ne'

theorem numden (v : ℝ) :
    (1 + I * (2 * v - 1)) * (1 - I * (2 * v - 1)) = (1 + ((2 * v - 1 : ℝ) : ℂ) ^ 2 : ℂ) := by
  push_cast
  linear_combination (-(2 * (v : ℂ) - 1) ^ 2) * I_sq

theorem cH_ne (v : ℝ) : cH v ≠ 0 := div_ne_zero (num_ne v) (den_ne v)

theorem norm_cH (v : ℝ) : ‖cH v‖ = 1 := by
  have h : (1 - I * (2 * v - 1) : ℂ) = (starRingEnd ℂ) (1 + I * (2 * v - 1)) := by
    simp [map_sub, map_add, map_mul, conj_I, map_ofNat]
    ring
  rw [cH, norm_div, h, Complex.norm_conj, div_self]
  exact (norm_pos_iff.2 (num_ne v)).ne'

theorem norm_jH_le (v : ℝ) : ‖jH v‖ ≤ 4 := by
  rw [jH, ← ofReal_one, ← ofReal_pow, ← ofReal_add, norm_div, norm_mul, norm_I, mul_one,
    norm_real, Real.norm_of_nonneg (by positivity)]
  have : (4 : ℂ) = ((4 : ℝ) : ℂ) := by norm_num
  rw [this, norm_real, Real.norm_of_nonneg (by norm_num)]
  exact div_le_self (by norm_num) (by nlinarith)

theorem continuous_cH : Continuous cH := by
  unfold cH
  exact Continuous.div (by fun_prop) (by fun_prop) den_ne

theorem continuous_jH : Continuous jH := by
  unfold jH
  exact Continuous.div (by fun_prop) (by fun_prop) one_add_sq_ne

theorem hasDerivAt_cH (v : ℝ) : HasDerivAt cH (cH v * jH v) v := by
  have hN : HasDerivAt (fun v : ℝ => (1 + I * (2 * v - 1) : ℂ)) (I * (2 * 1)) v :=
    ((((hasDerivAt_id v).ofReal_comp.const_mul (2 : ℂ)).sub_const 1).const_mul I).const_add 1
      |>.congr_deriv (by simp)
  have hD : HasDerivAt (fun v : ℝ => (1 - I * (2 * v - 1) : ℂ)) (-(I * (2 * 1))) v :=
    ((((hasDerivAt_id v).ofReal_comp.const_mul (2 : ℂ)).sub_const 1).const_mul I).const_sub 1
      |>.congr_deriv (by simp)
  refine (hN.div hD (den_ne v)).congr_deriv ?_
  rw [cH, jH, ← numden v]
  field_simp [den_ne v, num_ne v]
  ring

theorem cH_one : cH 1 = I := by
  rw [cH, div_eq_iff (den_ne 1)]
  push_cast
  linear_combination I_sq

theorem cH_zero : cH 0 = -I := by
  rw [cH, div_eq_iff (den_ne 0)]
  push_cast
  linear_combination I_sq

/-- `sgn true = 1`, `sgn false = -1`. -/
def sgn (b : Bool) : ℂ := if b then 1 else -1

theorem sgn_ne (b : Bool) : sgn b ≠ 0 := by cases b <;> simp [sgn]

theorem norm_sgn (b : Bool) : ‖sgn b‖ = 1 := by cases b <;> simp [sgn]

theorem integral_jH : ∫ v in (0 : ℝ)..1, jH v = (Real.pi : ℂ) * I := by
  have hd : ∀ v ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun v : ℝ => (2 * I) * ((Real.arctan (2 * v - 1) : ℝ) : ℂ))
      (jH v) v := by
    intro v _
    have h := (((hasDerivAt_id v).const_mul 2).sub_const 1).arctan
    refine ((h.ofReal_comp).const_mul (2 * I)).congr_deriv ?_
    rw [jH]
    simp only [id]
    push_cast
    field_simp [one_add_sq_ne v]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (continuous_jH.intervalIntegrable _ _)]
  norm_num [Real.arctan_one, Real.arctan_neg]
  ring

theorem integral_cH_zpow {k : ℤ} (hk : k ≠ 0) :
    ∫ v in (0 : ℝ)..1, cH v ^ k * jH v = (I ^ k - (-I) ^ k) / k := by
  have hd : ∀ v ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun v : ℝ => cH v ^ k / k) (cH v ^ k * jH v) v := by
    intro v _
    have h := ((hasDerivAt_zpow k (cH v) (Or.inl (cH_ne v))).comp v (hasDerivAt_cH v)).div_const
      (k : ℂ)
    refine h.congr_deriv ?_
    have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
    rw [zpow_sub_one₀ (cH_ne v)]
    field_simp [cH_ne v]
  have hc : Continuous fun v => cH v ^ k * jH v :=
    (continuous_cH.zpow₀ k fun v => Or.inl (cH_ne v)).mul continuous_jH
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _), cH_one,
    cH_zero, sub_div]

/-- **The half circles.** -/
theorem halfCircle_integral (ρ : ℂ) (k : ℤ) :
    ∑ b : Bool, ∫ v in (0 : ℝ)..1, (ρ * sgn b * cH v) ^ k * jH v =
      if k = 0 then 2 * (Real.pi : ℂ) * I else 0 := by
  have e : ∀ b : Bool, ∫ v in (0 : ℝ)..1, (ρ * sgn b * cH v) ^ k * jH v =
      (ρ * sgn b) ^ k * ∫ v in (0 : ℝ)..1, cH v ^ k * jH v := by
    intro b
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun v _ => ?_
    simp only [mul_zpow]
    ring
  rw [Fintype.sum_bool, e true, e false]
  simp only [sgn, ite_true, Bool.false_eq_true, ite_false]
  split_ifs with hk
  · subst hk
    simp only [zpow_zero, one_mul, integral_jH]
    ring
  · rw [integral_cH_zpow hk, mul_zpow ρ, mul_zpow ρ, one_zpow]
    have hI : (-I) ^ k = (-1) ^ k * I ^ k := by rw [← mul_zpow, neg_one_mul]
    rw [hI]
    have hsq : ((-1 : ℂ) ^ k) ^ 2 = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]; norm_num
    linear_combination (-(ρ ^ k) * I ^ k / k) * hsq

/-! ### The torus -/

/-- The point `(ρ ε_i c(v_i))_i` of the torus. -/
def pt (ρ : ℂ) (ε : Fin n → Bool) (v : Fin n → ℝ) : Fin n → ℂ := fun i => ρ * sgn (ε i) * cH (v i)

/-- `f_ε(v) = ∏ (ρ ε_i c(v_i))⁻¹`. -/
def fE (ρ : ℂ) (ε : Fin n → Bool) (v : Fin n → ℝ) : ℂ := ∏ i, (pt ρ ε v i)⁻¹

/-- `∏ 4i/(1+(2v_i-1)²)`. -/
def jP (v : Fin n → ℝ) : ℂ := ∏ i, jH (v i)

/-- The diagonal index `(m, …, m)`. -/
def dg (m : ℕ) : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => m

theorem pt_ne {ρ : ℂ} (hρ : ρ ≠ 0) (ε : Fin n → Bool) (v : Fin n → ℝ) (i : Fin n) :
    pt ρ ε v i ≠ 0 :=
  mul_ne_zero (mul_ne_zero hρ (sgn_ne _)) (cH_ne _)

theorem norm_pt {ρ : ℝ} (hρ : 0 ≤ ρ) (ε : Fin n → Bool) (v : Fin n → ℝ) (i : Fin n) :
    ‖pt (ρ : ℂ) ε v i‖ = ρ := by
  rw [pt, norm_mul, norm_mul, norm_sgn, norm_cH, norm_real, Real.norm_of_nonneg hρ, mul_one,
    mul_one]

theorem continuous_pt (ρ : ℂ) (ε : Fin n → Bool) (i : Fin n) :
    Continuous fun v => pt ρ ε v i :=
  continuous_const.mul (continuous_cH.comp (continuous_apply i))

theorem integrand_eq {ρ : ℂ} (hρ : ρ ≠ 0) (ε : Fin n → Bool) (α : Fin n →₀ ℕ) (m : ℕ)
    (v : Fin n → ℝ) :
    fE ρ ε v ^ m * monE α (pt ρ ε v) * jP v =
      ∏ i, (ρ * sgn (ε i) * cH (v i)) ^ ((α i : ℤ) - m) * jH (v i) := by
  rw [fE, monE, jP, ← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h := pt_ne hρ ε v i
  rw [zpow_sub₀ (by exact h), zpow_natCast, zpow_natCast, inv_pow]
  simp only [pt]
  ring

/-- **Fubini on the cube.** -/
theorem integral_cube_prod (g : Fin n → ℝ → ℂ) :
    ∫ v in Icc (0 : Fin n → ℝ) 1, ∏ i, g i (v i) = ∏ i, ∫ v in (0 : ℝ)..1, g i v := by
  rw [← pi_univ_Icc, volume_pi, Measure.restrict_pi_pi]
  rw [integral_fintype_prod_eq_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
  rfl

theorem dg_iff (α : Fin n →₀ ℕ) (m : ℕ) : α = dg m ↔ ∀ i, (α i : ℤ) - m = 0 := by
  rw [Finsupp.ext_iff]
  refine forall_congr' fun i => ?_
  simp only [dg, Finsupp.equivFunOnFinite_symm_apply_apply]
  omega

/-- **Monomials on the torus.** -/
theorem torus_monE {ρ : ℂ} (hρ : ρ ≠ 0) (α : Fin n →₀ ℕ) (m : ℕ) :
    ∑ ε : Fin n → Bool, ∫ v in Icc (0 : Fin n → ℝ) 1, fE ρ ε v ^ m * monE α (pt ρ ε v) * jP v =
      if α = dg m then (2 * (Real.pi : ℂ) * I) ^ n else 0 := by
  classical
  have e1 : ∀ ε : Fin n → Bool,
      ∫ v in Icc (0 : Fin n → ℝ) 1, fE ρ ε v ^ m * monE α (pt ρ ε v) * jP v =
        ∏ i, ∫ v in (0 : ℝ)..1, (ρ * sgn (ε i) * cH v) ^ ((α i : ℤ) - m) * jH v := by
    intro ε
    simp_rw [integrand_eq hρ]
    exact integral_cube_prod (fun i x => (ρ * sgn (ε i) * cH x) ^ ((α i : ℤ) - m) * jH x)
  rw [Finset.sum_congr rfl fun ε _ => e1 ε]
  have h := Finset.sum_prod_piFinset (ι := Fin n) (s := (Finset.univ : Finset Bool))
    (fun i b => ∫ v in (0 : ℝ)..1, (ρ * sgn b * cH v) ^ ((α i : ℤ) - m) * jH v)
  rw [Fintype.piFinset_univ] at h
  rw [h]
  simp_rw [halfCircle_integral]
  rw [Finset.prod_ite_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp only [Finset.mem_univ, true_implies]
  exact if_congr (dg_iff α m).symm rfl rfl

/-! ### The diagonal as a moment -/

/-- `b_ε(v) = R(ρ ε c(v)) ∏ 4i/(1+(2v_i-1)²)`. -/
def bE (P Q : MvPolynomial (Fin n) ℂ) (ρ : ℂ) (ε : Fin n → Bool) (v : Fin n → ℝ) : ℂ :=
  MvPolynomial.eval (pt ρ ε v) P / MvPolynomial.eval (pt ρ ε v) Q * jP v

theorem norm_jP_le (v : Fin n → ℝ) : ‖jP v‖ ≤ 4 ^ n := by
  rw [jP, norm_prod]
  calc ∏ i, ‖jH (v i)‖ ≤ ∏ _i : Fin n, (4 : ℝ) := by
        gcongr with i; exact norm_jH_le _
    _ = 4 ^ n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem norm_fE {ρ : ℝ} (hρ : 0 ≤ ρ) (ε : Fin n → Bool) (v : Fin n → ℝ) :
    ‖fE (ρ : ℂ) ε v‖ = ρ⁻¹ ^ n := by
  rw [fE, norm_prod]
  simp_rw [norm_inv, norm_pt hρ]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **Lemma diagpres**, the identity `(2πi)^n a_{(m,…,m)} = Σ_ε ∫ f_ε^m b_ε`. -/
theorem diag_moment (P Q : MvPolynomial (Fin n) ℂ) (hQ : MvPolynomial.constantCoeff Q = 1)
    {ρ : ℝ} (hρ : 0 < ρ) (hρK : ρ * max 1 (ThmE.Analytic.l1 (1 - Q)) < 1) (m : ℕ) :
    ∑ ε : Fin n → Bool, ∫ v in Icc (0 : Fin n → ℝ) 1, fE (ρ : ℂ) ε v ^ m * bE P Q ρ ε v =
      (2 * (Real.pi : ℂ) * I) ^ n *
        MvPowerSeries.coeff (dg m) ((P : MvPowerSeries (Fin n) ℂ) * (Q : MvPowerSeries (Fin n) ℂ)⁻¹) := by
  classical
  set A := (P : MvPowerSeries (Fin n) ℂ) * (Q : MvPowerSeries (Fin n) ℂ)⁻¹ with hA
  set K := max 1 (ThmE.Analytic.l1 (1 - Q)) with hK
  have hK0 : 0 ≤ K := zero_le_one.trans (le_max_left _ _)
  have hρ0 : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hpt : ∀ (ε : Fin n → Bool) (v : Fin n → ℝ) (i : Fin n), ‖pt (ρ : ℂ) ε v i‖ ≤ ρ :=
    fun ε v i => (norm_pt hρ.le ε v i).le
  have : IsFiniteMeasure (volume.restrict (Icc (0 : Fin n → ℝ) 1)) :=
    isFiniteMeasure_restrict.2 isCompact_Icc.measure_lt_top.ne
  -- the dominating series
  set B : (Fin n →₀ ℕ) → ℝ := fun α => ‖MvPowerSeries.coeff α A‖ * ρ ^ Finsupp.degree α
  have hB : Summable B := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun α => ?_)
      ((summable_deg_pow (mul_nonneg hρ.le hK0) hρK).mul_left (ThmE.Analytic.l1 P))
    simp only [B]
    calc ‖MvPowerSeries.coeff α A‖ * ρ ^ Finsupp.degree α
        ≤ (ThmE.Analytic.l1 P * K ^ Finsupp.degree α) * ρ ^ Finsupp.degree α :=
          mul_le_mul_of_nonneg_right (norm_coeff_div_le P Q hQ α) (by positivity)
      _ = _ := by rw [mul_pow]; ring
  have hint : ∀ ε : Fin n → Bool, HasSum
      (fun α => MvPowerSeries.coeff α A *
        ∫ v in Icc (0 : Fin n → ℝ) 1, fE (ρ : ℂ) ε v ^ m * monE α (pt ρ ε v) * jP v)
      (∫ v in Icc (0 : Fin n → ℝ) 1, fE (ρ : ℂ) ε v ^ m * bE P Q ρ ε v) := by
    intro ε
    simp_rw [← integral_const_mul]
    have hcont : ∀ α, Continuous fun v =>
        MvPowerSeries.coeff α A * (fE (ρ : ℂ) ε v ^ m * monE α (pt ρ ε v) * jP v) := by
      intro α
      refine continuous_const.mul (((continuous_finsetProd _ fun i _ =>
        (continuous_pt _ ε i).inv₀ fun v => pt_ne hρ0 ε v i).pow m |>.mul
        (continuous_finsetProd _ fun i _ => (continuous_pt _ ε i).pow _)).mul
        (continuous_finsetProd _ fun i _ => continuous_jH.comp (continuous_apply i)))
    refine hasSum_integral_of_dominated_convergence
      (fun α _ => B α * (ρ⁻¹ ^ n) ^ m * 4 ^ n)
      (fun α => (hcont α).aestronglyMeasurable) (fun α => Eventually.of_forall fun v => ?_)
      (Eventually.of_forall fun v => (hB.mul_right _).mul_right _) (integrable_const _)
      (Eventually.of_forall fun v => ?_)
    · rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_fE hρ.le]
      have h1 := norm_monE_le (hpt ε v) α
      have h2 := norm_jP_le v
      simp only [B]
      calc ‖MvPowerSeries.coeff α A‖ * ((ρ⁻¹ ^ n) ^ m * ‖monE α (pt (ρ : ℂ) ε v)‖ * ‖jP v‖)
          ≤ ‖MvPowerSeries.coeff α A‖ * ((ρ⁻¹ ^ n) ^ m * ρ ^ Finsupp.degree α * 4 ^ n) := by
            gcongr
        _ = ‖MvPowerSeries.coeff α A‖ * ρ ^ Finsupp.degree α * (ρ⁻¹ ^ n) ^ m * 4 ^ n := by ring
    · obtain ⟨-, hac, hEn⟩ := En_div P Q hQ (hpt ε v) hρ.le hρK
      have hs := hac.of_norm.hasSum
      rw [show (∑' α, MvPowerSeries.coeff α A * monE α (pt (ρ : ℂ) ε v)) =
        En A (pt (ρ : ℂ) ε v) from rfl, hEn] at hs
      have := hs.mul_left (fE (ρ : ℂ) ε v ^ m) |>.mul_right (jP v)
      convert this using 1
      · funext α; ring
      · rw [bE]; ring
  have hsum := hasSum_sum (s := Finset.univ) fun ε _ => hint ε
  simp_rw [← Finset.mul_sum, torus_monE hρ0] at hsum
  have hsingle : HasSum (fun α => MvPowerSeries.coeff α A *
      if α = dg m then (2 * (Real.pi : ℂ) * I) ^ n else 0)
      (MvPowerSeries.coeff (dg m) A * (2 * (Real.pi : ℂ) * I) ^ n) := by
    convert hasSum_single (dg m) (f := fun α => MvPowerSeries.coeff α A *
      if α = dg m then (2 * (Real.pi : ℂ) * I) ^ n else 0) (fun β hβ => by simp [hβ]) using 1
    simp
  rw [hsum.unique hsingle, mul_comm]

/-! ### The presentation -/

section Pres

open OAI.NumberTheory.Transcendence

theorem isAlg_I : IsAlgebraic ℚ I :=
  ⟨Polynomial.X ^ 2 + 1, Polynomial.Monic.ne_zero (by monicity!), by simp⟩

theorem sa_const {X : Type*} [Geo.SACoord X] {z : ℂ} (h : IsAlgebraic ℚ z) :
    Geo.SA ∅ (fun _ : X => z) :=
  Geo.SA.const (Geo.SA.complex_alg h)

theorem sa_cH : Geo.SA ∅ cH := by
  have hI : Geo.SA ∅ (fun _ : ℝ => I) := sa_const isAlg_I
  unfold cH
  sadef

theorem sa_jH : Geo.SA ∅ jH := by
  have hI : Geo.SA ∅ (fun _ : ℝ => I) := sa_const isAlg_I
  unfold jH
  sadef

theorem sa_pt {ρ : ℂ} (hρ : IsAlgebraic ℚ ρ) (ε : Fin n → Bool) :
    Geo.SA ∅ (fun v : Fin n → ℝ => pt ρ ε v) := by
  have hc := sa_cH
  have hk : ∀ i, Geo.SA ∅ (fun _ : Fin n → ℝ => ρ * sgn (ε i)) := fun i =>
    sa_const (hρ.mul (by cases ε i <;> simp [sgn, isAlgebraic_one, isAlgebraic_one.neg]))
  refine Geo.SA.pi fun i => ?_
  simp only [pt]
  sadef

theorem sa_fE {ρ : ℂ} (hρ : IsAlgebraic ℚ ρ) (ε : Fin n → Bool) :
    Geo.SA ∅ (fun v : Fin n → ℝ => fE ρ ε v) := by
  have h := sa_pt hρ ε
  have hi : ∀ i, Geo.SA ∅ (fun v : Fin n → ℝ => pt ρ ε v i) := fun i =>
    (Geo.SA.pi_iff.1 h) i
  simp only [fE]
  sadef

theorem sa_bE {P Q : MvPolynomial (Fin n) ℂ} (hP : ∀ s, P.coeff s ∈ Problem26.KZ.Qbar)
    (hQ : ∀ s, Q.coeff s ∈ Problem26.KZ.Qbar) {ρ : ℂ} (hρ : IsAlgebraic ℚ ρ) (ε : Fin n → Bool) :
    Geo.SA ∅ (fun v : Fin n → ℝ => bE P Q ρ ε v) := by
  have h := sa_pt hρ ε
  have hP' := (Problem26.S1.sa_eval_poly fun s => mem_algebraicClosure_iff.1 (hP s)).comp h
  have hQ' := (Problem26.S1.sa_eval_poly fun s => mem_algebraicClosure_iff.1 (hQ s)).comp h
  have hj := sa_jH
  simp only [bE, jP]
  sadef

theorem continuous_bE {P Q : MvPolynomial (Fin n) ℂ} {ρ : ℂ} (ε : Fin n → Bool)
    (hQ : ∀ v, MvPolynomial.eval (pt ρ ε v) Q ≠ 0) : Continuous (bE P Q ρ ε) := by
  have hp : Continuous fun v => pt ρ ε v := continuous_pi fun i => continuous_pt ρ ε i
  exact (((MvPolynomial.continuous_eval P).comp hp).div ((MvPolynomial.continuous_eval Q).comp hp)
    hQ).mul (continuous_finsetProd _ fun i _ => continuous_jH.comp (continuous_apply i))

theorem continuous_fE {ρ : ℂ} (hρ : ρ ≠ 0) (ε : Fin n → Bool) : Continuous (fE ρ ε) :=
  continuous_finsetProd _ fun i _ => (continuous_pt ρ ε i).inv₀ fun v => pt_ne hρ ε v i

/-- **Lemma diagpres.** For algebraic coefficients the sequence `(2πi)^n a_{(m,…,m)}` of
scaled diagonal coefficients of `P/Q` has a presentation of dimension `n`. -/
theorem hasPres_diag (P Q : MvPolynomial (Fin n) ℂ) (hQ1 : MvPolynomial.constantCoeff Q = 1)
    (hP : ∀ s, P.coeff s ∈ Problem26.KZ.Qbar) (hQ : ∀ s, Q.coeff s ∈ Problem26.KZ.Qbar) :
    ArithVar.HasPres n (fun m => (2 * (Real.pi : ℂ) * I) ^ n *
      PowerSeries.coeff m (ThmE.Concrete.diagSeries n P Q)) := by
  classical
  set K := max 1 (ThmE.Analytic.l1 (1 - Q)) with hK
  set N₀ : ℕ := ⌈K⌉₊ + 1 with hN₀
  have hN0 : (0 : ℝ) < N₀ := by positivity
  set ρ : ℝ := 1 / N₀ with hρdef
  have hρ : 0 < ρ := by positivity
  have hρK : ρ * K < 1 := by
    rw [hρdef, one_div_mul_eq_div, div_lt_one hN0, hN₀]
    push_cast
    linarith [Nat.le_ceil K]
  have hρ0 : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hρa : IsAlgebraic ℚ (ρ : ℂ) := by
    have : (ρ : ℂ) = algebraMap ℚ ℂ (1 / N₀) := by rw [hρdef]; push_cast; rfl
    rw [this]; exact isAlgebraic_algebraMap _
  have hQne : ∀ ε v, MvPolynomial.eval (pt (ρ : ℂ) ε v) Q ≠ 0 := fun ε v =>
    (En_div P Q hQ1 (fun i => (norm_pt hρ.le ε v i).le) hρ.le hρK).1
  set e := (Fintype.equivFin (Fin n → Bool)).symm
  have hmul : ∀ (ε : Fin n → Bool) (m : ℕ),
      (fun x => fE (ρ : ℂ) ε x ^ m * (Set.Icc 0 1).indicator (bE P Q ρ ε) x) =
        (Set.Icc 0 1).indicator fun x => fE (ρ : ℂ) ε x ^ m * bE P Q ρ ε x := by
    intro ε m; ext x; by_cases hx : x ∈ Set.Icc (0 : Fin n → ℝ) 1 <;> simp [hx, Set.indicator]
  let pair : SemialgPair :=
    { r := Fintype.card (Fin n → Bool)
      N := fun _ => n
      f := fun i => fE (ρ : ℂ) (e i)
      g := fun i => (Set.Icc 0 1).indicator (bE P Q ρ (e i))
      semialg_f := fun i => semialgFun_iff.2 (sa_fE hρa (e i))
      semialg_g := fun i => semialgFun_iff.2 (by
        have h1 := sa_bE hP hQ hρa (e i)
        have h2 : (Set.Icc (0 : Fin n → ℝ) 1).indicator (bE P Q ρ (e i)) =
            fun x => if ∀ j, 0 ≤ x j ∧ x j ≤ 1 then bE P Q ρ (e i) x else 0 := by
          ext x
          simp only [indicator, Set.mem_Icc, Pi.le_def, ← forall_and, Pi.zero_apply, Pi.one_apply]
        rw [h2]; sadef)
      integrable := fun i m => by
        show Integrable (fun x => fE (ρ : ℂ) (e i) x ^ m * (Set.Icc 0 1).indicator (bE P Q ρ (e i)) x)
        rw [hmul, integrable_indicator_iff measurableSet_Icc]
        exact (((continuous_fE hρ0 _).pow m).mul (continuous_bE _ (hQne _))).continuousOn.integrableOn_compact
          isCompact_Icc }
  refine ⟨pair, fun _ => le_rfl, fun m => ?_⟩
  show ∑ i, ∫ x, fE (ρ : ℂ) (e i) x ^ m * (Set.Icc 0 1).indicator (bE P Q ρ (e i)) x = _
  simp_rw [hmul, integral_indicator measurableSet_Icc]
  rw [Equiv.sum_comp e (fun ε => ∫ x in Set.Icc (0 : Fin n → ℝ) 1, fE (ρ : ℂ) ε x ^ m * bE P Q ρ ε x),
    diag_moment P Q hQ1 hρ hρK m, ThmE.Concrete.diagSeries, PowerSeries.coeff_mk]
  rfl

end Pres

end SemialgMoments.DiagPres
