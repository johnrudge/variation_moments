module

public import SemialgMoments.ThmE.Analytic.FamBound

/-!
# Evaluation of power series in two variables

`E2 g x y = ∑ coeff α g x^{α₀} y^{α₁}`. It is multiplicative under absolute convergence
(`E2_mul`), agrees with polynomial evaluation (`E2_coe`), and converges absolutely under geometric
coefficient bounds (`ac2_of_bound`). Hence the sum of the expansion of `P/Q` is `P/Q`
(`E2_div`).
-/

@[expose] public section
noncomputable section

open Filter Topology Set Metric
open scoped Classical

namespace SemialgMoments.ThmE.Furst

open SemialgMoments.ThmE.Analytic

/-- The monomial `x^{α₀} y^{α₁}`. -/
def mon2 (α : Fin 2 →₀ ℕ) (x y : ℂ) : ℂ := x ^ α 0 * y ^ α 1

theorem mon2_add (α β : Fin 2 →₀ ℕ) (x y : ℂ) : mon2 (α + β) x y = mon2 α x y * mon2 β x y := by
  simp only [mon2, Finsupp.add_apply, pow_add]; ring

/-- The sum of a power series in two variables. -/
def E2 (g : MvPowerSeries (Fin 2) ℂ) (x y : ℂ) : ℂ :=
  ∑' α, MvPowerSeries.coeff α g * mon2 α x y

/-- Absolute convergence. -/
def AC2 (g : MvPowerSeries (Fin 2) ℂ) (x y : ℂ) : Prop :=
  Summable fun α => ‖MvPowerSeries.coeff α g * mon2 α x y‖

theorem E2_mul {g h : MvPowerSeries (Fin 2) ℂ} {x y : ℂ} (hg : AC2 g x y) (hh : AC2 h x y) :
    E2 (g * h) x y = E2 g x y * E2 h x y := by
  rw [E2, E2, E2, hg.of_norm.tsum_mul_tsum_eq_tsum_sum_antidiagonal hh.of_norm
    (summable_mul_of_summable_norm hg hh)]
  refine tsum_congr fun α => ?_
  rw [MvPowerSeries.coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun kl hkl => ?_
  rw [← (Finset.HasAntidiagonal.mem_antidiagonal.1 hkl), mon2_add]; ring

theorem E2_coe (P : MvPolynomial (Fin 2) ℂ) (x y : ℂ) :
    E2 (P : MvPowerSeries (Fin 2) ℂ) x y = MvPolynomial.eval ![x, y] P := by
  rw [E2, tsum_eq_sum (s := P.support) fun α hα => by
    rw [MvPolynomial.coeff_coe, MvPolynomial.notMem_support_iff.1 hα, zero_mul],
    MvPolynomial.eval_eq']
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [MvPolynomial.coeff_coe, Fin.prod_univ_two]; rfl

theorem ac2_coe (P : MvPolynomial (Fin 2) ℂ) (x y : ℂ) : AC2 (P : MvPowerSeries (Fin 2) ℂ) x y :=
  summable_of_ne_finset_zero (s := P.support) fun α hα => by
    rw [MvPolynomial.coeff_coe, MvPolynomial.notMem_support_iff.1 hα, zero_mul, norm_zero]

/-- The equivalence `(Fin 2 →₀ ℕ) ≃ ℕ × ℕ`. -/
def e2 : (Fin 2 →₀ ℕ) ≃ ℕ × ℕ :=
  Finsupp.equivFunOnFinite.trans (piFinTwoEquiv fun _ => ℕ)

theorem e2_apply (α : Fin 2 →₀ ℕ) : e2 α = (α 0, α 1) := rfl

theorem ac2_of_bound {g : MvPowerSeries (Fin 2) ℂ} {C K : ℝ} (hK : 0 ≤ K)
    (hC : ∀ α, ‖MvPowerSeries.coeff α g‖ ≤ C * K ^ (α 0 + α 1)) {x y : ℂ} {s : ℝ}
    (hx : ‖x‖ ≤ s) (hy : ‖y‖ ≤ s) (hs : s * K < 1) : AC2 g x y := by
  have hs0 : 0 ≤ s := (norm_nonneg _).trans hx
  have hq : 0 ≤ s * K := mul_nonneg hs0 hK
  have hgeo : Summable fun n : ℕ => (s * K) ^ n := summable_geometric_of_lt_one hq hs
  have hprod : Summable fun p : ℕ × ℕ => (s * K) ^ p.1 * (s * K) ^ p.2 :=
    hgeo.mul_of_nonneg hgeo (fun _ => by positivity) (fun _ => by positivity)
  have hsum : Summable fun α : Fin 2 →₀ ℕ => C * ((s * K) ^ α 0 * (s * K) ^ α 1) :=
    ((e2.summable_iff (f := fun p : ℕ × ℕ => (s * K) ^ p.1 * (s * K) ^ p.2)).2 hprod).mul_left C
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun α => ?_) hsum
  rw [norm_mul, mon2, norm_mul, norm_pow, norm_pow]
  have hC0 : 0 ≤ C := (norm_nonneg _).trans ((hC 0).trans (by simp))
  calc ‖MvPowerSeries.coeff α g‖ * (‖x‖ ^ α 0 * ‖y‖ ^ α 1)
      ≤ C * K ^ (α 0 + α 1) * (s ^ α 0 * s ^ α 1) := by gcongr; exact hC α
    _ = C * ((s * K) ^ α 0 * (s * K) ^ α 1) := by rw [pow_add]; ring

theorem degree_fin2 (α : Fin 2 →₀ ℕ) : Finsupp.degree α = α 0 + α 1 := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]

/-- **The expansion of `P/Q` sums to `P/Q`.** -/
theorem E2_div (P Q : MvPolynomial (Fin 2) ℂ) (hQ : MvPolynomial.constantCoeff Q = 1) {x y : ℂ}
    {s : ℝ} (hx : ‖x‖ ≤ s) (hy : ‖y‖ ≤ s) (hs : s * max 1 (l1 (1 - Q)) < 1) :
    MvPolynomial.eval ![x, y] Q ≠ 0 ∧
      E2 ((P : MvPowerSeries (Fin 2) ℂ) * (Q : MvPowerSeries (Fin 2) ℂ)⁻¹) x y =
        MvPolynomial.eval ![x, y] P / MvPolynomial.eval ![x, y] Q := by
  have hac : AC2 ((Q : MvPowerSeries (Fin 2) ℂ)⁻¹) x y :=
    ac2_of_bound (C := 1) (by positivity) (fun α => by
      rw [one_mul, ← degree_fin2]; exact norm_coeff_inv_le Q hQ α) hx hy hs
  have hc1 : MvPowerSeries.constantCoeff (Q : MvPowerSeries (Fin 2) ℂ) ≠ 0 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe,
      ← MvPolynomial.constantCoeff_eq, hQ]; exact one_ne_zero
  have h1 : MvPolynomial.eval ![x, y] Q * E2 ((Q : MvPowerSeries (Fin 2) ℂ)⁻¹) x y = 1 := by
    rw [← E2_coe, ← E2_mul (ac2_coe Q x y) hac, MvPowerSeries.mul_inv_cancel _ hc1]
    rw [E2, tsum_eq_single 0 fun α hα => by
      rw [MvPowerSeries.coeff_one, ite_eq_right hα, zero_mul]]
    simp [mon2]
  have hQ0 : MvPolynomial.eval ![x, y] Q ≠ 0 := left_ne_zero_of_mul_eq_one h1
  refine ⟨hQ0, ?_⟩
  rw [E2_mul (ac2_coe P x y) hac, E2_coe, eq_div_iff hQ0, mul_assoc, mul_comm _ (MvPolynomial.eval _ Q),
    h1, mul_one]

end SemialgMoments.ThmE.Furst
