module

public import SemialgMoments.New.SASpan
public import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# Upper bound: `ζ(k) ∈ 𝒦_k ⊆ 𝒮_k`

For `k ≥ 2`,
`ζ(k) = ∫_{(0,1]^k} dx₁ ⋯ dx_k / (1 - x₁ ⋯ x_k)`,
a Kontsevich–Zagier integral in `k` variables: the domain is cut out by `x_i > 0`, `x_i - 1 ≤ 0`
and the integrand is `1 / (1 - ∏ X_i)`.  Proof: expand geometrically, apply monotone
convergence, and use Fubini for `∫ (∏ x_i)^n = (n+1)^{-k}`.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments.ZetaUpper

open MeasureTheory Set

variable {k : ℕ}

/-- The half-open unit cube `(0,1]^k`. -/
abbrev cube (k : ℕ) : Set (Fin k → ℝ) := univ.pi fun _ => Ioc (0 : ℝ) 1

/-- The product of the restricted measures on `(0,1]`. -/
abbrev μc (k : ℕ) : Measure (Fin k → ℝ) := Measure.pi fun _ => volume.restrict (Ioc (0 : ℝ) 1)

theorem measurableSet_cube : MeasurableSet (cube k) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioc

theorem restrict_cube : (volume : Measure (Fin k → ℝ)).restrict (cube k) = μc k := by
  rw [volume_pi]; exact Measure.restrict_pi_pi _ _

/-- The integrand `1 / (1 - x₁ ⋯ x_k)`. -/
def g (x : Fin k → ℝ) : ℝ := 1 / (1 - ∏ i, x i)

theorem measurable_g : Measurable (g (k := k)) := by
  unfold g; fun_prop

theorem integrable_prod_pow (n : ℕ) :
    Integrable (fun x : Fin k → ℝ => (∏ i, x i) ^ n) (μc k) := by
  simp_rw [← Finset.prod_pow]
  exact Integrable.fintype_prod (f := fun _ y => y ^ n)
    (fun _ => (continuous_pow n).integrableOn_Ioc)

theorem integral_prod_pow (n : ℕ) :
    ∫ x, (∏ i, x i) ^ n ∂(μc k) = (1 / ((n : ℝ) + 1)) ^ k := by
  simp_rw [← Finset.prod_pow]
  rw [integral_fintype_prod_eq_prod (f := fun _ y => y ^ n)]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [← intervalIntegral.integral_of_le zero_le_one, integral_pow]
  simp

/-- Almost every point of the cube has `0 ≤ ∏ x_i < 1` (for `k ≥ 1`). -/
theorem ae_prod_mem (hk : 1 ≤ k) :
    ∀ᵐ x ∂(μc k), 0 ≤ ∏ i, x i ∧ ∏ i, x i < 1 := by
  have h1 : ∀ᵐ x ∂(μc k), x ∈ cube k := by
    rw [← restrict_cube]; exact ae_restrict_mem measurableSet_cube
  have h2 : ∀ᵐ x ∂(μc k), x ⟨0, hk⟩ ≠ 1 := by
    rw [ae_iff]; push Not
    exact Measure.pi_hyperplane _ _ _
  filter_upwards [h1, h2] with x hx hx0
  simp only [mem_pi, mem_univ, mem_Ioc, true_implies] at hx
  refine ⟨Finset.prod_nonneg fun i _ => (hx i).1.le, ?_⟩
  have hlt : x ⟨0, hk⟩ < 1 := lt_of_le_of_ne (hx _).2 hx0
  calc ∏ i, x i = x ⟨0, hk⟩ * ∏ i ∈ Finset.univ.erase ⟨0, hk⟩, x i :=
        (Finset.mul_prod_erase _ _ (Finset.mem_univ _)).symm
    _ ≤ x ⟨0, hk⟩ * 1 := by
        gcongr
        · exact (hx _).1.le
        · exact Finset.prod_le_one₀ (fun i _ => (hx i).1.le) (fun i _ => (hx i).2)
    _ < 1 := by rw [mul_one]; exact hlt

theorem summable_terms (hk : 2 ≤ k) : Summable fun n : ℕ => (1 / ((n : ℝ) + 1)) ^ k := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by omega : 1 < k))
  refine h.congr fun n => ?_
  push_cast; rw [one_div, inv_pow]

/-- **The cube integral.**  `∫_{(0,1]^k} 1/(1 - ∏ x_i)` converges absolutely and equals
`∑ₙ (n+1)^{-k}`. -/
theorem integrable_and_integral (hk : 2 ≤ k) :
    Integrable g (μc k) ∧ ∫ x, g x ∂(μc k) = ∑' n : ℕ, (1 / ((n : ℝ) + 1)) ^ k := by
  have hae := ae_prod_mem (by omega : 1 ≤ k)
  have hS := summable_terms hk
  have hnn : 0 ≤ᵐ[μc k] g := by
    filter_upwards [hae] with x hx
    exact div_nonneg zero_le_one (by linarith [hx.2])
  have hlin : ∫⁻ x, ENNReal.ofReal (g x) ∂(μc k)
      = ENNReal.ofReal (∑' n : ℕ, (1 / ((n : ℝ) + 1)) ^ k) := by
    calc ∫⁻ x, ENNReal.ofReal (g x) ∂(μc k)
        = ∫⁻ x, ∑' n : ℕ, ENNReal.ofReal ((∏ i, x i) ^ n) ∂(μc k) := by
          refine lintegral_congr_ae ?_
          filter_upwards [hae] with x hx
          have hs := hasSum_geometric_of_lt_one hx.1 hx.2
          rw [g, one_div, ← hs.tsum_eq,
            ENNReal.ofReal_tsum_of_nonneg (fun n => pow_nonneg hx.1 n) hs.summable]
      _ = ∑' n : ℕ, ∫⁻ x, ENNReal.ofReal ((∏ i, x i) ^ n) ∂(μc k) :=
          lintegral_tsum fun n => (by fun_prop : Measurable fun x : Fin k → ℝ =>
            ENNReal.ofReal ((∏ i, x i) ^ n)).aemeasurable
      _ = ∑' n : ℕ, ENNReal.ofReal ((1 / ((n : ℝ) + 1)) ^ k) := by
          congr 1; funext n
          rw [← integral_prod_pow n]
          refine (ofReal_integral_eq_lintegral_ofReal (integrable_prod_pow n) ?_).symm
          filter_upwards [hae] with x hx using pow_nonneg hx.1 n
      _ = _ := (ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hS).symm
  have hint : Integrable g (μc k) :=
    ⟨measurable_g.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hnn).mpr (by rw [hlin]; exact ENNReal.ofReal_lt_top)⟩
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnn measurable_g.aestronglyMeasurable, hlin,
    ENNReal.toReal_ofReal (tsum_nonneg fun n => by positivity)]

theorem riemannZeta_eq_tsum (hk : 2 ≤ k) :
    riemannZeta k = ((∑' n : ℕ, (1 / ((n : ℝ) + 1)) ^ k : ℝ) : ℂ) := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simp; exact_mod_cast (by omega : 1 < k)),
    Complex.ofReal_tsum]
  congr 1; funext n
  push_cast
  rw [Complex.cpow_natCast, div_pow, one_pow]

/-! ## The KZ presentation -/

open Problem26.KZ

/-- The clause `x_i > 0, x_i - 1 ≤ 0` for all `i`. -/
def clause (k : ℕ) : List (MvPolynomial (Fin k) RealAlg × Bool) :=
  (List.finRange k).flatMap fun i => [(MvPolynomial.X i, true), (MvPolynomial.X i - 1, false)]

theorem domain_eq : Domain [clause k] = cube k := by
  ext x
  simp only [Domain, clause, SignCond, iUnion_iUnion_eq_left, mem_ofPred_eq,
    List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons, List.not_mem_nil, or_false,
    mem_pi, mem_univ, mem_Ioc, true_implies, forall_exists_index]
  constructor
  · intro h i
    have h1 := h _ i (Or.inl rfl)
    have h2 := h _ i (Or.inr rfl)
    simp [ev] at h1 h2
    exact ⟨h1, by linarith⟩
  · rintro h t i (rfl | rfl)
    · simpa [ev] using (h i).1
    · simpa [ev] using (h i).2

/-- The denominator `1 - X₁ ⋯ X_k`. -/
def Q (k : ℕ) : MvPolynomial (Fin k) RealAlg := 1 - ∏ i, MvPolynomial.X i

theorem ev_Q (x : Fin k → ℝ) : ev (Q k) x = 1 - ∏ i, x i := by
  simp [ev, Q, map_prod]

theorem Q_ne_zero (hk : 1 ≤ k) : Q k ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.eval (fun _ => (0 : RealAlg))) h
  simp only [Q, map_sub, map_one, map_prod, MvPolynomial.eval_X, map_zero] at this
  rw [Finset.prod_eq_zero (Finset.mem_univ ⟨0, hk⟩) rfl, sub_zero] at this
  exact one_ne_zero this

theorem isKZRealIn_zeta (hk : 2 ≤ k) :
    IsKZRealIn k (∑' n : ℕ, (1 / ((n : ℝ) + 1)) ^ k) := by
  obtain ⟨hint, hval⟩ := integrable_and_integral hk
  have hfun : (fun x : Fin k → ℝ => ev 1 x / ev (Q k) x) = g := by
    funext x; rw [ev_Q]; simp [g, ev]
  refine ⟨[clause k], 1, Q k, Q_ne_zero (by omega), ?_, ?_⟩
  · rw [hfun, domain_eq, IntegrableOn, restrict_cube]; exact hint
  · rw [hfun, domain_eq, restrict_cube]; exact hval

/-- **`ζ(k) ∈ 𝒦_k`** for `k ≥ 2`. -/
theorem riemannZeta_mem_kzSpan (hk : 2 ≤ k) : riemannZeta k ∈ kzSpan k := by
  rw [riemannZeta_eq_tsum hk]
  exact Submodule.subset_span ⟨_, ⟨k, le_rfl, isKZRealIn_zeta hk⟩, rfl⟩

/-- **`ζ(k) ∈ 𝒮_k`** for `k ≥ 2`. -/
theorem riemannZeta_mem_saSpan (hk : 2 ≤ k) : riemannZeta k ∈ saSpan k :=
  kzSpan_le_saSpan k (riemannZeta_mem_kzSpan hk)

end SemialgMoments.ZetaUpper
