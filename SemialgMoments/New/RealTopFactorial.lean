module

public import SemialgMoments.New.RealTopLimits
public import SemialgMoments.New.RadialMoments
public import SemialgMoments.Inhom
public import Mathlib.Algebra.MvPolynomial.Funext

/-!
# The factorial functional: real top layer (bridge 5, Theorem 1.2)

`f = c R(x) + q(x, y)` with `R` real homogeneous of degree `d ≥ 1`, `c ≠ 0` and `deg q < d`.
`factorial_realTopAsymp`: the numbers `L(f^m) / (c^m (dm+a-1)!)` satisfy the asymptotic formula
`RealTopAsymp` for `P = R` and `G = q_{d-1}(τ, 0)/(d c)` on the simplex with `simplexMeasure`.
-/

set_option linter.unusedSectionVars false

open MeasureTheory MvPolynomial Filter Topology Finset
open scoped Nat

@[expose] public section
noncomputable section

namespace SemialgMoments

variable {a b : ℕ}

/-! ### Monomials in `x` and `y` -/

/-- The `x`-part of an exponent. -/
def xPart (s : Fin a ⊕ Fin b →₀ ℕ) : Fin a →₀ ℕ :=
  s.comapDomain Sum.inl Sum.inl_injective.injOn

/-- The `y`-part of an exponent. -/
def yPart (s : Fin a ⊕ Fin b →₀ ℕ) : Fin b →₀ ℕ :=
  s.comapDomain Sum.inr Sum.inr_injective.injOn

theorem xPart_apply (s : Fin a ⊕ Fin b →₀ ℕ) (i : Fin a) : xPart s i = s (Sum.inl i) := rfl

theorem yPart_apply (s : Fin a ⊕ Fin b →₀ ℕ) (j : Fin b) : yPart s j = s (Sum.inr j) := rfl

/-- The degree in `x`. -/
def xDeg (s : Fin a ⊕ Fin b →₀ ℕ) : ℕ := ∑ i, s (Sum.inl i)

/-- `∏ⱼ βⱼ!` for the `y`-part `β`. -/
def yFac (s : Fin a ⊕ Fin b →₀ ℕ) : ℕ := ∏ j, (s (Sum.inr j))!

theorem monomial_split (s : Fin a ⊕ Fin b →₀ ℕ) (c : ℂ) :
    monomial s c = rename Sum.inl (monomial (xPart s) c) * rename Sum.inr (monomial (yPart s) 1) := by
  rw [rename_monomial, rename_monomial, monomial_mul_monomial, mul_one]
  suffices h : s = Finsupp.mapDomain Sum.inl (xPart s) + Finsupp.mapDomain Sum.inr (yPart s) by
    rw [← h]
  refine Finsupp.ext (fun (v : Fin a ⊕ Fin b) => ?_)
  rcases v with i | j
  · rw [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
      Finsupp.mapDomain_of_notMem_range _ _ (by simp), add_zero, xPart_apply]
  · rw [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective Sum.inr_injective,
      Finsupp.mapDomain_of_notMem_range _ _ (by simp), zero_add, yPart_apply]

theorem degree_xPart (s : Fin a ⊕ Fin b →₀ ℕ) : (xPart s).degree = xDeg s := by
  rw [Finsupp.degree_eq_sum]; rfl

theorem xDeg_add_le {e : ℕ} {p : MvPolynomial (Fin a ⊕ Fin b) ℂ} (hp : p.totalDegree ≤ e)
    {s : Fin a ⊕ Fin b →₀ ℕ} (hs : s ∈ p.support) : xDeg s + ∑ j, s (Sum.inr j) ≤ e := by
  have h1 := (le_totalDegree hs).trans hp
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_sum_type] at h1

theorem yFac_le (s : Fin a ⊕ Fin b →₀ ℕ) : yFac s ≤ (∑ j, s (Sum.inr j))! :=
  Nat.le_of_dvd (Nat.factorial_pos _) (Nat.prod_factorial_dvd_factorial_sum _ _)

/-- `L(x^α y^β p(x)) = (e+|α|+a-1)! β! ∫_Δ p τ^α`. -/
theorem factorialL_monomial_mul {e : ℕ} (ha : 1 ≤ a) {p : MvPolynomial (Fin a) ℂ}
    (hp : p.IsHomogeneous e) (s : Fin a ⊕ Fin b →₀ ℕ) (c : ℂ) :
    factorialL _ (monomial s c * rename Sum.inl p) =
      c * ((((e + xDeg s + a - 1)! * yFac s : ℕ) : ℂ) *
        ∫ τ : simplex a, evalR p τ * ∏ i, (τ.1 i : ℂ) ^ s (Sum.inl i) ∂simplexMeasure a) := by
  have h1 : monomial s c * rename Sum.inl p =
      rename Sum.inl (p * monomial (xPart s) c) * rename Sum.inr (monomial (yPart s) 1) := by
    rw [monomial_split, map_mul]; ring
  have hh : (p * monomial (xPart s) c).IsHomogeneous (e + xDeg s) :=
    hp.mul (isHomogeneous_monomial _ (degree_xPart s))
  rw [h1, factorialL_mul_inl_inr, factorialL_monomial, factorialL_eq_simplex ha hh, one_mul]
  have h2 : ∀ τ : simplex a, evalR (p * monomial (xPart s) c) τ =
      c * (evalR p τ * ∏ i, (τ.1 i : ℂ) ^ s (Sum.inl i)) := fun τ => by
    rw [evalR, map_mul, ← evalR, ← evalR, evalR_monomial]
    simp only [xPart_apply]; ring
  simp only [h2, integral_const_mul, yFac, yPart_apply]
  push_cast; ring

/-! ### The expansion -/

/-- The weights. -/
def fcWeight (a d m K : ℕ) (s : Fin a ⊕ Fin b →₀ ℕ) : ℝ :=
  (m.choose K : ℝ) * (((d * (m - K) + xDeg s + a - 1)! : ℝ) * yFac s) / ((d * m + a - 1)! : ℝ)

/-- The test functions `τ^α`. -/
def fcMon (s : Fin a ⊕ Fin b →₀ ℕ) (τ : simplex a) : ℂ := ∏ i, (τ.1 i : ℂ) ^ s (Sum.inl i)

/-- `R` evaluated on the simplex. -/
def fcP (R : MvPolynomial (Fin a) ℝ) (τ : simplex a) : ℝ := eval τ.1 R

theorem evalR_map (R : MvPolynomial (Fin a) ℝ) (x : Fin a → ℝ) :
    evalR (map Complex.ofRealHom R) x = (eval x R : ℂ) := by
  rw [evalR, eval_map]
  induction R using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [eval₂_add, hp, hq]
  | mul_X p i hp => simp [eval₂_mul, hp]

theorem fc_expansion {d : ℕ} (ha : 1 ≤ a) {R : MvPolynomial (Fin a) ℝ} (hR : R.IsHomogeneous d)
    (q : MvPolynomial (Fin a ⊕ Fin b) ℂ) (m : ℕ) :
    factorialL _ ((rename Sum.inl (map Complex.ofRealHom R) + q) ^ m) / ((d * m + a - 1)! : ℂ) =
      ∑ K ∈ range (m + 1), ∑ s ∈ (q ^ K).support, AddMonoidAlgebra.coeff (q ^ K) s *
        (fcWeight a d m K s : ℂ) * ∫ τ, (fcP R τ : ℂ) ^ (m - K) * fcMon s τ ∂simplexMeasure a := by
  have hR' : (map Complex.ofRealHom R).IsHomogeneous d := hR.map _
  have hN : ((d * m + a - 1)! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  rw [add_comm, add_pow, map_sum, sum_div]
  refine sum_congr rfl fun K hK => ?_
  have hp := hR'.pow (m - K)
  conv_lhs => rw [(q ^ K).as_sum, sum_mul, sum_mul, map_sum, sum_div]
  refine sum_congr rfl fun s _ => ?_
  rw [mul_comm _ ((m.choose K : ℕ) : MvPolynomial _ ℂ), ← map_pow, ← nsmul_eq_mul,
    map_nsmul, factorialL_monomial_mul ha hp]
  have h1 : ∀ τ : simplex a, evalR (map Complex.ofRealHom R ^ (m - K)) τ *
      ∏ i, (τ.1 i : ℂ) ^ s (Sum.inl i) =
      (fcP R τ : ℂ) ^ (m - K) * ∏ i, (τ.1 i : ℂ) ^ s (Sum.inl i) := fun τ => by
    rw [evalR, map_pow, ← evalR, evalR_map]; rfl
  simp only [fcMon, h1, fcWeight]
  rw [nsmul_eq_mul]
  push_cast
  field_simp

/-! ### The top part of `q` -/

/-- The part of `q(x, 0)` of degree `n`. -/
def topPart (n : ℕ) (q : MvPolynomial (Fin a ⊕ Fin b) ℂ) : MvPolynomial (Fin a) ℂ :=
  ∑ s ∈ q.support with (xDeg s = n ∧ ∀ j, s (Sum.inr j) = 0),
    monomial (xPart s) (AddMonoidAlgebra.coeff q s)

/-- Substitution `x ↦ t τ`, `y ↦ 0`. -/
def radialSubst (τ : Fin a → ℝ) : MvPolynomial (Fin a ⊕ Fin b) ℂ →ₐ[ℂ] Polynomial ℂ :=
  aeval (Sum.elim (fun i => Polynomial.C (τ i : ℂ) * Polynomial.X) fun _ => 0)

theorem coeff_radialSubst_monomial (τ : Fin a → ℝ) (s : Fin a ⊕ Fin b →₀ ℕ) (c : ℂ) (n : ℕ) :
    (radialSubst τ (monomial s c)).coeff n =
      if xDeg s = n ∧ ∀ j, s (Sum.inr j) = 0 then c * ∏ i, (τ i : ℂ) ^ s (Sum.inl i) else 0 := by
  classical
  rw [radialSubst, aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, mul_pow, prod_mul_distrib, ← map_pow, ← map_prod,
    prod_pow_eq_pow_sum]
  by_cases hy : ∀ j, s (Sum.inr j) = 0
  · have : (0 : Polynomial ℂ) ^ ∑ j, s (Sum.inr j) = 1 := by
      rw [sum_eq_zero fun j _ => hy j, pow_zero]
    rw [this, mul_one, Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow]
    unfold xDeg
    by_cases hn : ∑ i, s (Sum.inl i) = n
    · simp [hn, hy]
    · simp [hn, Ne.symm hn]
  · push Not at hy
    obtain ⟨j, hj⟩ := hy
    have : (0 : Polynomial ℂ) ^ ∑ j, s (Sum.inr j) = 0 := by
      refine zero_pow fun h => hj ?_
      exact (sum_eq_zero_iff.1 h) j (mem_univ j)
    rw [this, mul_zero, mul_zero, Polynomial.coeff_zero]
    split_ifs with h
    · exact absurd (h.2 j) hj
    · rfl

theorem coeff_radialSubst (τ : Fin a → ℝ) (p : MvPolynomial (Fin a ⊕ Fin b) ℂ) (n : ℕ) :
    (radialSubst τ p).coeff n = ∑ s ∈ p.support with (xDeg s = n ∧ ∀ j, s (Sum.inr j) = 0),
      AddMonoidAlgebra.coeff p s * ∏ i, (τ i : ℂ) ^ s (Sum.inl i) := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum, Polynomial.finsetSum_coeff, sum_filter]
  simp only [coeff_radialSubst_monomial]

theorem evalR_topPart (n : ℕ) (p : MvPolynomial (Fin a ⊕ Fin b) ℂ) (τ : Fin a → ℝ) :
    evalR (topPart n p) τ = (radialSubst τ p).coeff n := by
  rw [coeff_radialSubst, topPart, evalR, map_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [← evalR, evalR_monomial]
  simp only [xPart_apply]

theorem natDegree_radialSubst {e : ℕ} {p : MvPolynomial (Fin a ⊕ Fin b) ℂ} (hp : p.totalDegree ≤ e)
    (τ : Fin a → ℝ) : (radialSubst τ p).natDegree ≤ e := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [coeff_radialSubst]
  refine sum_eq_zero fun s hs => ?_
  rw [mem_filter] at hs
  have := xDeg_add_le hp hs.1
  have h2 : (N : WithBot ℕ) ≤ e := by
    rw [← hs.2.1]; exact_mod_cast (Nat.le_add_right _ _).trans this
  exact absurd h2 (not_le.2 (by exact_mod_cast hN))

/-- The top part of `q^K` is the `K`-th power of the top part of `q`. -/
theorem evalR_topPart_pow {e : ℕ} {q : MvPolynomial (Fin a ⊕ Fin b) ℂ} (hq : q.totalDegree ≤ e)
    (K : ℕ) (τ : Fin a → ℝ) : evalR (topPart (K * e) (q ^ K)) τ = evalR (topPart e q) τ ^ K := by
  rw [evalR_topPart, evalR_topPart, map_pow, Polynomial.coeff_pow_of_natDegree_le
    (natDegree_radialSubst hq τ)]

/-! ### The weights -/

/-- The limits of the weights. -/
def fcLam (e K : ℕ) (s : Fin a ⊕ Fin b →₀ ℕ) : ℝ :=
  1 / (K ! : ℝ) * (yFac s * if K * e + K - xDeg s = K then (1 / ((e + 1 : ℕ) : ℝ)) ^ K else 0)

theorem totalDegree_pow_le {e : ℕ} {q : MvPolynomial (Fin a ⊕ Fin b) ℂ} (hq : q.totalDegree ≤ e)
    (K : ℕ) : (q ^ K).totalDegree ≤ K * e :=
  (totalDegree_pow _ _).trans (Nat.mul_le_mul_left K hq)

theorem fcWeight_nonneg (a d m K : ℕ) (s : Fin a ⊕ Fin b →₀ ℕ) : 0 ≤ fcWeight a d m K s := by
  unfold fcWeight; positivity

theorem fcWeight_le {e : ℕ} (ha : 1 ≤ a) {q : MvPolynomial (Fin a ⊕ Fin b) ℂ}
    (hq : q.totalDegree ≤ e) {m K : ℕ} (hK : K ≤ m) {s : Fin a ⊕ Fin b →₀ ℕ}
    (hs : s ∈ (q ^ K).support) : fcWeight a (e + 1) m K s ≤ 1 / (K ! : ℝ) :=
  inhom_weight_le ha hK (xDeg_add_le (totalDegree_pow_le hq K) hs) (yFac_le s)

theorem tendsto_fcWeight {e : ℕ} (ha : 1 ≤ a) {q : MvPolynomial (Fin a ⊕ Fin b) ℂ}
    (hq : q.totalDegree ≤ e) {K : ℕ} {s : Fin a ⊕ Fin b →₀ ℕ} (hs : s ∈ (q ^ K).support) :
    Tendsto (fun m => fcWeight a (e + 1) m K s) atTop (𝓝 (fcLam e K s)) := by
  have hdeg := xDeg_add_le (totalDegree_pow_le hq K) hs
  have h1 := ((tendsto_weight (a := a) (d := e + 1) (K := K) (T := K * e + K - xDeg s) ha
    (Nat.succ_pos e) (by omega)).const_mul (yFac s : ℝ)).const_mul (1 / (K ! : ℝ))
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop K] with m hm
  exact (inhom_weight_eq ha hm ((Nat.le_add_right _ _).trans hdeg)).symm

theorem fc_sum_lam {e : ℕ} {q : MvPolynomial (Fin a ⊕ Fin b) ℂ} (hq : q.totalDegree ≤ e) (K : ℕ)
    (τ : simplex a) :
    ∑ s ∈ (q ^ K).support, AddMonoidAlgebra.coeff (q ^ K) s * (fcLam e K s : ℂ) * fcMon s τ =
      (evalR (topPart e q) τ / ((e + 1 : ℕ) : ℂ)) ^ K / K ! := by
  rw [div_pow, ← evalR_topPart_pow hq, evalR_topPart, coeff_radialSubst, sum_filter,
    sum_div, sum_div]
  refine sum_congr rfl fun s hs => ?_
  have hdeg := xDeg_add_le (totalDegree_pow_le hq K) hs
  have hK : (K ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have he : (e : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero e
  by_cases h : xDeg s = K * e ∧ ∀ j, s (Sum.inr j) = 0
  · have h1 : yFac s = 1 := by simp [yFac, h.2]
    have h2 : K * e + K - xDeg s = K := by omega
    rw [fcLam, h1, fcMon]
    split_ifs
    push_cast
    rw [div_pow, one_pow]
    field_simp
  · have h2 : ¬ K * e + K - xDeg s = K := by
      intro h2
      refine h ⟨by omega, fun j => ?_⟩
      have : s (Sum.inr j) ≤ ∑ j, s (Sum.inr j) :=
        single_le_sum (f := fun j => s (Sum.inr j)) (fun _ _ => Nat.zero_le _) (mem_univ j)
      omega
    rw [fcLam]
    split_ifs
    rw [mul_zero, mul_zero, Complex.ofReal_zero, mul_zero, zero_mul, zero_div, zero_div]

theorem norm_fcMon_le (s : Fin a ⊕ Fin b →₀ ℕ) (τ : simplex a) : ‖fcMon s τ‖ ≤ 1 := by
  rw [fcMon, norm_prod]
  refine prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
  rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (τ.2.1 i)]
  exact pow_le_one₀ (τ.2.1 i) (simplex_le_one τ.2 i)

theorem continuous_fcP (R : MvPolynomial (Fin a) ℝ) : Continuous (fcP R) :=
  (MvPolynomial.continuous_eval R).comp continuous_subtype_val

theorem continuous_fcMon (s : Fin a ⊕ Fin b →₀ ℕ) : Continuous (fcMon (a := a) s) :=
  continuous_finsetProd _ fun i _ =>
    (Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_subtype_val)).pow _

/-- **Bridge 5, Theorem 1.2 (asymptotic form), normalised `c = 1`.** -/
theorem factorial_realTopAsymp_one {e : ℕ} (ha : 1 ≤ a) {R : MvPolynomial (Fin a) ℝ}
    (hR : R.IsHomogeneous (e + 1)) {q : MvPolynomial (Fin a ⊕ Fin b) ℂ} (hq : q.totalDegree ≤ e) :
    RealTopAsymp (simplexMeasure a) (fcP R)
      (fun τ => evalR (topPart e q) τ / ((e + 1 : ℕ) : ℂ))
      (fun m => factorialL _ ((rename Sum.inl (map Complex.ofRealHom R) + q) ^ m) /
        (((e + 1) * m + a - 1)! : ℂ)) := by
  intro r r' hr hrr hμ
  obtain ⟨MP, hMP⟩ := exists_abs_bound (continuous_fcP R)
  have hGc : Continuous fun τ : simplex a => evalR (topPart e q) τ / ((e + 1 : ℕ) : ℂ) :=
    ((continuous_evalR _).comp continuous_subtype_val).div_const _
  obtain ⟨MG, hMG⟩ := isCompact_univ.exists_bound_of_continuousOn hGc.continuousOn
  refine realTop_asymp (continuous_fcP R).measurable hMP hGc.measurable
    (fun x => hMG x (Set.mem_univ x)) (I := fun K => (q ^ K).support)
    (c := fun K s => AddMonoidAlgebra.coeff (q ^ K) s) (w := fun m K s => fcWeight a (e + 1) m K s)
    (lam := fun K s => fcLam e K s) (ψ := fcMon) (fun s => (continuous_fcMon s).measurable)
    norm_fcMon_le (A := l1 q) (C := 1) zero_le_one (fun K => l1_pow q K) ?_ ?_ ?_ ?_ hr hrr hμ
  · intro m K hK s hs
    rw [abs_of_nonneg (fcWeight_nonneg _ _ _ _ _)]
    exact fcWeight_le ha hq hK hs
  · intro K s hs
    exact tendsto_fcWeight ha hq hs
  · intro K τ
    exact fc_sum_lam hq K τ
  · intro m
    exact fc_expansion ha hR q m

end SemialgMoments

end
