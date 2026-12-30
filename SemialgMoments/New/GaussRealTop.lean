module

public import SemialgMoments.New.RealTopLimits
public import SemialgMoments.New.RadialMoments
public import SemialgMoments.New.GammaRatio
public import SemialgMoments.New.RealTopFactorial

/-!
# Gaussian integrals with a real top layer (bridge 5, Theorem 2.2)

`f = c R(x) + q(x)` with `R ∈ ℝ[x₁,…,x_n]` homogeneous of degree `d ≥ 2`, `c ≠ 0`, `q ∈ ℂ[x]` of
degree `≤ d - 2`, and `E(f) = ∫_{ℝ^n} f(x) exp(-|x|²) dx` (`gaussL`).
`gauss_realTopAsymp_one`: the asymptotic formula `RealTopAsymp` on the unit sphere with
`P = R` and `G = 2 q_{d-2}/d` (`q_{d-2}` the homogeneous part of degree `d - 2` of `q`).
-/

set_option linter.unusedSectionVars false

open MeasureTheory MvPolynomial Filter Topology Finset Metric
open scoped Nat

@[expose] public section
noncomputable section

namespace SemialgMoments

variable {n : ℕ}

instance (n : ℕ) : CompactSpace (eSphere n) :=
  isCompact_iff_compactSpace.1 (isCompact_sphere _ _)

/-! ### Homogeneous components of powers -/

/-- Substitution `x ↦ t x`. -/
def radialH (x : Fin n → ℝ) : MvPolynomial (Fin n) ℂ →ₐ[ℂ] Polynomial ℂ :=
  aeval fun i => Polynomial.C (x i : ℂ) * Polynomial.X

theorem coeff_radialH_monomial (x : Fin n → ℝ) (s : Fin n →₀ ℕ) (c : ℂ) (N : ℕ) :
    (radialH x (monomial s c)).coeff N =
      if s.degree = N then c * ∏ i, (x i : ℂ) ^ s i else 0 := by
  rw [radialH, aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [mul_pow, prod_mul_distrib, ← map_pow, ← map_prod, prod_pow_eq_pow_sum]
  rw [Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
    ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow, Finsupp.degree_eq_sum]
  by_cases h : ∑ i, s i = N
  · simp [h]
  · simp [h, Ne.symm h]

theorem evalR_homogeneousComponent (N : ℕ) (p : MvPolynomial (Fin n) ℂ) (x : Fin n → ℝ) :
    evalR (homogeneousComponent N p) x = (radialH x p).coeff N := by
  rw [homogeneousComponent_apply, evalR, map_sum, sum_filter]
  conv_rhs => rw [p.as_sum, map_sum, Polynomial.finsetSum_coeff]
  refine sum_congr rfl fun s _ => ?_
  rw [coeff_radialH_monomial, ← evalR, evalR_monomial]

theorem natDegree_radialH {e : ℕ} {p : MvPolynomial (Fin n) ℂ} (hp : p.totalDegree ≤ e)
    (x : Fin n → ℝ) : (radialH x p).natDegree ≤ e := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [← evalR_homogeneousComponent, homogeneousComponent_eq_zero, evalR, map_zero]
  exact lt_of_le_of_lt hp (by exact_mod_cast hN)

theorem evalR_homogeneousComponent_pow {e : ℕ} {q : MvPolynomial (Fin n) ℂ}
    (hq : q.totalDegree ≤ e) (K : ℕ) (x : Fin n → ℝ) :
    evalR (homogeneousComponent (K * e) (q ^ K)) x = evalR (homogeneousComponent e q) x ^ K := by
  rw [evalR_homogeneousComponent, evalR_homogeneousComponent, map_pow,
    Polynomial.coeff_pow_of_natDegree_le (natDegree_radialH hq x)]

theorem totalDegree_pow_le' {e : ℕ} {q : MvPolynomial (Fin n) ℂ} (hq : q.totalDegree ≤ e) (K : ℕ) :
    (q ^ K).totalDegree ≤ K * e :=
  (totalDegree_pow _ _).trans (Nat.mul_le_mul_left K hq)

/-! ### The expansion -/

/-- `R` on the sphere. -/
def gP (R : MvPolynomial (Fin n) ℝ) (ω : eSphere n) : ℝ := eval (WithLp.ofLp (ω : EuclideanSpace ℝ (Fin n))) R

/-- `ω^s` on the sphere. -/
def gMon (s : Fin n →₀ ℕ) (ω : eSphere n) : ℂ :=
  ∏ i, ((WithLp.ofLp (ω : EuclideanSpace ℝ (Fin n)) i : ℝ) : ℂ) ^ s i

/-- The normalisation `Γ((dm+n)/2)/2`. -/
def gNorm (n d m : ℕ) : ℝ := Real.Gamma (((d * m + n : ℕ) : ℝ) / 2) / 2

theorem gNorm_pos (hn : 1 ≤ n) (d m : ℕ) : 0 < gNorm n d m := by
  unfold gNorm
  have : (1 : ℝ) ≤ ((d * m + n : ℕ) : ℝ) := by exact_mod_cast (by omega)
  have := Real.Gamma_pos_of_pos (show (0 : ℝ) < ((d * m + n : ℕ) : ℝ) / 2 by linarith)
  positivity

theorem gauss_expansion {d : ℕ} (hn : 1 ≤ n) {R : MvPolynomial (Fin n) ℝ} (hR : R.IsHomogeneous d)
    (q : MvPolynomial (Fin n) ℂ) (m : ℕ) :
    gaussL n ((map Complex.ofRealHom R + q) ^ m) / (gNorm n d m : ℂ) =
      ∑ K ∈ range (m + 1), ∑ s ∈ (q ^ K).support, AddMonoidAlgebra.coeff (q ^ K) s *
        (gWeight n d m K s.degree : ℂ) * ∫ ω, (gP R ω : ℂ) ^ (m - K) * gMon s ω ∂eSphereMeasure n := by
  have hR' : (map Complex.ofRealHom R).IsHomogeneous d := hR.map _
  have hN : (gNorm n d m : ℂ) ≠ 0 := by exact_mod_cast (gNorm_pos hn d m).ne'
  have e1 : (map Complex.ofRealHom R + q) ^ m = ∑ K ∈ range (m + 1), ∑ s ∈ (q ^ K).support,
      C (AddMonoidAlgebra.coeff (q ^ K) s * (m.choose K : ℂ)) *
        (monomial s 1 * map Complex.ofRealHom R ^ (m - K)) := by
    rw [add_comm, add_pow]
    refine sum_congr rfl fun K _ => ?_
    conv_lhs => rw [(q ^ K).as_sum]
    rw [sum_mul, sum_mul]
    refine sum_congr rfl fun s _ => ?_
    rw [C_mul, ← map_natCast (C : ℂ →+* MvPolynomial (Fin n) ℂ),
      show monomial s (AddMonoidAlgebra.coeff (q ^ K) s) =
        C (AddMonoidAlgebra.coeff (q ^ K) s) * monomial s 1 by rw [C_mul_monomial, mul_one]]
    ring
  rw [e1, gaussL_sum, sum_div]
  refine sum_congr rfl fun K _ => ?_
  rw [gaussL_sum, sum_div]
  refine sum_congr rfl fun s _ => ?_
  have hh : (monomial s (1 : ℂ) * map Complex.ofRealHom R ^ (m - K)).IsHomogeneous
      (s.degree + d * (m - K)) := by
    have := (isHomogeneous_monomial (1 : ℂ) (n := s.degree) rfl).mul (hR'.pow (m - K))
    convert this using 1
  rw [gaussL_C_mul, gaussL_eq_sphere hn hh]
  have h1 : ∀ ω : eSphere n, evalR (monomial s 1 * map Complex.ofRealHom R ^ (m - K))
      (WithLp.ofLp (ω : EuclideanSpace ℝ (Fin n))) = (gP R ω : ℂ) ^ (m - K) * gMon s ω := by
    intro ω
    rw [evalR, map_mul, map_pow, ← evalR, ← evalR, evalR_monomial, evalR_map, gMon, gP]
    ring
  simp only [h1]
  have h2 : (((s.degree + d * (m - K) : ℕ) : ℝ) + n) / 2 = ((d * (m - K) + s.degree + n : ℕ) : ℝ) / 2 := by
    push_cast; ring
  rw [h2, gWeight, gNorm]
  have h3 : Real.Gamma (((d * m + n : ℕ) : ℝ) / 2) ≠ 0 := by
    have : (1 : ℝ) ≤ ((d * m + n : ℕ) : ℝ) := by exact_mod_cast (by omega)
    exact (Real.Gamma_pos_of_pos (by linarith)).ne'
  push_cast
  field_simp

theorem degree_le_of_mem {e : ℕ} {p : MvPolynomial (Fin n) ℂ} (hp : p.totalDegree ≤ e)
    {s : Fin n →₀ ℕ} (hs : s ∈ p.support) : s.degree ≤ e := by
  refine le_trans (le_of_eq ?_) ((le_totalDegree hs).trans hp)
  rw [Finsupp.degree_eq_sum, Finsupp.sum_fintype _ _ (fun _ => rfl)]

theorem norm_gMon_le (s : Fin n →₀ ℕ) (ω : eSphere n) : ‖gMon s ω‖ ≤ 1 := by
  rw [gMon, norm_prod]
  refine prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
  rw [norm_pow, Complex.norm_real]
  refine pow_le_one₀ (norm_nonneg _) ?_
  have h1 := PiLp.norm_apply_le (ω : EuclideanSpace ℝ (Fin n)) i
  rwa [norm_eq_of_mem_sphere ω] at h1

theorem continuous_gP (R : MvPolynomial (Fin n) ℝ) : Continuous (gP R) :=
  (MvPolynomial.continuous_eval R).comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)

theorem continuous_gMon (s : Fin n →₀ ℕ) : Continuous (gMon (n := n) s) :=
  continuous_finsetProd _ fun i _ => (Complex.continuous_ofReal.comp ((continuous_apply i).comp
    ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val))).pow _

theorem continuous_evalR_sphere (p : MvPolynomial (Fin n) ℂ) :
    Continuous fun ω : eSphere n => evalR p (WithLp.ofLp (ω : EuclideanSpace ℝ (Fin n))) :=
  (continuous_evalR p).comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)

/-- **Bridge 5, Theorem 2.2 (asymptotic form), normalised `c = 1`.** -/
theorem gauss_realTopAsymp_one {e : ℕ} (hn : 1 ≤ n) {R : MvPolynomial (Fin n) ℝ}
    (hR : R.IsHomogeneous (e + 2)) {q : MvPolynomial (Fin n) ℂ} (hq : q.totalDegree ≤ e) :
    RealTopAsymp (eSphereMeasure n) (gP R)
      (fun ω => 2 * evalR (homogeneousComponent e q) (WithLp.ofLp (ω : EuclideanSpace ℝ (Fin n))) /
        ((e + 2 : ℕ) : ℂ))
      (fun m => gaussL n ((map Complex.ofRealHom R + q) ^ m) / (gNorm n (e + 2) m : ℂ)) := by
  intro r r' hr hrr hμ
  obtain ⟨MP, hMP⟩ := exists_abs_bound (continuous_gP R)
  have hGc : Continuous fun ω : eSphere n =>
      2 * evalR (homogeneousComponent e q) (WithLp.ofLp (ω : EuclideanSpace ℝ (Fin n))) /
        ((e + 2 : ℕ) : ℂ) :=
    (continuous_const.mul (continuous_evalR_sphere _)).div_const _
  obtain ⟨MG, hMG⟩ := isCompact_univ.exists_bound_of_continuousOn hGc.continuousOn
  obtain ⟨Cg, hCg1, hCg⟩ := exists_Gamma_ratio_le
  have h2K : ∀ K : ℕ, (2 : ℝ) ^ K ≠ 0 := fun K => pow_ne_zero _ two_ne_zero
  refine realTop_asymp (continuous_gP R).measurable hMP hGc.measurable
    (fun x => hMG x (Set.mem_univ x)) (I := fun K => (q ^ K).support)
    (c := fun K s => AddMonoidAlgebra.coeff (q ^ K) s * 2 ^ K)
    (w := fun m K s => gWeight n (e + 2) m K s.degree / 2 ^ K)
    (lam := fun K s => 1 / (K ! : ℝ) * ((2 / ((e + 2 : ℕ) : ℝ)) ^ K *
      if s.degree = K * e then 1 else 0) / 2 ^ K) (ψ := gMon)
    (fun s => (continuous_gMon s).measurable)
    norm_gMon_le (A := 2 * l1 q) (C := Cg) (by linarith) (fun K => ?_) ?_ ?_ ?_ ?_ hr hrr hμ
  · calc ∑ s ∈ (q ^ K).support, ‖AddMonoidAlgebra.coeff (q ^ K) s * 2 ^ K‖
        = 2 ^ K * l1 (q ^ K) := by
          rw [l1, mul_sum]
          refine sum_congr rfl fun s _ => ?_
          rw [norm_mul, norm_pow, Complex.norm_ofNat, mul_comm]
      _ ≤ 2 ^ K * l1 q ^ K := by gcongr; exact l1_pow q K
      _ = _ := by ring
  · intro m K hK s hs
    have hw0 := gWeight_nonneg n (e + 2) m K s.degree hn
    rw [abs_of_nonneg (div_nonneg hw0 (by positivity)), div_le_iff₀ (by positivity)]
    calc _ ≤ Cg * 2 ^ K / K ! :=
          gWeight_le hn hK (degree_le_of_mem (totalDegree_pow_le' hq K) hs) hCg
      _ = _ := by ring
  · intro K s hs
    exact (tendsto_gWeight hn (degree_le_of_mem (totalDegree_pow_le' hq K) hs)).div_const _
  · intro K ω
    have h1 := evalR_homogeneousComponent_pow hq K (WithLp.ofLp (ω : EuclideanSpace ℝ (Fin n)))
    rw [homogeneousComponent_apply, evalR, map_sum, sum_filter] at h1
    rw [show ∀ X E : ℂ, (2 * X / E) ^ K / (K ! : ℂ) = (2 / E) ^ K / K ! * X ^ K from
      fun X E => by ring, ← h1, mul_sum]
    refine sum_congr rfl fun s hs => ?_
    rw [← evalR, evalR_monomial, gMon]
    have hK : (K ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have he : (e : ℂ) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (e + 1)
    split_ifs with h
    · push_cast
      field_simp
    · push_cast
      simp
  · intro m
    rw [gauss_expansion hn hR q m]
    refine sum_congr rfl fun K _ => sum_congr rfl fun s _ => ?_
    push_cast
    field_simp

end SemialgMoments

end
