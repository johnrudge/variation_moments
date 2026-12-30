module

public import SemialgMoments.New.PathMinors
public import SemialgMoments.New.CauchyAlgebraic
public import SemialgMoments.New.ConseqBase

/-!
# The analytic path argument for the disc-to-square family (survey, Proposition 7.6)

`New/PathMinors.lean` proves the path argument for an abstract analytic path of moment tables.
This file specialises it to the survey's family `pathDomain u` (defined in `New/Transform.lean`).

* `isAlgebraic_mk_of_algebraicAtInfty`: if the transform `H(s) = ∫ dA/(s - f)` is algebraic near
  infinity, the formal moment series is algebraic over `ℂ[t]`.
* `exists_noConst_of_algebraicAtInfty`: removing the constant term.  The survey's substitution
  `G_{f+c}(t) = (1-ct)⁻¹ G_f(t/(1-ct))` is, for `H`, the translation `H_{f+c}(s) = H_f(s-c)`.
* `square_transcendental`: at `u = 1` the domain is the square `(-1,1)²`, where every nonconstant
  polynomial has a transcendental moment series (Theorem 1.10(ii), survey `th:poly`).
* `tendsto_domTable_pathDomain`: the moments tend to those of the square as `u → 1⁻`.
* `momSeries_domTable_smul`: rescaling the domain.
* `analyticPathStatement_of_analytic_moments`: Proposition 7.6, given that the moments are
  analytic in `u`.  That last input is proved in `New/PathAnalytic.lean`.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments.Path

open MeasureTheory Filter Topology MvPolynomial SemialgMoments.PSEval

/-! ### From an algebraic transform to an algebraic moment series

For a finite measure `ν` and a bounded function `g`, the transform `H(s) = ∫ dν/(s - g)` is
`Σ_m M_m s^{-m-1}` for large `s`, with `M_m = ∫ g^m dν`.  If `H` is algebraic over `ℂ(s)` near
infinity then the formal series `Σ_m M_m t^m` is algebraic over `ℂ[t]`. -/

section Bridge

variable {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν] {g : α → ℂ} {R : ℝ}

theorem hasSum_resolvent (hR : 0 ≤ R) (hg : AEStronglyMeasurable g ν)
    (hb : ∀ᵐ x ∂ν, ‖g x‖ ≤ R) {s : ℂ} (hs : R < ‖s‖) :
    HasSum (fun m => (∫ x, g x ^ m ∂ν) * s⁻¹ ^ (m + 1)) (∫ x, (s - g x)⁻¹ ∂ν) := by
  have hs0 : s ≠ 0 := by
    intro h; rw [h, norm_zero] at hs; linarith
  have hsn : (0 : ℝ) < ‖s‖ := lt_of_le_of_lt hR hs
  have hinv : ‖s⁻¹‖ = ‖s‖⁻¹ := norm_inv s
  set F : ℕ → α → ℂ := fun m x => g x ^ m * s⁻¹ ^ (m + 1) with hF
  have hFb : ∀ m, ∀ᵐ x ∂ν, ‖F m x‖ ≤ R ^ m * ‖s⁻¹‖ ^ (m + 1) := by
    intro m
    filter_upwards [hb] with x hx
    simp only [hF, norm_mul, norm_pow]
    gcongr
  have hint : ∀ m, Integrable (F m) ν := fun m =>
    Integrable.of_bound ((hg.pow m).mul_const _) _ (hFb m)
  have hq0 : 0 ≤ R * ‖s⁻¹‖ := by rw [hinv]; positivity
  have hq1 : R * ‖s⁻¹‖ < 1 := by
    rw [hinv, ← div_eq_mul_inv]
    exact (div_lt_one hsn).mpr hs
  have hbd : ∀ m, ∫ x, ‖F m x‖ ∂ν ≤ (‖s⁻¹‖ * ν.real Set.univ) * (R * ‖s⁻¹‖) ^ m := by
    intro m
    calc ∫ x, ‖F m x‖ ∂ν ≤ ∫ _x : α, R ^ m * ‖s⁻¹‖ ^ (m + 1) ∂ν :=
          integral_mono_ae (hint m).norm (integrable_const _) (hFb m)
      _ = R ^ m * ‖s⁻¹‖ ^ (m + 1) * ν.real Set.univ := by
          rw [integral_const, smul_eq_mul]; ring
      _ = (‖s⁻¹‖ * ν.real Set.univ) * (R * ‖s⁻¹‖) ^ m := by rw [mul_pow, pow_succ]; ring
  have hsum : Summable fun m => ∫ x, ‖F m x‖ ∂ν :=
    Summable.of_nonneg_of_le (fun m => integral_nonneg fun x => norm_nonneg _) hbd
      ((summable_geometric_of_lt_one hq0 hq1).mul_left _)
  have h := hasSum_integral_of_summable_integral_norm hint hsum
  have hterm : ∀ m, ∫ x, F m x ∂ν = (∫ x, g x ^ m ∂ν) * s⁻¹ ^ (m + 1) := fun m =>
    integral_mul_const _ _
  have htsum : ∫ x, ∑' m, F m x ∂ν = ∫ x, (s - g x)⁻¹ ∂ν := by
    refine integral_congr_ae ?_
    filter_upwards [hb] with x hx
    have hlt : ‖g x * s⁻¹‖ < 1 := by
      rw [norm_mul, hinv, ← div_eq_mul_inv]
      exact (div_lt_one hsn).mpr (lt_of_le_of_lt hx hs)
    calc ∑' m, F m x = ∑' m, (g x * s⁻¹) ^ m * s⁻¹ := by
          refine tsum_congr fun m => ?_
          rw [hF]; simp only; rw [mul_pow, pow_succ]; ring
      _ = (∑' m, (g x * s⁻¹) ^ m) * s⁻¹ := tsum_mul_right
      _ = (1 - g x * s⁻¹)⁻¹ * s⁻¹ := by rw [tsum_geometric_of_norm_lt_one hlt]
      _ = (s - g x)⁻¹ := by
          rw [← mul_inv]
          congr 1
          field_simp
  rw [htsum] at h
  exact h.congr_fun fun m => (hterm m).symm

theorem norm_moment_le (hb : ∀ᵐ x ∂ν, ‖g x‖ ≤ R) (m : ℕ) :
    ‖∫ x, g x ^ m ∂ν‖ ≤ R ^ m * ν.real Set.univ := by
  have hae : ∀ᵐ x ∂ν, ‖g x ^ m‖ ≤ R ^ m := by
    filter_upwards [hb] with x hx
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hx m
  simpa using norm_integral_le_of_norm_le_const (μ := ν) hae

theorem absConv_mk_moments (hR : 0 ≤ R) (hb : ∀ᵐ x ∂ν, ‖g x‖ ≤ R) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hRρ : R * ρ < 1) : AbsConv (PowerSeries.mk fun m => ∫ x, g x ^ m ∂ν) ρ := by
  rw [AbsConv]
  have hbd : ∀ n : ℕ, ‖PowerSeries.coeff n (PowerSeries.mk fun m => ∫ x, g x ^ m ∂ν)‖ * ρ ^ n
      ≤ ν.real Set.univ * (R * ρ) ^ n := by
    intro n
    rw [PowerSeries.coeff_mk]
    calc ‖∫ x, g x ^ n ∂ν‖ * ρ ^ n ≤ (R ^ n * ν.real Set.univ) * ρ ^ n :=
          mul_le_mul_of_nonneg_right (norm_moment_le hb n) (by positivity)
      _ = ν.real Set.univ * (R * ρ) ^ n := by rw [mul_pow]; ring
  refine Summable.of_nonneg_of_le (fun n => by positivity) hbd ?_
  exact (summable_geometric_of_lt_one (by positivity) hRρ).mul_left _

/-- **Bridge.**  If the transform `H(s) = ∫ dν/(s - g)` is algebraic at infinity, the formal
moment series `Σ_m (∫ g^m dν) t^m` is algebraic over `ℂ[t]`. -/
theorem isAlgebraic_mk_of_algebraicAtInfty (hR : 0 ≤ R) (hg : AEStronglyMeasurable g ν)
    (hb : ∀ᵐ x ∂ν, ‖g x‖ ≤ R) (h : AlgebraicAtInfty fun s => ∫ x, (s - g x)⁻¹ ∂ν) :
    IsAlgebraic (Polynomial ℂ) (PowerSeries.mk fun m => ∫ x, g x ^ m ∂ν) := by
  classical
  obtain ⟨P, hP, R₀, hrel⟩ := h
  set Gs : PowerSeries ℂ := PowerSeries.mk fun m => ∫ x, g x ^ m ∂ν with hGs
  set N := P.support.sup fun j => (P.coeff j).natDegree with hN
  set Q : Polynomial (Polynomial ℂ) := ∑ j ∈ P.support,
    Polynomial.C ((P.coeff j).reflect N * Polynomial.X ^ j) * Polynomial.X ^ j with hQ
  refine ⟨Q, ?_, ?_⟩
  · obtain ⟨j, hj⟩ := Polynomial.support_nonempty.2 hP
    intro hzero
    have h1 := congrArg (fun T : Polynomial (Polynomial ℂ) => T.coeff j) hzero
    simp only [hQ, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_zero] at h1
    rw [Finset.sum_ite_eq, ite_eq_left hj] at h1
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact (Polynomial.mem_support_iff.1 hj) ((Polynomial.reflect_eq_zero_iff).1 h2)
    · exact pow_ne_zero _ Polynomial.X_ne_zero h2
  · set ρ : ℝ := 1 / (|R₀| + R + 1) with hρdef
    have hden : (0 : ℝ) < |R₀| + R + 1 := by positivity
    have hρ : 0 < ρ := by rw [hρdef]; positivity
    have hRρ : R * ρ < 1 := by
      rw [hρdef, mul_one_div, div_lt_one hden]
      linarith [abs_nonneg R₀]
    have hG : AbsConv Gs ρ := absConv_mk_moments hR hb hρ.le hRρ
    have hterm : ∀ j ∈ P.support,
        AbsConv ((((P.coeff j).reflect N * Polynomial.X ^ j : Polynomial ℂ) : PowerSeries ℂ)
          * Gs ^ j) ρ := fun j _ =>
      AbsConv.mul hρ.le (AbsConv.polynomial hρ.le _) (AbsConv.pow hρ.le hG j)
    have haev : (Polynomial.aeval Gs Q : PowerSeries ℂ) = ∑ j ∈ P.support,
        (((P.coeff j).reflect N * Polynomial.X ^ j : Polynomial ℂ) : PowerSeries ℂ) * Gs ^ j := by
      rw [hQ, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, PS.algebraMap_poly,
        Algebra.algebraMap_self, Polynomial.map_id]
    rw [haev]
    refine eq_zero_of_eval_eq_zero_punctured hρ (AbsConv.sum hρ.le _ _ hterm) fun t ht0 ht => ?_
    rw [eval_sum hρ.le ht.le _ _ hterm]
    have hpos : (0 : ℝ) < ‖t‖ := norm_pos_iff.2 ht0
    have hbig : |R₀| + R + 1 < ‖t⁻¹‖ := by
      rw [norm_inv, lt_inv_comm₀ hden hpos]
      rw [hρdef, one_div] at ht
      exact ht
    have hRt : R < ‖t⁻¹‖ := by linarith [abs_nonneg R₀]
    have hR₀t : R₀ < ‖t⁻¹‖ := by linarith [le_abs_self R₀]
    -- the value of the series
    have hH : t * eval Gs t = ∫ x, (t⁻¹ - g x)⁻¹ ∂ν := by
      have h1 := hasSum_resolvent hR hg hb hRt
      rw [inv_inv] at h1
      have h2 := (hasSum_eval hG ht.le).mul_left t
      refine h2.unique (h1.congr_fun fun n => ?_)
      rw [hGs, PowerSeries.coeff_mk]; ring
    have hts : ∀ j ∈ P.support,
        eval ((((P.coeff j).reflect N * Polynomial.X ^ j : Polynomial ℂ) : PowerSeries ℂ)
          * Gs ^ j) t
          = t ^ N * ((P.coeff j).eval t⁻¹ * (∫ x, (t⁻¹ - g x)⁻¹ ∂ν) ^ j) := by
      intro j hj
      rw [eval_mul hρ.le (AbsConv.polynomial hρ.le _) (AbsConv.pow hρ.le hG j) ht.le,
        eval_polynomial hρ.le _ ht.le, eval_pow hρ.le hG ht.le, ← hH, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X]
      have hdeg : (P.coeff j).natDegree ≤ N :=
        Finset.le_sup (f := fun j => (P.coeff j).natDegree) hj
      have hrefl : ((P.coeff j).reflect N).eval t = (P.coeff j).eval t⁻¹ * t ^ N := by
        let _ : Invertible t⁻¹ := invertibleOfNonzero (inv_ne_zero ht0)
        have := Polynomial.eval₂_reflect_mul_pow (RingHom.id ℂ) t⁻¹ N (P.coeff j) hdeg
        simp only [Polynomial.eval₂_id, invOf_eq_inv, inv_inv] at this
        rw [← this, mul_assoc, ← mul_pow, inv_mul_cancel₀ ht0, one_pow, mul_one]
      rw [hrefl]; ring
    rw [Finset.sum_congr rfl hts, ← Finset.mul_sum]
    have h0 := hrel t⁻¹ hR₀t
    rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def] at h0
    simp only [Polynomial.coe_evalRingHom] at h0
    rw [h0, mul_zero]

end Bridge

/-! ### Planar domains -/

section Planar

variable {Ω : Set ℂ}

theorem continuous_evC (f : MvPolynomial (Fin 2) ℂ) : Continuous (evC f) := by
  unfold evC
  refine (MvPolynomial.continuous_eval f).comp (continuous_pi fun i => ?_)
  split_ifs
  · exact Complex.continuous_ofReal.comp Complex.continuous_re
  · exact Complex.continuous_ofReal.comp Complex.continuous_im

theorem exists_bound_evC (hΩ : Bornology.IsBounded Ω) (f : MvPolynomial (Fin 2) ℂ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ᵐ z ∂(volume.restrict Ω), ‖evC f z‖ ≤ R := by
  obtain ⟨r, hr⟩ := hΩ.subset_closedBall (0 : ℂ)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn
    (continuous_evC f).continuousOn
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  have h1 : ∀ᵐ z ∂(volume.restrict (Metric.closedBall (0 : ℂ) r)), ‖evC f z‖ ≤ max C 0 :=
    ae_restrict_of_forall_mem measurableSet_closedBall fun z hz => (hC z hz).trans (le_max_left _ _)
  exact h1.filter_mono (ae_mono (Measure.restrict_mono hr le_rfl))

/-- **Bridge for planar domains.**  On a bounded domain, if the transform `H_{Ω,f}` is algebraic
at infinity then the formal moment series of `f` is algebraic over `ℂ[t]`. -/
theorem isAlgebraic_of_algebraicAtInfty_cauchy (hΩ : Bornology.IsBounded Ω)
    (f : MvPolynomial (Fin 2) ℂ) (h : AlgebraicAtInfty (cauchy Ω f)) :
    IsAlgebraic (Polynomial ℂ) (PowerSeries.mk fun m => ∫ z in Ω, evC f z ^ m) := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.measure_lt_top⟩
  obtain ⟨R, hR, hb⟩ := exists_bound_evC hΩ f
  exact isAlgebraic_mk_of_algebraicAtInfty hR (continuous_evC f).aestronglyMeasurable hb h

/-- The table of mixed moments of a planar domain. -/
def domTable (Ω : Set ℂ) (s : Fin 2 →₀ ℕ) : ℂ :=
  ∫ z in Ω, (z.re : ℂ) ^ s 0 * (z.im : ℂ) ^ s 1

theorem momFun_domTable (hΩ : Bornology.IsBounded Ω) (h : MvPolynomial (Fin 2) ℂ) :
    momFun (domTable Ω) h = ∫ z in Ω, evC h z := by
  have hev : ∀ z : ℂ, evC h z
      = ∑ s ∈ h.support, AddMonoidAlgebra.coeff h s * ((z.re : ℂ) ^ s 0 * (z.im : ℂ) ^ s 1) := by
    intro z
    rw [evC, eval_eq']
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Fin.prod_univ_two]
    simp
  obtain ⟨r, hr⟩ := hΩ.subset_closedBall (0 : ℂ)
  have hint : ∀ s : Fin 2 →₀ ℕ,
      IntegrableOn (fun z : ℂ => (z.re : ℂ) ^ s 0 * (z.im : ℂ) ^ s 1) Ω := by
    intro s
    have hc : Continuous fun z : ℂ => (z.re : ℂ) ^ s 0 * (z.im : ℂ) ^ s 1 := by fun_prop
    exact (hc.continuousOn.integrableOn_compact (isCompact_closedBall (0 : ℂ) r)).mono_set hr
  simp_rw [hev]
  rw [integral_finsetSum _ fun s _ => (hint s).const_mul _, momFun]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [integral_const_mul, domTable]

theorem momSeries_domTable (hΩ : Bornology.IsBounded Ω) (f : MvPolynomial (Fin 2) ℂ) :
    momSeries (domTable Ω) f = PowerSeries.mk fun m => ∫ z in Ω, evC f z ^ m := by
  ext m
  rw [momSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk, momFun_domTable hΩ]
  simp

/-! ### Removing the constant term

The survey removes the constant term of `f` by the substitution
`G_{f+c}(t) = (1-ct)⁻¹ G_f(t/(1-ct))`.  For the transform `H(s) = s⁻¹ G(s⁻¹)` that substitution
is the translation `H_{f+c}(s) = H_f(s - c)`. -/

theorem cauchy_add_C (Ω : Set ℂ) (f : MvPolynomial (Fin 2) ℂ) (c s : ℂ) :
    cauchy Ω (f + C c) s = cauchy Ω f (s - c) := by
  unfold cauchy
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [evC, map_add, eval_C]
  congr 1
  ring

theorem algebraicAtInfty_of_comp_sub {H : ℂ → ℂ} (c : ℂ)
    (h : AlgebraicAtInfty fun s => H (s - c)) : AlgebraicAtInfty H := by
  obtain ⟨P, hP, R, hR⟩ := h
  set φ : Polynomial ℂ →+* Polynomial ℂ :=
    Polynomial.compRingHom (Polynomial.X + Polynomial.C c) with hφ
  have hinj : Function.Injective φ := by
    intro p q hpq
    have h1 := congrArg (fun r : Polynomial ℂ => r.comp (Polynomial.X - Polynomial.C c)) hpq
    simpa [hφ, Polynomial.comp_assoc] using h1
  refine ⟨P.map φ, fun h0 => hP (Polynomial.map_injective φ hinj (by rw [h0, Polynomial.map_zero])),
    R + ‖c‖, fun s hs => ?_⟩
  have hs' : R < ‖s + c‖ := by
    have := norm_sub_norm_le s (-c)
    rw [sub_neg_eq_add, norm_neg] at this
    linarith
  have h1 := hR (s + c) hs'
  simp only [add_sub_cancel_right] at h1
  rw [Polynomial.map_map]
  have hcomp : (Polynomial.evalRingHom s).comp φ = Polynomial.evalRingHom (s + c) := by
    refine RingHom.ext fun p => ?_
    simp [hφ, Polynomial.eval_comp]
  rw [hcomp]
  exact h1

/-- On a bounded domain, a nonconstant polynomial with algebraic transform yields a nonzero
polynomial without constant term whose formal moment series is algebraic. -/
theorem exists_noConst_of_algebraicAtInfty (hΩ : Bornology.IsBounded Ω)
    {f : MvPolynomial (Fin 2) ℂ} (hf : 0 < f.totalDegree) (h : AlgebraicAtInfty (cauchy Ω f)) :
    ∃ f₀ : MvPolynomial (Fin 2) ℂ, f₀ ≠ 0 ∧ AddMonoidAlgebra.coeff f₀ 0 = 0 ∧
      IsAlgebraic (Polynomial ℂ) (momSeries (domTable Ω) f₀) := by
  set c : ℂ := AddMonoidAlgebra.coeff f 0 with hc
  refine ⟨f - C c, ?_, ?_, ?_⟩
  · intro h0
    rw [sub_eq_zero.1 h0, totalDegree_C] at hf
    exact lt_irrefl _ hf
  · simp [hc]
  · rw [momSeries_domTable hΩ]
    refine isAlgebraic_of_algebraicAtInfty_cauchy hΩ _ (algebraicAtInfty_of_comp_sub c ?_)
    have : (fun s => cauchy Ω (f - C c) (s - c)) = cauchy Ω f := by
      funext s
      rw [← cauchy_add_C, sub_add_cancel]
    rw [this]
    exact h

end Planar

/-! ### The limiting square

At `u = 1` the domain is the open square `(-1,1)²`.  Up to a null set this is the polytope
`[-1,1]²`, so Theorem 1.10(ii) of the paper (the survey's Theorem `th:poly`) applies: every
nonconstant polynomial has a transcendental moment series. -/

theorem isPolytopeUnion_square : IsPolytopeUnion (Set.Icc (-1 : Fin 2 → ℝ) 1) := by
  classical
  have key : convexHull ℝ ((Fintype.piFinset fun _ : Fin 2 => ({-1, 1} : Finset ℝ) :
      Finset (Fin 2 → ℝ)) : Set (Fin 2 → ℝ)) = Set.Icc (-1) 1 := by
    rw [Fintype.coe_piFinset, convexHull_pi]
    have h1 : ∀ _i : Fin 2, convexHull ℝ ((({-1, 1} : Finset ℝ) : Set ℝ)) = Set.Icc (-1) 1 := by
      intro _
      rw [Finset.coe_insert, Finset.coe_singleton, convexHull_pair, segment_eq_Icc (by norm_num)]
    rw [h1 0]
    exact Set.pi_univ_Icc _ _
  refine ⟨⟨0, by simp [Set.mem_Icc]⟩, 1,
    fun _ => Fintype.piFinset fun _ : Fin 2 => ({-1, 1} : Finset ℝ), fun _ => ?_, ?_⟩
  · rw [key]
    refine ⟨0, mem_interior.2 ⟨Set.pi Set.univ fun _ => Set.Ioo (-1) 1, ?_, ?_, ?_⟩⟩
    · intro x hx
      rw [Set.mem_Icc, Pi.le_def, Pi.le_def]
      exact ⟨fun i => (hx i (Set.mem_univ i)).1.le, fun i => (hx i (Set.mem_univ i)).2.le⟩
    · exact isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
    · intro i _; simp
  · rw [Set.iUnion_const, key]

theorem integral_pathDomain_one (F : (Fin 2 → ℝ) → ℂ) :
    ∫ z in pathDomain 1, F (Complex.measurableEquivPi z)
      = ∫ x in Set.Icc (-1 : Fin 2 → ℝ) 1, F x := by
  have he : MeasurePreserving Complex.measurableEquivPi := Complex.volume_preserving_equiv_pi
  have hpre : pathDomain 1
      = Complex.measurableEquivPi ⁻¹' (Set.pi Set.univ fun _ : Fin 2 => Set.Ioo (-1 : ℝ) 1) := by
    ext z
    rw [pathDomain_one]
    simp [Complex.measurableEquivPi_apply, Fin.forall_fin_two, abs_lt]
  rw [hpre, he.setIntegral_preimage_emb Complex.measurableEquivPi.measurableEmbedding]
  exact setIntegral_congr_set Measure.univ_pi_Ioo_ae_eq_Icc

theorem evR_measurableEquivPi (f : MvPolynomial (Fin 2) ℂ) (z : ℂ) :
    evR f (Complex.measurableEquivPi z) = evC f z := by
  unfold evR evC
  have : (fun i => ((Complex.measurableEquivPi z i : ℝ) : ℂ))
      = fun i : Fin 2 => if i = 0 then (z.re : ℂ) else (z.im : ℂ) := by
    funext i
    fin_cases i <;> simp [Complex.measurableEquivPi_apply]
  rw [this]

/-- **The limiting square**: every nonconstant polynomial has a transcendental moment series. -/
theorem square_transcendental (f : MvPolynomial (Fin 2) ℂ) (hf : 0 < f.totalDegree) :
    ¬ IsAlgebraic (Polynomial ℂ) (PowerSeries.mk fun m => ∫ z in pathDomain 1, evC f z ^ m) := by
  have hmom : ∀ m : ℕ, ∫ z in pathDomain 1, evC f z ^ m
      = ∫ x in Set.Icc (-1 : Fin 2 → ℝ) 1, evR f x ^ m * evR 1 x := by
    intro m
    rw [← integral_pathDomain_one]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    change evC f z ^ m
      = evR f (Complex.measurableEquivPi z) ^ m * evR 1 (Complex.measurableEquivPi z)
    rw [evR_measurableEquivPi]
    simp [evR]
  simp_rw [hmom]
  refine alg_ii_polytope isPolytopeUnion_square f 1 (fun c hc => ?_) ⟨0, ?_⟩
  · rw [hc, totalDegree_C] at hf
    exact lt_irrefl _ hf
  · simp only [pow_zero, one_mul, evR, map_one]
    rw [setIntegral_const]
    simp [Measure.real, Real.volume_Icc_pi]

/-! ### The family: elementary facts and the limit at `u = 1` -/

theorem pathDomain_subset {u : ℝ} (hu : u ≤ 1) : pathDomain u ⊆ pathDomain 1 := by
  rintro z ⟨hx, h⟩
  refine ⟨hx, ?_⟩
  have hx2 : z.re ^ 2 < 1 := by rw [← sq_abs]; exact (sq_lt_one_iff₀ (abs_nonneg _)).2 hx
  nlinarith [mul_nonneg (mul_nonneg (sq_nonneg z.im) (sq_nonneg z.re)) (sub_nonneg.2 hu)]

theorem isOpen_pathDomain (u : ℝ) : IsOpen (pathDomain u) := by
  have h1 : IsOpen {z : ℂ | |z.re| < 1} := isOpen_lt (by fun_prop) (by fun_prop)
  have h2 : IsOpen {z : ℂ | z.im ^ 2 * (1 - u * z.re ^ 2) < 1 - z.re ^ 2} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  exact h1.inter h2

theorem isBounded_pathDomain {u : ℝ} (hu : u ≤ 1) : Bornology.IsBounded (pathDomain u) := by
  refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 2)).subset
    ((pathDomain_subset hu).trans ?_)
  rw [pathDomain_one]
  rintro z ⟨hx, hy⟩
  rw [mem_closedBall_zero_iff]
  have := Complex.norm_le_abs_re_add_abs_im z
  linarith

/-- **Limits at one.**  Each mixed moment of `pathDomain u` tends, as `u → 1⁻`, to the moment of
the square, by dominated convergence. -/
theorem tendsto_domTable_pathDomain (s : Fin 2 →₀ ℕ) :
    Tendsto (fun u => domTable (pathDomain u) s) (𝓝[Set.Ico (0 : ℝ) 1] 1)
      (𝓝 (domTable (pathDomain 1) s)) := by
  set g : ℂ → ℂ := fun z => (z.re : ℂ) ^ s 0 * (z.im : ℂ) ^ s 1 with hg
  have hgc : Continuous g := by fun_prop
  have hmeas : ∀ u, MeasurableSet (pathDomain u) := fun u => (isOpen_pathDomain u).measurableSet
  have hind : ∀ u, domTable (pathDomain u) s = ∫ z, (pathDomain u).indicator g z := fun u =>
    (integral_indicator (hmeas u)).symm
  simp_rw [hind]
  have hmem : ∀ᶠ u in 𝓝[Set.Ico (0 : ℝ) 1] 1, u ∈ Set.Ico (0 : ℝ) 1 := self_mem_nhdsWithin
  obtain ⟨r, hr⟩ := (isBounded_pathDomain le_rfl).subset_closedBall (0 : ℂ)
  have hgint : IntegrableOn g (pathDomain 1) :=
    (hgc.continuousOn.integrableOn_compact (isCompact_closedBall (0 : ℂ) r)).mono_set hr
  refine tendsto_integral_filter_of_dominated_convergence
    ((pathDomain 1).indicator fun z => ‖g z‖) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun u =>
      (hgc.aestronglyMeasurable.indicator (hmeas u))
  · filter_upwards [hmem] with u hu
    refine Eventually.of_forall fun z => ?_
    rw [norm_indicator_eq_indicator_norm]
    exact Set.indicator_le_indicator_of_subset (pathDomain_subset hu.2.le)
      (fun _ => norm_nonneg _) z
  · exact (integrable_indicator_iff (hmeas 1)).2 hgint.norm
  · refine Eventually.of_forall fun z => ?_
    by_cases hz : z ∈ pathDomain 1
    · have hev : ∀ᶠ u in 𝓝[Set.Ico (0 : ℝ) 1] 1, z ∈ pathDomain u := by
        have hcont : Tendsto (fun u : ℝ => z.im ^ 2 * (1 - u * z.re ^ 2)) (𝓝 1)
            (𝓝 (z.im ^ 2 * (1 - 1 * z.re ^ 2))) :=
          (Continuous.tendsto (by fun_prop) 1)
        have h1 := hcont.eventually_lt_const hz.2
        filter_upwards [nhdsWithin_le_nhds h1] with u hu
        exact ⟨hz.1, hu⟩
      refine Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [hev] with u hu
      rw [Set.indicator_of_mem hu, Set.indicator_of_mem hz]
    · refine Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [hmem] with u hu
      rw [Set.indicator_of_notMem hz,
        Set.indicator_of_notMem fun h => hz (pathDomain_subset hu.2.le h)]

/-! ### The analytic path argument for the family -/

/-- **The analytic path argument for the disc-to-square family, formal series form.**
Granting that the mixed moments of `pathDomain u` are analytic in `u` on `[0,1)`, outside a
countable set of parameters every nonzero polynomial without constant term has a transcendental
moment series. -/
theorem analytic_path_family
    (han : ∀ s, AnalyticOnNhd ℝ (fun u => domTable (pathDomain u) s) (Set.Ico (0 : ℝ) 1)) :
    ∃ E : Set ℝ, E.Countable ∧ ∀ u ∈ Set.Ico (0 : ℝ) 1, u ∉ E →
      ∀ f : MvPolynomial (Fin 2) ℂ, f ≠ 0 → AddMonoidAlgebra.coeff f 0 = 0 →
        ¬ IsAlgebraic (Polynomial ℂ) (momSeries (domTable (pathDomain u)) f) := by
  have hne : (𝓝[Set.Ico (0 : ℝ) 1] 1).NeBot := right_nhdsWithin_Ico_neBot zero_lt_one
  refine analytic_path_abstract isPreconnected_Ico hne (fun u => domTable (pathDomain u)) han
    tendsto_domTable_pathDomain fun f hf => ?_
  rw [momSeries_domTable (isBounded_pathDomain le_rfl)]
  exact square_transcendental f hf

/-! ### Rescaling

"Scaling preserves algebraicity or transcendence by change of variables." -/

/-- The polynomial `f(c x, c y)`. -/
def scalePoly (c : ℝ) (f : MvPolynomial (Fin 2) ℂ) : MvPolynomial (Fin 2) ℂ :=
  bind₁ (fun i => C (c : ℂ) * X i) f

theorem evC_scalePoly (c : ℝ) (f : MvPolynomial (Fin 2) ℂ) (z : ℂ) :
    evC (scalePoly c f) z = evC f (c • z) := by
  have h := eval₂Hom_bind₁ (RingHom.id ℂ)
    (fun i : Fin 2 => if i = 0 then (z.re : ℂ) else (z.im : ℂ)) (fun i => C (c : ℂ) * X i) f
  refine h.trans ?_
  unfold evC
  have : (fun i : Fin 2 => eval₂Hom (RingHom.id ℂ)
      (fun i : Fin 2 => if i = 0 then (z.re : ℂ) else (z.im : ℂ)) (C (c : ℂ) * X i))
      = fun i : Fin 2 => if i = 0 then (((c • z).re : ℝ) : ℂ) else (((c • z).im : ℝ) : ℂ) := by
    funext i
    fin_cases i <;> simp
  rw [this]
  rfl

theorem scalePoly_scalePoly_inv {c : ℝ} (hc : c ≠ 0) (f : MvPolynomial (Fin 2) ℂ) :
    scalePoly c⁻¹ (scalePoly c f) = f := by
  rw [scalePoly, scalePoly, bind₁_bind₁]
  have : (fun i : Fin 2 => bind₁ (fun i => C ((c⁻¹ : ℝ) : ℂ) * X i) (C (c : ℂ) * X i))
      = (X : Fin 2 → MvPolynomial (Fin 2) ℂ) := by
    funext i
    have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc
    rw [map_mul, bind₁_C_right, bind₁_X_right, ← mul_assoc, ← C_mul, Complex.ofReal_inv,
      mul_inv_cancel₀ hc', C_1, one_mul]
  rw [this, bind₁_X_left]
  rfl

theorem scalePoly_ne_zero {c : ℝ} (hc : c ≠ 0) {f : MvPolynomial (Fin 2) ℂ} (hf : f ≠ 0) :
    scalePoly c f ≠ 0 := by
  intro h
  apply hf
  rw [← scalePoly_scalePoly_inv hc f, h, scalePoly, map_zero]

theorem evC_zero (f : MvPolynomial (Fin 2) ℂ) : evC f 0 = AddMonoidAlgebra.coeff f 0 := by
  have : (fun i : Fin 2 => if i = 0 then (((0 : ℂ).re : ℝ) : ℂ) else (((0 : ℂ).im : ℝ) : ℂ))
      = fun _ => 0 := by
    funext i; simp
  rw [evC, this, eval_zero', constantCoeff_eq]

theorem coeff_zero_scalePoly (c : ℝ) (f : MvPolynomial (Fin 2) ℂ) :
    AddMonoidAlgebra.coeff (scalePoly c f) 0 = AddMonoidAlgebra.coeff f 0 := by
  rw [← evC_zero, evC_scalePoly, smul_zero, evC_zero]

open scoped Pointwise in
theorem setIntegral_smul_set {c : ℝ} (hc : c ≠ 0) (Ω : Set ℂ) (F : ℂ → ℂ) :
    ∫ z in c • Ω, F z = ((c : ℂ) ^ 2) * ∫ z in Ω, F (c • z) := by
  have h := Measure.setIntegral_comp_smul (μ := (volume : Measure ℂ)) F Ω hc
  rw [Complex.finrank_real_complex] at h
  have hc2 : (0 : ℝ) < c ^ 2 := by positivity
  rw [h, abs_of_pos (inv_pos.2 hc2), Complex.real_smul, ← mul_assoc]
  have : ((c : ℂ) ^ 2) * (((c ^ 2)⁻¹ : ℝ) : ℂ) = 1 := by
    push_cast
    exact mul_inv_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.2 hc))
  rw [this, one_mul]

open scoped Pointwise in
theorem momSeries_domTable_smul {c : ℝ} (hc : c ≠ 0) {Ω : Set ℂ} (hΩ : Bornology.IsBounded Ω)
    (f : MvPolynomial (Fin 2) ℂ) :
    momSeries (domTable (c • Ω)) f
      = ((c : ℂ) ^ 2) • momSeries (domTable Ω) (scalePoly c f) := by
  rw [momSeries_domTable (hΩ.smul₀ c), momSeries_domTable hΩ]
  ext m
  rw [PowerSeries.coeff_smul, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    setIntegral_smul_set hc, smul_eq_mul]
  simp_rw [evC_scalePoly]

theorem isAlgebraic_of_smul {a : ℂ} (ha : a ≠ 0) {G : PowerSeries ℂ}
    (h : IsAlgebraic (Polynomial ℂ) (a • G)) : IsAlgebraic (Polynomial ℂ) G := by
  have h1 := h.smul (a⁻¹ • (1 : Polynomial ℂ))
  rwa [smul_assoc, one_smul, smul_smul, inv_mul_cancel₀ ha, one_smul] at h1

/-- **Survey Proposition 7.6, conditional on the analyticity of the moments.**

*Hypothesis* (the only input not proved in this file; it is `analyticOnNhd_domTable` in
`New/PathAnalytic.lean`): each mixed moment
`u ↦ ∫_{pathDomain u} x^i y^j` is real-analytic on `[0,1)`.  The survey asserts this in the
caption of its figure ("All mixed moments vary analytically for `0 ≤ u < 1`").

*Conclusion*: `AnalyticPathStatement` — outside a countable set of parameters, for every
rescaling of the domain (in particular the one of area `π`), every nonconstant complex
polynomial has a transcendental moment series. -/
theorem analyticPathStatement_of_analytic_moments
    (han : ∀ s, AnalyticOnNhd ℝ (fun u => domTable (pathDomain u) s) (Set.Ico (0 : ℝ) 1)) :
    AnalyticPathStatement := by
  obtain ⟨E, hE, h⟩ := analytic_path_family han
  refine ⟨E, hE, fun u hu hnot c hc f hf halg => ?_⟩
  have hb : Bornology.IsBounded (pathDomain u) := isBounded_pathDomain hu.2.le
  obtain ⟨f₀, hf₀, hf₀0, halg₀⟩ := exists_noConst_of_algebraicAtInfty (hb.smul₀ c) hf halg
  rw [momSeries_domTable_smul hc hb] at halg₀
  exact h u hu hnot (scalePoly c f₀) (scalePoly_ne_zero hc hf₀)
    (by rw [coeff_zero_scalePoly]; exact hf₀0)
    (isAlgebraic_of_smul (pow_ne_zero 2 (Complex.ofReal_ne_zero.2 hc)) halg₀)

end SemialgMoments.Path

end
end
