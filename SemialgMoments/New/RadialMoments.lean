module

public import SemialgMoments.Factorial
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# The measure on the standard simplex, and polar coordinates

`simplexMeasure a` is a measure on `{τ ≥ 0, Σ τᵢ = 1} ⊂ ℝ^a` with
`L(p) = (e+a-1)! ∫ p(τ) dσ(τ)` for `p` homogeneous of degree `e` (`factorialL_eq_simplex`). It is the
image of the cone measure of the unit sphere of the `ℓ¹` norm. `gaussL_eq_sphere` is the analogue for
`∫ p(x) exp(-|x|²) dx` and the Euclidean sphere.
-/

set_option linter.unusedSectionVars false

open MeasureTheory MvPolynomial Set Metric
open scoped Nat

@[expose] public section
noncomputable section

namespace SemialgMoments

/-! ### Polar coordinates for homogeneous functions -/

theorem integral_polar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [Nontrivial E] (μ : Measure E) [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure]
    {h : E → ℂ} {e : ℕ} (hh : ∀ (r : ℝ) (x : E), 0 < r → h (r • x) = (r : ℂ) ^ e * h x) (g : ℝ → ℝ) :
    ∫ x, (g ‖x‖ : ℂ) * h x ∂μ = (∫ ω, h (ω : E) ∂μ.toSphere) *
      ((∫ r in Ioi (0 : ℝ), r ^ (Module.finrank ℝ E - 1 + e) * g r : ℝ) : ℂ) := by
  let F : sphere (0 : E) 1 × Ioi (0 : ℝ) → ℂ := fun p =>
    h (p.1 : E) * (((p.2 : ℝ) ^ e * g p.2 : ℝ) : ℂ)
  calc ∫ x, (g ‖x‖ : ℂ) * h x ∂μ
      = ∫ x : ({(0)}ᶜ : Set E), (g ‖x.1‖ : ℂ) * h x.1 ∂(μ.comap (↑)) := by
        rw [integral_subtype_comap (measurableSet_singleton _).compl fun x => (g ‖x‖ : ℂ) * h x,
          restrict_compl_singleton]
    _ = ∫ x : ({(0)}ᶜ : Set E), F (homeomorphUnitSphereProd E x) ∂(μ.comap (↑)) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        have hx : 0 < ‖(x : E)‖ := norm_pos_iff.2 x.2
        have h1 := hh ‖(x : E)‖ (‖(x : E)‖⁻¹ • (x : E)) hx
        rw [smul_smul, mul_inv_cancel₀ hx.ne', one_smul] at h1
        simp only [F, homeomorphUnitSphereProd_apply_snd_coe, homeomorphUnitSphereProd_apply_fst_coe]
        rw [h1]
        push_cast; ring
    _ = ∫ x, F x ∂μ.toSphere.prod (.volumeIoiPow (Module.finrank ℝ E - 1)) :=
        μ.measurePreserving_homeomorphUnitSphereProd.integral_comp
          (Homeomorph.measurableEmbedding _) F
    _ = (∫ ω, h (ω : E) ∂μ.toSphere) *
          ∫ r : Ioi (0 : ℝ), (((r : ℝ) ^ e * g r : ℝ) : ℂ) ∂.volumeIoiPow (Module.finrank ℝ E - 1) :=
        integral_prod_mul (fun ω : sphere (0 : E) 1 => h ω)
          (fun r : Ioi (0 : ℝ) => (((r : ℝ) ^ e * g r : ℝ) : ℂ))
    _ = _ := by
        congr 1
        rw [← integral_complex_ofReal]
        simp only [Measure.volumeIoiPow, ENNReal.ofReal]
        rw [integral_withDensity_eq_integral_smul
          ((measurable_subtype_coe.pow_const _).real_toNNReal),
          integral_subtype_comap measurableSet_Ioi fun a : ℝ =>
            Real.toNNReal (a ^ (Module.finrank ℝ E - 1)) • (((a ^ e * g a : ℝ)) : ℂ)]
        refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
        rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg (le_of_lt hx) _), Complex.real_smul,
          pow_add]
        push_cast; ring

/-! ### The simplex -/

/-- The standard simplex `{τ ∈ ℝ^a : τᵢ ≥ 0, Σ τᵢ = 1}`. -/
def simplex (a : ℕ) : Set (Fin a → ℝ) := {τ | (∀ i, 0 ≤ τ i) ∧ ∑ i, τ i = 1}

theorem simplex_le_one {a : ℕ} {τ : Fin a → ℝ} (hτ : τ ∈ simplex a) (i : Fin a) : τ i ≤ 1 := by
  rw [← hτ.2]
  exact Finset.single_le_sum (f := τ) (fun j _ => hτ.1 j) (Finset.mem_univ i)

theorem isCompact_simplex (a : ℕ) : IsCompact (simplex a) := by
  refine isCompact_Icc.of_isClosed_subset (s := Icc (0 : Fin a → ℝ) 1) ?_ fun τ hτ =>
    ⟨fun i => hτ.1 i, fun i => simplex_le_one hτ i⟩
  have : simplex a = (⋂ i, {τ | 0 ≤ τ i}) ∩ {τ | ∑ i, τ i = 1} := by
    ext τ; simp [simplex]
  rw [this]
  exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_eq (by fun_prop) continuous_const)

instance (a : ℕ) : CompactSpace (simplex a) := isCompact_iff_compactSpace.1 (isCompact_simplex a)

/-- `ℝ^a` with the `ℓ¹` norm. -/
abbrev L1Space (a : ℕ) : Type := PiLp 1 fun _ : Fin a => ℝ

/-- Lebesgue measure on `ℝ^a` with the `ℓ¹` norm. -/
def l1Volume (a : ℕ) : Measure (L1Space a) :=
  (volume : Measure (Fin a → ℝ)).map (PiLp.continuousLinearEquiv 1 ℝ (fun _ : Fin a => ℝ)).symm

instance (a : ℕ) : (l1Volume a).IsAddHaarMeasure :=
  ContinuousLinearEquiv.isAddHaarMeasure_map _ _

theorem norm_l1 {a : ℕ} (x : L1Space a) : ‖x‖ = ∑ i, |x i| := by
  rw [PiLp.norm_eq_of_L1]; rfl

/-- `ω ↦ (|ω₁|, …, |ω_a|)`, from the `ℓ¹` sphere to the simplex. -/
def absSphere (a : ℕ) (ω : sphere (0 : L1Space a) 1) : simplex a :=
  ⟨fun i => |(ω : L1Space a) i|, fun _ => abs_nonneg _, by
    rw [← norm_l1]; exact norm_eq_of_mem_sphere ω⟩

theorem continuous_absSphere (a : ℕ) : Continuous (absSphere a) := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  exact (((PiLp.continuous_apply 1 (fun _ : Fin a => ℝ) i)).comp continuous_subtype_val).abs

theorem surjective_absSphere (a : ℕ) : Function.Surjective (absSphere a) := fun τ => by
  have h1 : ∀ i, |τ.1 i| = τ.1 i := fun i => abs_of_nonneg (τ.2.1 i)
  refine ⟨⟨WithLp.toLp 1 τ.1, ?_⟩, ?_⟩
  · rw [mem_sphere_zero_iff_norm, norm_l1]
    simp only [h1]
    exact τ.2.2
  · exact Subtype.ext (funext fun i => h1 i)

/-- The measure `dτ₁ ⋯ dτ_{a-1}` on the simplex, constructed as `2^{-a}` times the image of the cone
measure on the `ℓ¹` sphere. It is characterised by `factorialL_eq_simplex`. -/
def simplexMeasure (a : ℕ) : Measure (simplex a) :=
  ((2 : ENNReal) ^ a)⁻¹ • (l1Volume a).toSphere.map (absSphere a)

instance (a : ℕ) : IsFiniteMeasure (simplexMeasure a) := by
  unfold simplexMeasure
  exact Measure.smul_finite _ (by simp)

instance (a : ℕ) : (simplexMeasure a).IsOpenPosMeasure := by
  have h1 := (continuous_absSphere a).isOpenPosMeasure_map (μ := (l1Volume a).toSphere)
    (surjective_absSphere a)
  unfold simplexMeasure
  exact ⟨fun U hU hne => by
    rw [Measure.smul_apply, smul_eq_mul]
    exact mul_ne_zero (by simp) (hU.measure_ne_zero _ hne)⟩

theorem integral_simplexMeasure {a : ℕ} {h : simplex a → ℂ} (hh : Continuous h) :
    ∫ τ, h τ ∂simplexMeasure a =
      ((2 : ℂ) ^ a)⁻¹ * ∫ ω, h (absSphere a ω) ∂(l1Volume a).toSphere := by
  rw [simplexMeasure, integral_smul_measure,
    integral_map (continuous_absSphere a).measurable.aemeasurable hh.aestronglyMeasurable,
    Complex.real_smul]
  simp

theorem integral_abs_pow_exp (k : ℕ) : ∫ x : ℝ, |x| ^ k * Real.exp (-|x|) = 2 * (k ! : ℝ) := by
  rw [integral_comp_abs (f := fun x => x ^ k * Real.exp (-x)), ← Real.Gamma_nat_eq_factorial,
    Real.Gamma_eq_integral (by positivity)]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  simp [mul_comm]

theorem integral_Ioi_pow_exp (k : ℕ) :
    ∫ x in Ioi (0 : ℝ), x ^ k * Real.exp (-x) = (k ! : ℝ) := by
  rw [← Real.Gamma_nat_eq_factorial, Real.Gamma_eq_integral (by positivity)]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  simp [mul_comm]

/-- Dirichlet's integral. -/
theorem integral_simplex_monomial {a : ℕ} (ha : 1 ≤ a) (α : Fin a → ℕ) :
    ((∑ i, α i + a - 1)! : ℂ) * ∫ τ : simplex a, ∏ i, ((τ.1 i : ℝ) : ℂ) ^ α i ∂simplexMeasure a =
      ∏ i, ((α i)! : ℂ) := by
  have : NeZero a := ⟨by omega⟩
  have hfin : Module.finrank ℝ (L1Space a) = a := by
    rw [(PiLp.continuousLinearEquiv 1 ℝ (fun _ : Fin a => ℝ)).toLinearEquiv.finrank_eq]
    simp
  have : Nontrivial (L1Space a) := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  let h : L1Space a → ℂ := fun x => ∏ i, ((|x i| : ℝ) : ℂ) ^ α i
  have hh : ∀ (r : ℝ) (x : L1Space a), 0 < r → h (r • x) = (r : ℂ) ^ (∑ i, α i) * h x := by
    intro r x hr
    simp only [h, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hr, Complex.ofReal_mul, mul_pow,
      Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have h1 := integral_polar (l1Volume a) hh fun r => Real.exp (-r)
  rw [hfin, integral_Ioi_pow_exp] at h1
  have h2 : ∫ x, ((Real.exp (-‖x‖) : ℝ) : ℂ) * h x ∂l1Volume a =
      (2 : ℂ) ^ a * ∏ i, ((α i)! : ℂ) := by
    let em := (PiLp.continuousLinearEquiv 1 ℝ (fun _ : Fin a => ℝ)).symm.toHomeomorph.measurableEmbedding
    have e1 := em.integral_map (μ := (volume : Measure (Fin a → ℝ)))
      fun x => ((Real.exp (-‖x‖) : ℝ) : ℂ) * h x
    refine Eq.trans e1 ?_
    have e2 : ∀ x : Fin a → ℝ, ((Real.exp (-‖(WithLp.toLp 1 x : L1Space a)‖) : ℝ) : ℂ) *
        h (WithLp.toLp 1 x) = ∏ i, ((|x i| ^ α i * Real.exp (-|x i|) : ℝ) : ℂ) := by
      intro x
      rw [norm_l1, ← Finset.sum_neg_distrib, Real.exp_sum]
      simp only [h]
      push_cast
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => mul_comm _ _
    refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall e2)) ?_
    rw [integral_fintype_prod_volume_eq_prod
      (f := fun i (x : ℝ) => ((|x| ^ α i * Real.exp (-|x|) : ℝ) : ℂ))]
    simp only [integral_complex_ofReal, integral_abs_pow_exp]
    push_cast
    rw [Finset.prod_mul_distrib]; simp
  have h3 : ∫ τ : simplex a, ∏ i, ((τ.1 i : ℝ) : ℂ) ^ α i ∂simplexMeasure a =
      ((2 : ℂ) ^ a)⁻¹ * ∫ ω, h (ω : L1Space a) ∂(l1Volume a).toSphere :=
    integral_simplexMeasure (continuous_finsetProd _ fun i _ =>
      (Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_subtype_val)).pow _)
  rw [h3]
  rw [h2] at h1
  have h4 : a - 1 + ∑ i, α i = ∑ i, α i + a - 1 := by omega
  rw [h4] at h1
  have h5 : ((2 : ℂ) ^ a) ≠ 0 := pow_ne_zero _ two_ne_zero
  push_cast at h1
  field_simp
  linear_combination -h1

/-- Evaluation at a real point. -/
def evalR {a : ℕ} (p : MvPolynomial (Fin a) ℂ) (x : Fin a → ℝ) : ℂ := eval (fun i => (x i : ℂ)) p

theorem continuous_evalR {a : ℕ} (p : MvPolynomial (Fin a) ℂ) : Continuous (evalR p) :=
  (MvPolynomial.continuous_eval p).comp (by fun_prop)

theorem evalR_monomial {a : ℕ} (α : Fin a →₀ ℕ) (c : ℂ) (x : Fin a → ℝ) :
    evalR (monomial α c) x = c * ∏ i, (x i : ℂ) ^ α i := by
  rw [evalR, eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]

theorem sum_eq_of_mem_support {a e : ℕ} {p : MvPolynomial (Fin a) ℂ} (hp : p.IsHomogeneous e)
    {α : Fin a →₀ ℕ} (hα : α ∈ p.support) : ∑ i, α i = e := by
  rw [← hp (mem_support_iff.1 hα), Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp

theorem evalR_homogeneous {a e : ℕ} {p : MvPolynomial (Fin a) ℂ} (hp : p.IsHomogeneous e) (r : ℝ)
    (x : Fin a → ℝ) : evalR p (r • x) = (r : ℂ) ^ e * evalR p x := by
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  simp only [evalR, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [eval_monomial, eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, sum_eq_of_mem_support hp hα]
  ring

/-- **The radial formula**: `L(p) = (e+a-1)! ∫_Δ p dσ` for `p` homogeneous of degree `e`. -/
theorem factorialL_eq_simplex {a e : ℕ} (ha : 1 ≤ a) {p : MvPolynomial (Fin a) ℂ}
    (hp : p.IsHomogeneous e) :
    factorialL _ p = ((e + a - 1)! : ℂ) * ∫ τ : simplex a, evalR p τ ∂simplexMeasure a := by
  have h1 : ∀ τ : simplex a, evalR p τ =
      ∑ α ∈ p.support, evalR (monomial α (AddMonoidAlgebra.coeff p α)) τ := fun τ => by
    conv_lhs => rw [p.as_sum]
    simp only [evalR, map_sum]
  have hint : ∀ q : MvPolynomial (Fin a) ℂ,
      Integrable (fun τ : simplex a => evalR q τ) (simplexMeasure a) := fun q =>
    ((continuous_evalR q).comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp only [h1]
  rw [integral_finsetSum _ fun α _ => hint _, Finset.mul_sum]
  conv_lhs => rw [p.as_sum, map_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  simp only [evalR_monomial]
  rw [integral_const_mul, factorialL_monomial, ← integral_simplex_monomial ha,
    sum_eq_of_mem_support hp hα]
  ring

/-! ### The Gaussian functional -/

/-- `∫_{ℝ^n} f(x) exp(-|x|²) dx`. -/
def gaussL (n : ℕ) (f : MvPolynomial (Fin n) ℂ) : ℂ :=
  ∫ x : Fin n → ℝ, evalR f x * ((Real.exp (-∑ i, x i ^ 2) : ℝ) : ℂ)

theorem integrable_gauss_monomial {n : ℕ} (α : Fin n →₀ ℕ) (c : ℂ) :
    Integrable fun x : Fin n → ℝ =>
      evalR (monomial α c) x * ((Real.exp (-∑ i, x i ^ 2) : ℝ) : ℂ) := by
  have h1 : ∀ k : ℕ, Integrable fun x : ℝ => ((x ^ k * Real.exp (-x ^ 2) : ℝ) : ℂ) := fun k => by
    have := integrable_rpow_mul_exp_neg_mul_sq (b := 1) one_pos (s := k)
      (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
          linarith)
    simp only [Real.rpow_natCast, neg_mul, one_mul] at this
    exact this.ofReal
  have h2 := (Integrable.fintype_prod (μ := fun _ : Fin n => (volume : Measure ℝ))
    (f := fun i (x : ℝ) => ((x ^ α i * Real.exp (-x ^ 2) : ℝ) : ℂ)) fun i => h1 _).const_mul c
  refine h2.congr (Filter.Eventually.of_forall fun x => ?_)
  beta_reduce
  rw [evalR_monomial, ← Finset.sum_neg_distrib, Real.exp_sum]
  push_cast
  rw [Finset.prod_mul_distrib]; ring

theorem gaussL_finsetSum {n : ℕ} {ι : Type*} (s : Finset ι) (p : ι → MvPolynomial (Fin n) ℂ)
    (hp : ∀ i ∈ s, ∃ α c, p i = monomial α c) : gaussL n (∑ i ∈ s, p i) = ∑ i ∈ s, gaussL n (p i) := by
  simp only [gaussL, evalR, map_sum, Finset.sum_mul]
  refine integral_finsetSum _ fun i hi => ?_
  obtain ⟨α, c, h⟩ := hp i hi
  rw [h]
  exact integrable_gauss_monomial α c

theorem integrable_gauss {n : ℕ} (p : MvPolynomial (Fin n) ℂ) :
    Integrable fun x : Fin n → ℝ => evalR p x * ((Real.exp (-∑ i, x i ^ 2) : ℝ) : ℂ) := by
  have := integrable_finsetSum p.support fun α _ =>
    integrable_gauss_monomial α (AddMonoidAlgebra.coeff p α)
  refine this.congr (Filter.Eventually.of_forall fun x => ?_)
  beta_reduce
  conv_rhs => rw [p.as_sum]
  simp only [evalR, map_sum, Finset.sum_mul]

theorem gaussL_add {n : ℕ} (p q : MvPolynomial (Fin n) ℂ) :
    gaussL n (p + q) = gaussL n p + gaussL n q := by
  rw [gaussL, gaussL, gaussL, ← integral_add (integrable_gauss p) (integrable_gauss q)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by simp only [evalR, map_add]; ring)

theorem gaussL_C_mul {n : ℕ} (c : ℂ) (p : MvPolynomial (Fin n) ℂ) :
    gaussL n (C c * p) = c * gaussL n p := by
  rw [gaussL, gaussL, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
    simp only [evalR, map_mul, eval_C]; ring)

theorem gaussL_sum {n : ℕ} {ι : Type*} (s : Finset ι) (p : ι → MvPolynomial (Fin n) ℂ) :
    gaussL n (∑ i ∈ s, p i) = ∑ i ∈ s, gaussL n (p i) := by
  simp only [gaussL, evalR, map_sum, Finset.sum_mul]
  exact integral_finsetSum _ fun i _ => integrable_gauss (p i)

/-- The unit sphere of `ℝ^n`. -/
abbrev eSphere (n : ℕ) : Type := sphere (0 : EuclideanSpace ℝ (Fin n)) 1

/-- The surface measure of the unit sphere of `ℝ^n`. -/
abbrev eSphereMeasure (n : ℕ) : Measure (eSphere n) :=
  (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere

/-- **The radial formula** for Gaussian integrals. -/
theorem gaussL_eq_sphere {n e : ℕ} (hn : 1 ≤ n) {p : MvPolynomial (Fin n) ℂ}
    (hp : p.IsHomogeneous e) :
    gaussL n p = ((Real.Gamma (((e : ℝ) + n) / 2) / 2 : ℝ) : ℂ) *
      ∫ ω : eSphere n, evalR p (WithLp.ofLp (ω : EuclideanSpace ℝ (Fin n))) ∂eSphereMeasure n := by
  have : NeZero n := ⟨by omega⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have h1 := integral_polar (volume : Measure (EuclideanSpace ℝ (Fin n)))
    (h := fun x => evalR p (WithLp.ofLp x)) (e := e)
    (fun r x _ => evalR_homogeneous hp r _) fun r => Real.exp (-r ^ 2)
  have h2 : ∫ r in Ioi (0 : ℝ), r ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - 1 + e) *
      Real.exp (-r ^ 2) = Real.Gamma (((e : ℝ) + n) / 2) / 2 := by
    have h3 := integral_rpow_mul_exp_neg_rpow (p := 2) (q := ((n - 1 + e : ℕ) : ℝ)) two_pos
      (by have : (0 : ℝ) ≤ ((n - 1 + e : ℕ) : ℝ) := Nat.cast_nonneg _
          linarith)
    rw [finrank_euclideanSpace_fin]
    have h4 : (((n - 1 + e : ℕ) : ℝ) + 1) / 2 = ((e : ℝ) + n) / 2 := by
      rw [Nat.cast_add, Nat.cast_sub hn]; push_cast; ring
    rw [h4] at h3
    simp only [Real.rpow_natCast, Real.rpow_two] at h3
    rw [h3]; ring
  rw [h2] at h1
  rw [mul_comm, ← h1, ← (PiLp.volume_preserving_toLp (Fin n)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  beta_reduce
  rw [EuclideanSpace.norm_sq_eq]
  simp [mul_comm]

end SemialgMoments

end
