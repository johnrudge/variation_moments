module

public import SemialgMoments.New.RealTopFactorial
public import Mathlib.Analysis.MeanInequalities

/-!
# The factorial functional with a real top layer: the asymptotic theorem and its corollaries

`f = c R(x) + q(x, y)`, `c ≠ 0`, `R ∈ ℝ[x₁,…,x_a]` homogeneous of degree `d ≥ 1`, `R ≠ 0`,
`q ∈ ℂ[x, y]` with `deg q < d`. `L = factorialL`. The ratios
`ρ_ℓ = L(f^{2ℓ}) / (c^{2ℓ} L(R^{2ℓ}))` satisfy:

* `factorial_realTop_weak` (Theorem 1.2): along a subsequence for which the probability measures
  `R^{2ℓ} dσ / ∫ R^{2ℓ} dσ` converge weakly to `ν`, `ν` is carried by the maximisers of `|R|` on the
  simplex and `ρ_ℓ → ∫ exp(q_{d-1}(τ,0) / (d c R(τ))) dν`.
* `factorial_realTop_const` (Corollaries 1.2A, 1.2C): if `q_{d-1}(τ,0)/(d c R(τ)) = w` at all
  maximisers then `ρ_ℓ → exp w`.
* `factorial_realTop_halfPlane` (Corollary 1.2B, generalised): if the values
  `u exp(q_{d-1}(τ,0)/(d c R(τ)))` at the maximisers are in the open right half plane, then
  `L(f^{2ℓ}) ≠ 0` for all large `ℓ`.
-/

set_option linter.unusedSectionVars false

open MeasureTheory MvPolynomial Filter Topology Finset
open scoped Nat

@[expose] public section
noncomputable section

namespace SemialgMoments

variable {a b : ℕ}

theorem factorialL_C_mul {σ : Type*} [Fintype σ] (c : ℂ) (p : MvPolynomial σ ℂ) :
    factorialL σ (C c * p) = c * factorialL σ p := by
  rw [C_mul', map_smul, smul_eq_mul]

theorem one_le_of_homogeneous {d : ℕ} (hd : 1 ≤ d) {R : MvPolynomial (Fin a) ℝ}
    (hR : R.IsHomogeneous d) (hR0 : R ≠ 0) : 1 ≤ a := by
  by_contra h
  obtain rfl : a = 0 := by omega
  obtain ⟨α, hα⟩ := MvPolynomial.ne_zero_iff.1 hR0
  have h1 := hR hα
  have h2 : α = 0 := Subsingleton.elim _ _
  rw [h2, Finsupp.weight_apply, Finsupp.sum_zero_index] at h1
  omega

/-- `R ≠ 0` does not vanish identically on the simplex. -/
theorem fcP_ne_zero {d : ℕ} (hd : 1 ≤ d) {R : MvPolynomial (Fin a) ℝ} (hR : R.IsHomogeneous d) (hR0 : R ≠ 0) :
    fcP R ≠ 0 := by
  intro h
  refine hR0 (MvPolynomial.funext_set (fun _ => Set.Ioi (0 : ℝ)) (fun _ => Set.Ioi_infinite 0)
    fun x hx => ?_)
  have hx' : ∀ i, 0 < x i := fun i => hx i (Set.mem_univ i)
  set S := ∑ i, x i
  have hS : 0 < S := by
    have : Nonempty (Fin a) := ⟨⟨0, one_le_of_homogeneous hd hR hR0⟩⟩
    exact Finset.sum_pos (fun i _ => hx' i) Finset.univ_nonempty
  have hτ : S⁻¹ • x ∈ simplex a := ⟨fun i => by
    simp only [Pi.smul_apply, smul_eq_mul]; exact mul_nonneg (inv_nonneg.2 hS.le) (hx' i).le,
    by simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]; exact inv_mul_cancel₀ hS.ne'⟩
  have h1 := congrFun h ⟨S⁻¹ • x, hτ⟩
  simp only [fcP, Pi.zero_apply] at h1
  have h2 := evalR_homogeneous (hR.map Complex.ofRealHom) S (S⁻¹ • x)
  rw [smul_smul, mul_inv_cancel₀ hS.ne', one_smul, evalR_map, evalR_map, h1] at h2
  simp only [Complex.ofReal_zero, mul_zero] at h2 ⊢
  exact_mod_cast h2

theorem topPart_C_mul (n : ℕ) (x : ℂ) (q : MvPolynomial (Fin a ⊕ Fin b) ℂ) (τ : Fin a → ℝ) :
    evalR (topPart n (C x * q)) τ = x * evalR (topPart n q) τ := by
  rw [evalR_topPart, evalR_topPart, map_mul, radialSubst, aeval_C, Polynomial.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply, Polynomial.coeff_C_mul]

/-- `f = c R(x) + q(x, y)`. -/
def realTopPoly (c : ℂ) (R : MvPolynomial (Fin a) ℝ) (q : MvPolynomial (Fin a ⊕ Fin b) ℂ) :
    MvPolynomial (Fin a ⊕ Fin b) ℂ :=
  C c * rename Sum.inl (map Complex.ofRealHom R) + q

/-- `L(f^m) / (c^m L(R^m))`. -/
def realTopRatio (c : ℂ) (R : MvPolynomial (Fin a) ℝ) (q : MvPolynomial (Fin a ⊕ Fin b) ℂ)
    (m : ℕ) : ℂ :=
  factorialL _ (realTopPoly c R q ^ m) / (c ^ m * factorialL _ (map Complex.ofRealHom R ^ m))

/-- **Real top layer, factorial functional, asymptotic form.** -/
theorem factorial_realTopAsymp {d : ℕ} (hd : 1 ≤ d) {R : MvPolynomial (Fin a) ℝ}
    (hR : R.IsHomogeneous d) (hR0 : R ≠ 0) {c : ℂ} (hc : c ≠ 0)
    {q : MvPolynomial (Fin a ⊕ Fin b) ℂ} (hq : q.totalDegree < d) :
    RealTopAsymp (simplexMeasure a) (fcP R)
      (fun τ : simplex a => evalR (topPart (d - 1) q) τ / (d * c))
      (fun m => factorialL _ (realTopPoly c R q ^ m) / (c ^ m * ((d * m + a - 1)! : ℂ))) := by
  have ha := one_le_of_homogeneous hd hR hR0
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  have hq' : (C c⁻¹ * q).totalDegree ≤ e :=
    (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; omega)
  have h := factorial_realTopAsymp_one ha hR hq'
  have hG : (fun τ : simplex a => evalR (topPart e (C c⁻¹ * q)) τ / ((e + 1 : ℕ) : ℂ)) =
      fun τ : simplex a => evalR (topPart (e + 1 - 1) q) τ / (((e + 1 : ℕ) : ℂ) * c) := by
    funext τ
    rw [topPart_C_mul, Nat.add_sub_cancel]
    field_simp
  have hB : (fun m => factorialL _ ((rename Sum.inl (map Complex.ofRealHom R) + C c⁻¹ * q) ^ m) /
      (((e + 1) * m + a - 1)! : ℂ)) = fun m => factorialL _ (realTopPoly c R q ^ m) /
        (c ^ m * (((e + 1) * m + a - 1)! : ℂ)) := by
    funext m
    have e1 : realTopPoly c R q = C c * (rename Sum.inl (map Complex.ofRealHom R) + C c⁻¹ * q) := by
      rw [realTopPoly, mul_add, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hc, C_1, one_mul]
    rw [e1, mul_pow, ← C_pow, factorialL_C_mul]
    have : c ^ m ≠ 0 := pow_ne_zero _ hc
    field_simp
  rw [hG, hB] at h
  exact h

theorem factorialL_pow_eq {d : ℕ} (ha : 1 ≤ a) {R : MvPolynomial (Fin a) ℝ}
    (hR : R.IsHomogeneous d) (l : ℕ) :
    factorialL _ (map Complex.ofRealHom R ^ (2 * l)) =
      ((d * (2 * l) + a - 1)! : ℂ) * (absMoment (simplexMeasure a) (fcP R) (2 * l) : ℂ) := by
  have hh : (map Complex.ofRealHom R ^ (2 * l)).IsHomogeneous (d * (2 * l)) := by
    convert (hR.map Complex.ofRealHom).pow (2 * l) using 1
  rw [factorialL_eq_simplex ha hh, absMoment, ← integral_complex_ofReal]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
  beta_reduce
  rw [evalR, map_pow, ← evalR, evalR_map, ← ofReal_pow_even]
  rfl

theorem realTopRatio_eq {d : ℕ} (ha : 1 ≤ a) {R : MvPolynomial (Fin a) ℝ}
    (hR : R.IsHomogeneous d) {c : ℂ} (q : MvPolynomial (Fin a ⊕ Fin b) ℂ) (l : ℕ) :
    realTopRatio c R q (2 * l) =
      factorialL _ (realTopPoly c R q ^ (2 * l)) / (c ^ (2 * l) * ((d * (2 * l) + a - 1)! : ℂ)) /
        (absMoment (simplexMeasure a) (fcP R) (2 * l) : ℂ) := by
  rw [realTopRatio, factorialL_pow_eq ha hR, div_div, mul_assoc]

theorem integral_fcP_pow_even (R : MvPolynomial (Fin a) ℝ) (l : ℕ) :
    ∫ τ, fcP R τ ^ (2 * l) ∂simplexMeasure a = absMoment (simplexMeasure a) (fcP R) (2 * l) := by
  simp only [absMoment, pow_mul, sq_abs]

/-- **Real top layer, factorial functional.** Along a subsequence `ℓ_j` such that the probability
measures `R^{2ℓ} dσ / ∫ R^{2ℓ} dσ` converge weakly to `ν` (tested against continuous functions), `ν`
is carried by the set of the maximisers of `|R|` on the simplex, and
`L(f^{2ℓ}) / (c^{2ℓ} L(R^{2ℓ})) → ∫ exp(q_{d-1}(τ, 0) / (d c R(τ))) dν(τ)`. -/
theorem factorial_realTop_weak {d : ℕ} (hd : 1 ≤ d) {R : MvPolynomial (Fin a) ℝ}
    (hR : R.IsHomogeneous d) (hR0 : R ≠ 0) {c : ℂ} (hc : c ≠ 0)
    {q : MvPolynomial (Fin a ⊕ Fin b) ℂ} (hq : q.totalDegree < d)
    {l : ℕ → ℕ} (hl : Tendsto l atTop atTop) {ν : Measure (simplex a)} [IsFiniteMeasure ν]
    (hν : ∀ ψ : C(simplex a, ℝ), Tendsto (fun j => (∫ τ, fcP R τ ^ (2 * l j) * ψ τ ∂simplexMeasure a) /
      ∫ τ, fcP R τ ^ (2 * l j) ∂simplexMeasure a) atTop (𝓝 (∫ τ, ψ τ ∂ν))) :
    (∀ᵐ τ ∂ν, IsAbsMax (fcP R) τ) ∧
    Tendsto (fun j => realTopRatio c R q (2 * l j)) atTop
      (𝓝 (∫ τ, Complex.exp (evalR (topPart (d - 1) q) τ / (d * c * fcP R τ)) ∂ν)) := by
  have ha := one_le_of_homogeneous hd hR hR0
  have hν' : ∀ ψ : C(simplex a, ℝ), Tendsto (fun j =>
      (∫ τ, |fcP R τ| ^ (2 * l j) * ψ τ ∂simplexMeasure a) /
        absMoment (simplexMeasure a) (fcP R) (2 * l j)) atTop (𝓝 (∫ τ, ψ τ ∂ν)) := by
    intro ψ
    simpa only [← integral_fcP_pow_even, pow_mul, sq_abs] using hν ψ
  obtain ⟨h1, h2⟩ := (factorial_realTopAsymp hd hR hR0 hc hq).tendsto_of_weak (continuous_fcP R)
    (fcP_ne_zero hd hR hR0) (((continuous_evalR _).comp continuous_subtype_val).div_const _) hl hν'
  refine ⟨h1, ?_⟩
  simp only [div_div] at h2
  refine h2.congr fun j => ?_
  rw [realTopRatio_eq ha hR, div_div]

/-- **Real top layer, factorial functional, top part zero or constant.** If
`q_{d-1}(τ,0) / (d c R(τ)) = w` at all maximisers of `|R|` on the simplex, then
`L(f^{2ℓ}) / (c^{2ℓ} L(R^{2ℓ})) → exp w`. -/
theorem factorial_realTop_const {d : ℕ} (hd : 1 ≤ d) {R : MvPolynomial (Fin a) ℝ}
    (hR : R.IsHomogeneous d) (hR0 : R ≠ 0) {c : ℂ} (hc : c ≠ 0)
    {q : MvPolynomial (Fin a ⊕ Fin b) ℂ} (hq : q.totalDegree < d) {w : ℂ}
    (hw : ∀ τ, IsAbsMax (fcP R) τ → evalR (topPart (d - 1) q) τ / (d * c * fcP R τ) = w) :
    Tendsto (fun l => realTopRatio c R q (2 * l)) atTop (𝓝 (Complex.exp w)) := by
  have ha := one_le_of_homogeneous hd hR hR0
  have h := (factorial_realTopAsymp hd hR hR0 hc hq).tendsto_of_const (continuous_fcP R)
    (fcP_ne_zero hd hR hR0) (((continuous_evalR _).comp continuous_subtype_val).div_const _)
    (w := w) fun τ hτ => by rw [div_div]; exact hw τ hτ
  refine h.congr fun l => ?_
  rw [realTopRatio_eq ha hR, div_div]

theorem eventually_ne_zero_of_ratio {R : MvPolynomial (Fin a) ℝ} {c : ℂ}
    {q : MvPolynomial (Fin a ⊕ Fin b) ℂ} {w : ℂ}
    (h : Tendsto (fun l => realTopRatio c R q (2 * l)) atTop (𝓝 (Complex.exp w))) :
    ∀ᶠ l in atTop, factorialL _ (realTopPoly c R q ^ (2 * l)) ≠ 0 := by
  filter_upwards [h.eventually_ne (Complex.exp_ne_zero w)] with l hl h0
  rw [realTopRatio, h0, zero_div] at hl
  exact hl rfl

/-- **Real top layer, factorial functional, top part zero or constant.** If `q_{d-1}(x, 0) = 0` then
`L(f^{2ℓ}) / (c^{2ℓ} L(R^{2ℓ})) → 1`. -/
theorem factorial_realTop_topPart_zero {d : ℕ} (hd : 1 ≤ d) {R : MvPolynomial (Fin a) ℝ}
    (hR : R.IsHomogeneous d) (hR0 : R ≠ 0) {c : ℂ} (hc : c ≠ 0)
    {q : MvPolynomial (Fin a ⊕ Fin b) ℂ} (hq : q.totalDegree < d) (htop : topPart (d - 1) q = 0) :
    Tendsto (fun l => realTopRatio c R q (2 * l)) atTop (𝓝 1) := by
  have h := factorial_realTop_const hd hR hR0 hc hq (w := 0) fun τ _ => by
    rw [htop, evalR, map_zero, zero_div]
  rwa [Complex.exp_zero] at h

theorem topPart_eq_zero_of_totalDegree {d : ℕ} {q : MvPolynomial (Fin a ⊕ Fin b) ℂ}
    (hq : q.totalDegree + 2 ≤ d) : topPart (d - 1) q = 0 := by
  refine sum_eq_zero fun s hs => ?_
  rw [mem_filter] at hs
  have := xDeg_add_le (le_refl _) hs.1
  omega

/-- **Real top layer, factorial functional, top part zero or constant, degree gap `≥ 2`.** For
`deg q ≤ d - 2` (arbitrary complex `q`, arbitrary extra variables `y`):
`L(f^{2ℓ}) ~ c^{2ℓ} L(R^{2ℓ})`, in particular `L(f^{2ℓ}) ≠ 0` for all large `ℓ`. -/
theorem factorial_realTop_gap_two {d : ℕ} (hd : 1 ≤ d) {R : MvPolynomial (Fin a) ℝ}
    (hR : R.IsHomogeneous d) (hR0 : R ≠ 0) {c : ℂ} (hc : c ≠ 0)
    {q : MvPolynomial (Fin a ⊕ Fin b) ℂ} (hq : q.totalDegree + 2 ≤ d) :
    Tendsto (fun l => realTopRatio c R q (2 * l)) atTop (𝓝 1) ∧
    ∀ᶠ l in atTop, factorialL _ (realTopPoly c R q ^ (2 * l)) ≠ 0 := by
  have h := factorial_realTop_topPart_zero hd hR hR0 hc (by omega)
    (topPart_eq_zero_of_totalDegree hq)
  refine ⟨h, eventually_ne_zero_of_ratio (w := 0) ?_⟩
  rwa [Complex.exp_zero]

/-- **Real top layer, factorial functional, non-vanishing, in a stronger form.** If the values
`u · exp(q_{d-1}(τ,0)/(d c R(τ)))` at all maximisers of `|R|` on the simplex lie in the open right
half plane, then `L(f^{2ℓ}) ≠ 0` for all large `ℓ`. -/
theorem factorial_realTop_halfPlane {d : ℕ} (hd : 1 ≤ d) {R : MvPolynomial (Fin a) ℝ}
    (hR : R.IsHomogeneous d) (hR0 : R ≠ 0) {c : ℂ} (hc : c ≠ 0)
    {q : MvPolynomial (Fin a ⊕ Fin b) ℂ} (hq : q.totalDegree < d) (u : ℂ)
    (hu : ∀ τ, IsAbsMax (fcP R) τ →
      0 < (u * Complex.exp (evalR (topPart (d - 1) q) τ / (d * c * fcP R τ))).re) :
    ∀ᶠ l in atTop, factorialL _ (realTopPoly c R q ^ (2 * l)) ≠ 0 := by
  have h := (factorial_realTopAsymp hd hR hR0 hc hq).eventually_ne_zero (continuous_fcP R)
    (fcP_ne_zero hd hR hR0) (((continuous_evalR _).comp continuous_subtype_val).div_const _) u
    fun τ hτ => by rw [div_div]; exact hu τ hτ
  filter_upwards [h] with l hl h0
  rw [h0, zero_div] at hl
  exact hl rfl

/-- **Real top layer, factorial functional, non-vanishing.** If `q_{d-1}(x, 0)/c` has real
coefficients then `L(f^{2ℓ}) ≠ 0` for all large `ℓ`. -/
theorem factorial_realTop_real {d : ℕ} (hd : 1 ≤ d) {R : MvPolynomial (Fin a) ℝ}
    (hR : R.IsHomogeneous d) (hR0 : R ≠ 0) {c : ℂ} (hc : c ≠ 0)
    {q : MvPolynomial (Fin a ⊕ Fin b) ℂ} (hq : q.totalDegree < d)
    (hreal : ∀ α, (coeff α (topPart (d - 1) q) / c).im = 0) :
    ∀ᶠ l in atTop, factorialL _ (realTopPoly c R q ^ (2 * l)) ≠ 0 := by
  refine factorial_realTop_halfPlane hd hR hR0 hc hq 1 fun τ _ => ?_
  have h1 : (evalR (topPart (d - 1) q) τ / c).im = 0 := by
    conv_lhs => rw [(topPart (d - 1) q).as_sum]
    rw [evalR, map_sum, sum_div, Complex.im_sum]
    refine sum_eq_zero fun α _ => ?_
    rw [← evalR, evalR_monomial, mul_div_right_comm]
    have h2 : ∏ i, ((τ.1 i : ℝ) : ℂ) ^ α i = ((∏ i, τ.1 i ^ α i : ℝ) : ℂ) := by push_cast; rfl
    rw [h2, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add]
    have := hreal α
    rw [this, zero_mul]
  have h3 : evalR (topPart (d - 1) q) τ / (d * c * fcP R τ) =
      (((evalR (topPart (d - 1) q) τ / c).re / (d * fcP R τ) : ℝ) : ℂ) := by
    have h4 : evalR (topPart (d - 1) q) τ / c = (((evalR (topPart (d - 1) q) τ / c).re : ℝ) : ℂ) :=
      Complex.ext rfl (by rw [h1, Complex.ofReal_im])
    rw [Complex.ofReal_div, ← h4]
    push_cast
    ring
  rw [h3, one_mul, ← Complex.ofReal_exp, Complex.ofReal_re]
  exact Real.exp_pos _

/-- **Real top layer, factorial functional, unique maximiser.** If `|R|` has a unique maximiser `τ₀`
on the simplex, then `L(f^{2ℓ}) / (c^{2ℓ} L(R^{2ℓ})) → exp(q_{d-1}(τ₀,0)/(d c R(τ₀))) ≠ 0`, for
every complex `q` with `deg q < d`. -/
theorem factorial_realTop_unique {d : ℕ} (hd : 1 ≤ d) {R : MvPolynomial (Fin a) ℝ}
    (hR : R.IsHomogeneous d) (hR0 : R ≠ 0) {c : ℂ} (hc : c ≠ 0)
    {q : MvPolynomial (Fin a ⊕ Fin b) ℂ} (hq : q.totalDegree < d) {τ₀ : simplex a}
    (huniq : ∀ τ, IsAbsMax (fcP R) τ → τ = τ₀) :
    Tendsto (fun l => realTopRatio c R q (2 * l)) atTop
      (𝓝 (Complex.exp (evalR (topPart (d - 1) q) τ₀ / (d * c * fcP R τ₀)))) ∧
    ∀ᶠ l in atTop, factorialL _ (realTopPoly c R q ^ (2 * l)) ≠ 0 := by
  have h := factorial_realTop_const hd hR hR0 hc hq fun τ hτ => by rw [huniq τ hτ]
  exact ⟨h, eventually_ne_zero_of_ratio h⟩

/-! ### Example: `R = x₁ ⋯ x_a` -/

/-- The barycentre of the simplex. -/
def barycentre (a : ℕ) (ha : 1 ≤ a) : simplex a :=
  ⟨fun _ => 1 / (a : ℝ), fun _ => by positivity, by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : (a : ℝ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
    field_simp⟩

theorem fcP_prod (τ : simplex a) : fcP (∏ i : Fin a, X i : MvPolynomial (Fin a) ℝ) τ = ∏ i, τ.1 i := by
  simp [fcP]

/-- By the AM-GM inequality, `x₁ ⋯ x_a` has the unique maximiser `(1/a, …, 1/a)` on the simplex. -/
theorem isAbsMax_prod_iff (ha : 1 ≤ a) {τ : simplex a}
    (h : IsAbsMax (fcP (∏ i : Fin a, X i : MvPolynomial (Fin a) ℝ)) τ) : τ = barycentre a ha := by
  have hτ0 : ∀ i, 0 ≤ τ.1 i := τ.2.1
  have ha0 : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have h1 := h (barycentre a ha)
  rw [fcP_prod, fcP_prod, abs_of_nonneg (prod_nonneg fun i _ => hτ0 i),
    abs_of_nonneg (prod_nonneg fun i _ => (barycentre a ha).2.1 i)] at h1
  simp only [barycentre, prod_const, card_univ, Fintype.card_fin] at h1
  have hw : ∀ i ∈ (univ : Finset (Fin a)), (0 : ℝ) < 1 / a := fun _ _ => by positivity
  have hw' : ∑ _i : Fin a, (1 / a : ℝ) = 1 := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
  have hAM := Real.geom_mean_le_arith_mean_weighted univ (fun _ => (1 / a : ℝ)) τ.1
    (fun i hi => (hw i hi).le) hw' (fun i _ => hτ0 i)
  have hsum : ∑ i, (1 / a : ℝ) * τ.1 i = 1 / a := by rw [← mul_sum, τ.2.2, mul_one]
  rw [hsum] at hAM
  have hGM : 1 / (a : ℝ) ≤ ∏ i, τ.1 i ^ (1 / (a : ℝ)) := by
    rw [Real.finsetProd_rpow _ _ fun i _ => hτ0 i]
    have h2 := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ 1 / a by positivity)
    rw [one_div (a : ℝ), Real.pow_rpow_inv_natCast (by positivity) (by omega)] at h2
    rwa [one_div]
  have heq := (Real.geom_mean_eq_arith_mean_weighted_iff_of_pos univ (fun _ => (1 / a : ℝ)) τ.1
    hw hw' (fun i _ => hτ0 i)).1 (by rw [hsum]; linarith)
  apply Subtype.ext
  funext i
  have h3 : ∑ j, τ.1 j = a * τ.1 i := by
    rw [sum_congr rfl fun j _ => heq j (mem_univ j) i (mem_univ i), sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  rw [τ.2.2] at h3
  simp only [barycentre]
  field_simp
  linarith

theorem isHomogeneous_prod_X (a : ℕ) : (∏ i : Fin a, X i : MvPolynomial (Fin a) ℝ).IsHomogeneous a := by
  have := IsHomogeneous.prod (univ : Finset (Fin a)) (fun i => (X i : MvPolynomial (Fin a) ℝ))
    (fun _ => 1) fun i _ => isHomogeneous_X ℝ i
  simpa using this

theorem prod_X_ne_zero (a : ℕ) : (∏ i : Fin a, X i : MvPolynomial (Fin a) ℝ) ≠ 0 := by
  intro h
  have := congrArg (eval fun _ => (1 : ℝ)) h
  simp at this

/-- **Real top layer, factorial functional, unique maximiser for `x₁ ⋯ x_a`.** For `c ≠ 0` and every
complex `q(x, y)` of degree `< a`, `L((c x₁⋯x_a + q)^{2ℓ}) ≠ 0` for all large `ℓ`, and the
normalised ratio converges to `exp(a^{a-1} q_{a-1}(1/a, …, 1/a; 0) / c)`. -/
theorem factorial_prod_top (ha : 1 ≤ a) {c : ℂ} (hc : c ≠ 0) {q : MvPolynomial (Fin a ⊕ Fin b) ℂ}
    (hq : q.totalDegree < a) :
    Tendsto (fun l => realTopRatio c (∏ i : Fin a, X i) q (2 * l)) atTop
      (𝓝 (Complex.exp (evalR (topPart (a - 1) q) (barycentre a ha) /
        (a * c * fcP (∏ i : Fin a, X i) (barycentre a ha))))) ∧
    ∀ᶠ l in atTop, factorialL _ (realTopPoly c (∏ i : Fin a, X i) q ^ (2 * l)) ≠ 0 :=
  factorial_realTop_unique ha (isHomogeneous_prod_X a) (prod_X_ne_zero a) hc hq
    fun _ hτ => isAbsMax_prod_iff ha hτ

end SemialgMoments

end
