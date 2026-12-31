module

public import SemialgMoments.New.GaussRealTop
public import SemialgMoments.New.RealTopFactorialCor

/-!
# Gaussian integrals with a real top layer: the asymptotic theorem and its corollaries

`f = c R(x) + q(x)`, `c ≠ 0`, `R ∈ ℝ[x₁,…,x_n]` homogeneous of degree `d ≥ 2`, `R ≠ 0`,
`q ∈ ℂ[x]` of degree `≤ d - 2`, `E(g) = ∫_{ℝ^n} g(x) exp(-|x|²) dx` (`gaussL`).
With `p_{d-2}` the homogeneous part of degree `d - 2` of `q`, the ratios
`E(f^{2ℓ}) / (c^{2ℓ} E(R^{2ℓ}))` satisfy:

* `gauss_realTop_weak` (the asymptotic theorem): along a subsequence for which
  `R^{2ℓ} dσ / ∫ R^{2ℓ} dσ` converges weakly to `ν` (on the unit sphere), the limit is
  `∫ exp(2 p_{d-2}/(d c R)) dν`;
* `gauss_realTop_const`: limit `exp w` if `2 p_{d-2}/(d c R) = w` at all maximisers of `|R|`;
* `gauss_realTop_gap_three` (item 1): `deg q ≤ d - 3` gives the limit `1`;
* `gauss_realTop_real` (item 2): `p_{d-2}/c` real gives `E(f^{2ℓ}) ≠ 0` for large `ℓ`;
* `gauss_realTop_antipodal` (item 3): maximisers `±ω₀` only gives the limit
  `exp(2 p_{d-2}(ω₀)/(d c R(ω₀)))`.
-/

set_option linter.unusedSectionVars false

open MeasureTheory MvPolynomial Filter Topology Finset Metric
open scoped Nat

@[expose] public section
noncomputable section

namespace SemialgMoments

variable {n : ℕ}

/-- `f = c R + q`. -/
def gaussTopPoly (c : ℂ) (R : MvPolynomial (Fin n) ℝ) (q : MvPolynomial (Fin n) ℂ) :
    MvPolynomial (Fin n) ℂ :=
  C c * map Complex.ofRealHom R + q

/-- `E(f^m) / (c^m E(R^m))`. -/
def gaussRatio (c : ℂ) (R : MvPolynomial (Fin n) ℝ) (q : MvPolynomial (Fin n) ℂ) (m : ℕ) : ℂ :=
  gaussL n (gaussTopPoly c R q ^ m) / (c ^ m * gaussL n (map Complex.ofRealHom R ^ m))

/-- The part of `q` of degree `d - 2` on the sphere. -/
def gTop (d : ℕ) (q : MvPolynomial (Fin n) ℂ) (ω : eSphere n) : ℂ :=
  evalR (homogeneousComponent (d - 2) q) (WithLp.ofLp (ω : EuclideanSpace ℝ (Fin n)))

/-- **Real top layer, Gaussian case, asymptotic form.** -/
theorem gauss_realTopAsymp {d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d) {R : MvPolynomial (Fin n) ℝ}
    (hR : R.IsHomogeneous d) {c : ℂ} (hc : c ≠ 0) {q : MvPolynomial (Fin n) ℂ}
    (hq : q.totalDegree + 2 ≤ d) :
    RealTopAsymp (eSphereMeasure n) (gP R) (fun ω => 2 * gTop d q ω / (d * c))
      (fun m => gaussL n (gaussTopPoly c R q ^ m) / (c ^ m * (gNorm n d m : ℂ))) := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 2 := ⟨d - 2, by omega⟩
  have hq' : (C c⁻¹ * q).totalDegree ≤ e :=
    (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; omega)
  have h := gauss_realTopAsymp_one hn hR hq'
  have hG : (fun ω : eSphere n => 2 * evalR (homogeneousComponent e (C c⁻¹ * q))
      (WithLp.ofLp (ω : EuclideanSpace ℝ (Fin n))) / ((e + 2 : ℕ) : ℂ)) =
      fun ω => 2 * gTop (e + 2) q ω / (((e + 2 : ℕ) : ℂ) * c) := by
    funext ω
    rw [homogeneousComponent_C_mul, gTop, Nat.add_sub_cancel, evalR, map_mul, eval_C, ← evalR]
    field_simp
  have hB : (fun m => gaussL n ((map Complex.ofRealHom R + C c⁻¹ * q) ^ m) /
      (gNorm n (e + 2) m : ℂ)) = fun m => gaussL n (gaussTopPoly c R q ^ m) /
        (c ^ m * (gNorm n (e + 2) m : ℂ)) := by
    funext m
    have e1 : gaussTopPoly c R q = C c * (map Complex.ofRealHom R + C c⁻¹ * q) := by
      rw [gaussTopPoly, mul_add, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hc, C_1, one_mul]
    rw [e1, mul_pow, ← C_pow, gaussL_C_mul]
    have : c ^ m ≠ 0 := pow_ne_zero _ hc
    field_simp
  rw [hG, hB] at h
  exact h

theorem gaussL_pow_eq {d : ℕ} (hn : 1 ≤ n) {R : MvPolynomial (Fin n) ℝ} (hR : R.IsHomogeneous d)
    (l : ℕ) : gaussL n (map Complex.ofRealHom R ^ (2 * l)) =
      (gNorm n d (2 * l) : ℂ) * (absMoment (eSphereMeasure n) (gP R) (2 * l) : ℂ) := by
  have hh : (map Complex.ofRealHom R ^ (2 * l)).IsHomogeneous (d * (2 * l)) := by
    convert (hR.map Complex.ofRealHom).pow (2 * l) using 1
  rw [gaussL_eq_sphere hn hh, absMoment, ← integral_complex_ofReal, gNorm]
  congr 1
  · push_cast; ring_nf
  · refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    beta_reduce
    rw [evalR, map_pow, ← evalR, evalR_map, ← ofReal_pow_even (gP R) ω l]
    rfl

theorem gaussRatio_eq {d : ℕ} (hn : 1 ≤ n) {R : MvPolynomial (Fin n) ℝ} (hR : R.IsHomogeneous d)
    {c : ℂ} (q : MvPolynomial (Fin n) ℂ) (l : ℕ) :
    gaussRatio c R q (2 * l) = gaussL n (gaussTopPoly c R q ^ (2 * l)) /
      (c ^ (2 * l) * (gNorm n d (2 * l) : ℂ)) / (absMoment (eSphereMeasure n) (gP R) (2 * l) : ℂ) := by
  rw [gaussRatio, gaussL_pow_eq hn hR, div_div, mul_assoc]

theorem gP_ne_zero {d : ℕ} (hd : 1 ≤ d) {R : MvPolynomial (Fin n) ℝ} (hR : R.IsHomogeneous d)
    (hR0 : R ≠ 0) : gP R ≠ 0 := by
  intro h
  refine hR0 (MvPolynomial.funext fun x => ?_)
  rw [map_zero]
  by_cases hx : (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n)) = 0
  · have hx0 : x = 0 := by
      have := congrArg WithLp.ofLp hx
      simpa using this
    have h1 := evalR_homogeneous (hR.map Complex.ofRealHom) 0 x
    rw [hx0, zero_smul, evalR_map, Complex.ofReal_zero, zero_pow (by omega),
      zero_mul] at h1
    rw [hx0]
    exact_mod_cast h1
  · set ρ := ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖
    have hρ : 0 < ρ := norm_pos_iff.2 hx
    let ω : eSphere n := ⟨ρ⁻¹ • WithLp.toLp 2 x, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hρ.ne']⟩
    have h1 := congrFun h ω
    simp only [gP, Pi.zero_apply, ω, WithLp.ofLp_smul] at h1
    have h2 := evalR_homogeneous (hR.map Complex.ofRealHom) ρ (ρ⁻¹ • x)
    rw [smul_smul, mul_inv_cancel₀ hρ.ne', one_smul, evalR_map, evalR_map, h1] at h2
    simp only [Complex.ofReal_zero, mul_zero] at h2
    exact_mod_cast h2

/-- **Real top layer, Gaussian case.** -/
theorem gauss_realTop_weak {d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d) {R : MvPolynomial (Fin n) ℝ}
    (hR : R.IsHomogeneous d) (hR0 : R ≠ 0) {c : ℂ} (hc : c ≠ 0) {q : MvPolynomial (Fin n) ℂ}
    (hq : q.totalDegree + 2 ≤ d) {l : ℕ → ℕ} (hl : Tendsto l atTop atTop)
    {ν : Measure (eSphere n)} [IsFiniteMeasure ν]
    (hν : ∀ ψ : C(eSphere n, ℝ), Tendsto (fun j => (∫ ω, gP R ω ^ (2 * l j) * ψ ω ∂eSphereMeasure n) /
      ∫ ω, gP R ω ^ (2 * l j) ∂eSphereMeasure n) atTop (𝓝 (∫ ω, ψ ω ∂ν))) :
    (∀ᵐ ω ∂ν, IsAbsMax (gP R) ω) ∧
    Tendsto (fun j => gaussRatio c R q (2 * l j)) atTop
      (𝓝 (∫ ω, Complex.exp (2 * gTop d q ω / (d * c * gP R ω)) ∂ν)) := by
  have hν' : ∀ ψ : C(eSphere n, ℝ), Tendsto (fun j =>
      (∫ ω, |gP R ω| ^ (2 * l j) * ψ ω ∂eSphereMeasure n) /
        absMoment (eSphereMeasure n) (gP R) (2 * l j)) atTop (𝓝 (∫ ω, ψ ω ∂ν)) := by
    intro ψ
    simpa only [absMoment, pow_mul, sq_abs] using hν ψ
  obtain ⟨h1, h2⟩ := (gauss_realTopAsymp hn hd hR hc hq).tendsto_of_weak (continuous_gP R)
    (gP_ne_zero (by omega) hR hR0)
    ((continuous_const.mul (continuous_evalR_sphere _)).div_const _) hl hν'
  refine ⟨h1, ?_⟩
  simp only [div_div] at h2
  refine h2.congr fun j => ?_
  rw [gaussRatio_eq hn hR, div_div]

/-- **Real top layer, Gaussian case, constant case.** -/
theorem gauss_realTop_const {d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d) {R : MvPolynomial (Fin n) ℝ}
    (hR : R.IsHomogeneous d) (hR0 : R ≠ 0) {c : ℂ} (hc : c ≠ 0) {q : MvPolynomial (Fin n) ℂ}
    (hq : q.totalDegree + 2 ≤ d) {w : ℂ}
    (hw : ∀ ω, IsAbsMax (gP R) ω → 2 * gTop d q ω / (d * c * gP R ω) = w) :
    Tendsto (fun l => gaussRatio c R q (2 * l)) atTop (𝓝 (Complex.exp w)) ∧
    ∀ᶠ l in atTop, gaussL n (gaussTopPoly c R q ^ (2 * l)) ≠ 0 := by
  have h := (gauss_realTopAsymp hn hd hR hc hq).tendsto_of_const (continuous_gP R)
    (gP_ne_zero (by omega) hR hR0)
    ((continuous_const.mul (continuous_evalR_sphere _)).div_const _)
    (w := w) fun ω hω => by rw [div_div]; exact hw ω hω
  have h' : Tendsto (fun l => gaussRatio c R q (2 * l)) atTop (𝓝 (Complex.exp w)) :=
    h.congr fun l => by rw [gaussRatio_eq hn hR, div_div]
  refine ⟨h', ?_⟩
  filter_upwards [h'.eventually_ne (Complex.exp_ne_zero w)] with l hl h0
  rw [gaussRatio, h0, zero_div] at hl
  exact hl rfl

/-- **Real top layer, Gaussian case, item 1.** If `deg q ≤ d - 3` then
`E(f^{2ℓ}) ~ c^{2ℓ} E(R^{2ℓ})`. -/
theorem gauss_realTop_gap_three {d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d) {R : MvPolynomial (Fin n) ℝ}
    (hR : R.IsHomogeneous d) (hR0 : R ≠ 0) {c : ℂ} (hc : c ≠ 0) {q : MvPolynomial (Fin n) ℂ}
    (hq : q.totalDegree + 3 ≤ d) :
    Tendsto (fun l => gaussRatio c R q (2 * l)) atTop (𝓝 1) ∧
    ∀ᶠ l in atTop, gaussL n (gaussTopPoly c R q ^ (2 * l)) ≠ 0 := by
  have h := gauss_realTop_const hn hd hR hR0 hc (q := q) (by omega) (w := 0) fun ω _ => by
    rw [gTop, homogeneousComponent_eq_zero (d - 2) q (by omega), evalR, map_zero, mul_zero, zero_div]
  rwa [Complex.exp_zero] at h

/-- **Real top layer, Gaussian case, item 2.** If `p_{d-2}/c` has real coefficients then
`E(f^{2ℓ}) ≠ 0` for all large `ℓ`. -/
theorem gauss_realTop_real {d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d) {R : MvPolynomial (Fin n) ℝ}
    (hR : R.IsHomogeneous d) (hR0 : R ≠ 0) {c : ℂ} (hc : c ≠ 0) {q : MvPolynomial (Fin n) ℂ}
    (hq : q.totalDegree + 2 ≤ d)
    (hreal : ∀ α, (coeff α (homogeneousComponent (d - 2) q) / c).im = 0) :
    ∀ᶠ l in atTop, gaussL n (gaussTopPoly c R q ^ (2 * l)) ≠ 0 := by
  have h := (gauss_realTopAsymp hn hd hR hc hq).eventually_ne_zero (continuous_gP R)
    (gP_ne_zero (by omega) hR hR0)
    ((continuous_const.mul (continuous_evalR_sphere _)).div_const _) 1 fun ω _ => by
      have h1 : (gTop d q ω / c).im = 0 := by
        rw [gTop]
        conv_lhs => rw [(homogeneousComponent (d - 2) q).as_sum]
        rw [evalR, map_sum, sum_div, Complex.im_sum]
        refine sum_eq_zero fun α _ => ?_
        rw [← evalR, evalR_monomial, mul_div_right_comm]
        have h2 : ∏ i, (((WithLp.ofLp (ω : EuclideanSpace ℝ (Fin n))) i : ℝ) : ℂ) ^ α i =
            ((∏ i, (WithLp.ofLp (ω : EuclideanSpace ℝ (Fin n))) i ^ α i : ℝ) : ℂ) := by
          push_cast; rfl
        rw [h2, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add,
          hreal α, zero_mul]
      have h3 : 2 * gTop d q ω / (d * c) / gP R ω =
          ((2 * (gTop d q ω / c).re / (d * gP R ω) : ℝ) : ℂ) := by
        have h4 : gTop d q ω / c = (((gTop d q ω / c).re : ℝ) : ℂ) :=
          Complex.ext rfl (by rw [h1, Complex.ofReal_im])
        rw [Complex.ofReal_div, Complex.ofReal_mul, ← h4]
        push_cast
        ring
      rw [h3, one_mul, ← Complex.ofReal_exp, Complex.ofReal_re]
      exact Real.exp_pos _
  filter_upwards [h] with l hl h0
  rw [h0, zero_div] at hl
  exact hl rfl

/-- **Real top layer, Gaussian case, item 3.** If the maximisers of `|R|` on the sphere are among
`±ω₀`, then `E(f^{2ℓ})/(c^{2ℓ} E(R^{2ℓ})) → exp(2 p_{d-2}(ω₀)/(d c R(ω₀)))`; in particular
`E(f^{2ℓ}) ≠ 0` for all large `ℓ`. -/
theorem gauss_realTop_antipodal {d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d) {R : MvPolynomial (Fin n) ℝ}
    (hR : R.IsHomogeneous d) (hR0 : R ≠ 0) {c : ℂ} (hc : c ≠ 0) {q : MvPolynomial (Fin n) ℂ}
    (hq : q.totalDegree + 2 ≤ d) {ω₀ : eSphere n}
    (hmax : ∀ ω, IsAbsMax (gP R) ω →
      (ω : EuclideanSpace ℝ (Fin n)) = ω₀ ∨ (ω : EuclideanSpace ℝ (Fin n)) = -ω₀) :
    Tendsto (fun l => gaussRatio c R q (2 * l)) atTop
      (𝓝 (Complex.exp (2 * gTop d q ω₀ / (d * c * gP R ω₀)))) ∧
    ∀ᶠ l in atTop, gaussL n (gaussTopPoly c R q ^ (2 * l)) ≠ 0 := by
  refine gauss_realTop_const hn hd hR hR0 hc hq fun ω hω => ?_
  rcases hmax ω hω with h | h
  · have : ω = ω₀ := Subtype.ext h
    rw [this]
  · have hx : WithLp.ofLp (ω : EuclideanSpace ℝ (Fin n)) =
        (-1 : ℝ) • WithLp.ofLp (ω₀ : EuclideanSpace ℝ (Fin n)) := by
      rw [h, neg_one_smul, WithLp.ofLp_neg]
    have hP : (gP R ω : ℂ) = (-1 : ℂ) ^ d * gP R ω₀ := by
      simp only [gP]
      rw [← evalR_map, ← evalR_map, hx, evalR_homogeneous (hR.map Complex.ofRealHom)]
      push_cast; ring
    have hT : gTop d q ω = (-1 : ℂ) ^ (d - 2) * gTop d q ω₀ := by
      rw [gTop, gTop, hx, evalR_homogeneous (homogeneousComponent_isHomogeneous (d - 2) q)]
      push_cast; ring
    have hd' : (-1 : ℂ) ^ d = (-1) ^ (d - 2) := by
      obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
      rw [Nat.add_sub_cancel, pow_add]; norm_num
    rw [hP, hT, hd']
    have : ((-1 : ℂ) ^ (d - 2)) ≠ 0 := pow_ne_zero _ (by norm_num)
    by_cases h0 : (gP R ω₀ : ℂ) = 0
    · rw [h0]; simp
    · field_simp

end SemialgMoments

end
