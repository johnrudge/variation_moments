module

public import SemialgMoments.New.DiscMoments
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
public import Mathlib.RingTheory.Complex

/-!
# Holomorphic witnesses (the holomorphic witness bound)

The mechanism: for an injective polynomial `P` with `P 0 = 0`, the area moments of the image
`P '' 𝔻` pull back to integrals over `𝔻` against the Jacobian `‖P'‖²`, and orthogonality
(`integral_disc_orthogonal`) kills every moment from `deg P` on.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments

open MeasureTheory Metric Complex

/-- The real Jacobian determinant of a holomorphic map is `‖f'‖²`. -/
theorem det_fderiv_holomorphic {f : ℂ → ℂ} {w : ℂ} (hf : DifferentiableAt ℂ f w) :
    (fderiv ℝ f w).det = ‖deriv f w‖ ^ 2 := by
  have hg : (fderiv ℂ f w) = ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv f w) := by
    ext x
    rw [ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
      fderiv_eq_smul_deriv]
  rw [hf.fderiv_restrictScalars ℝ, ContinuousLinearMap.det,
    ContinuousLinearMap.coe_restrictScalars, LinearMap.det_restrictScalars]
  rw [show (fderiv ℂ f w : ℂ →ₗ[ℂ] ℂ).det = deriv f w from ?_]
  · rw [Algebra.norm_complex_apply, normSq_eq_norm_sq]
  · rw [show ((fderiv ℂ f w : ℂ →ₗ[ℂ] ℂ)) = ((ContinuousLinearMap.smulRight
      (1 : ℂ →L[ℂ] ℂ) (deriv f w) : ℂ →L[ℂ] ℂ) : ℂ →ₗ[ℂ] ℂ) from by rw [hg]]
    exact ContinuousLinearMap.det_smulRight _ _ |>.trans (by simp)

/-- **Area change of variables for an injective polynomial.**  The Jacobian is `‖P'‖²`. -/
theorem integral_image_ball {P : Polynomial ℂ}
    (hinj : Set.InjOn (fun w => P.eval w) (ball 0 1)) (g : ℂ → ℂ) :
    ∫ z in (fun w => P.eval w) '' (ball (0 : ℂ) 1), g z
      = ∫ w in ball (0 : ℂ) 1, ‖(Polynomial.derivative P).eval w‖ ^ 2 • g (P.eval w) := by
  rw [integral_image_eq_integral_abs_det_fderiv_smul (μ := volume) measurableSet_ball
    (f' := fun w => fderiv ℝ (fun w => P.eval w) w)
    (fun x _ => ((P.differentiableAt.restrictScalars ℝ).hasFDerivAt).hasFDerivWithinAt) hinj g]
  refine setIntegral_congr_fun measurableSet_ball fun w _ => ?_
  rw [det_fderiv_holomorphic P.differentiableAt, Polynomial.deriv,
    abs_of_nonneg (by positivity)]

/-- Integrating over the unit ball is integrating against `disc`. -/
theorem integral_ball_eq_disc (h : ℂ → ℂ) :
    ∫ w in ball (0 : ℂ) 1, h w = ∫ w : ℂ, h w * disc w := by
  rw [← integral_indicator measurableSet_ball]
  congr 1; ext w; by_cases hw : w ∈ ball (0 : ℂ) 1 <;> simp [disc, Set.indicator, hw]

/-- **The holomorphic witness bound, the vanishing half.**  If `P` is a nonconstant polynomial with
`P 0 = 0` that is injective on the unit disc, then every area moment of `P '' 𝔻` of order at least
`deg P` vanishes: `P` itself is a witness of degree `deg P`. -/
theorem moment_image_eq_zero {P : Polynomial ℂ} {j : ℕ}
    (hP : P.natDegree ≠ 0) (h0 : P.eval 0 = 0)
    (hinj : Set.InjOn (fun w => P.eval w) (ball 0 1)) (hj : P.natDegree ≤ j) :
    ∫ z in (fun w => P.eval w) '' (ball (0 : ℂ) 1), z ^ j = 0 := by
  classical
  have hXdvd : (Polynomial.X : Polynomial ℂ) ∣ P := by
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]; exact h0
  have hFcoeff : ∀ k, k < j → (P ^ j * Polynomial.derivative P).coeff k = 0 := by
    intro k hk
    obtain ⟨Q, hQ⟩ := hXdvd
    have hdvd : (Polynomial.X : Polynomial ℂ) ^ j ∣ P ^ j * Polynomial.derivative P := by
      refine Dvd.dvd.mul_right ?_ _
      rw [hQ, mul_pow]; exact dvd_mul_right _ _
    obtain ⟨R, hR⟩ := hdvd
    rw [hR, Polynomial.coeff_X_pow_mul']
    simp [Nat.not_le.mpr hk]
  have hGdeg : (Polynomial.derivative P).natDegree < j :=
    lt_of_lt_of_le (Polynomial.natDegree_derivative_lt hP) hj
  have hint : ∀ w : ℂ, (‖(Polynomial.derivative P).eval w‖ ^ 2 : ℝ) • (P.eval w) ^ j
      = (P ^ j * Polynomial.derivative P).eval w *
        (starRingEnd ℂ) ((Polynomial.derivative P).eval w) := by
    intro w
    have hc : ((‖(Polynomial.derivative P).eval w‖ ^ 2 : ℝ) : ℂ)
        = (Polynomial.derivative P).eval w * (starRingEnd ℂ) ((Polynomial.derivative P).eval w) := by
      rw [Complex.mul_conj, normSq_eq_norm_sq]
    rw [Complex.real_smul, hc]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow]
    ring
  rw [integral_image_ball hinj (fun z => z ^ j)]
  show ∫ w in ball (0 : ℂ) 1,
    (‖(Polynomial.derivative P).eval w‖ ^ 2 : ℝ) • (P.eval w) ^ j = 0
  simp_rw [hint]
  rw [integral_ball_eq_disc, integral_disc_orthogonal hFcoeff hGdeg]

/-! ### The balancing step

The minimum of `k + l` subject to `k l ≥ n` is `⌈2√n⌉`, since the largest product at sum `s` is
`⌊s²/4⌋`.  Both halves are elementary and are recorded here in the integer form that
avoids real ceilings: the reachable sums `s` are exactly those with `s² ≥ 4n`. -/

/-- AM–GM: a product of at least `n` forces the sum to satisfy `(k+l)² ≥ 4n`. -/
theorem four_mul_le_sq_of_le_mul {k l n : ℕ} (h : n ≤ k * l) : 4 * n ≤ (k + l) ^ 2 := by
  nlinarith [Nat.zero_le ((k - l) ^ 2), sq_nonneg ((k : ℤ) - (l : ℤ))]

/-- The largest product at sum `s` is `⌊s²/4⌋`: if `s² ≥ 4n` and `s ≥ 2` then the sum `s` is
actually achieved by a balanced pair. -/
theorem exists_balanced {s n : ℕ} (hs : 2 ≤ s) (h : 4 * n ≤ s ^ 2) :
    ∃ k l : ℕ, 1 ≤ k ∧ 1 ≤ l ∧ k + l = s ∧ n ≤ k * l := by
  rcases Nat.even_or_odd s with ⟨m, hm⟩ | ⟨m, hm⟩
  · subst hm
    exact ⟨m, m, by omega, by omega, by omega, by nlinarith⟩
  · subst hm
    exact ⟨m, m + 1, by omega, by omega, by omega, by nlinarith⟩

/-- `z^d` is integrable on the image of the disc: that image is bounded. -/
theorem integrableOn_image_pow (P : Polynomial ℂ) (d : ℕ) :
    IntegrableOn (fun z : ℂ => z ^ d) ((fun w => P.eval w) '' (ball (0 : ℂ) 1)) volume := by
  obtain ⟨R, hR⟩ : ∃ R : ℝ, (fun w => P.eval w) '' (ball (0 : ℂ) 1) ⊆ closedBall 0 R := by
    have hc : IsCompact ((fun w => P.eval w) '' (closedBall (0 : ℂ) 1)) :=
      (isCompact_closedBall 0 1).image (P.continuous_aeval.comp continuous_id)
    obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall 0
    exact ⟨R, (Set.image_mono ball_subset_closedBall).trans hR⟩
  exact ((continuous_pow d).continuousOn.integrableOn_compact
    (isCompact_closedBall 0 R)).mono_set hR

/-- Every moment of a two-term combination `b z^k + c z^{k+1}` on `P '' 𝔻`, for `m ≥ 2` and
`2k ≥ deg P`, vanishes term by term. -/
theorem integral_image_two_term {P : Polynomial ℂ} {k m : ℕ} (b c : ℂ)
    (hP : P.natDegree ≠ 0) (h0 : P.eval 0 = 0)
    (hinj : Set.InjOn (fun w => P.eval w) (ball 0 1))
    (hk : P.natDegree ≤ k * m) :
    ∫ z in (fun w => P.eval w) '' (ball (0 : ℂ) 1), (b * z ^ k + c * z ^ (k + 1)) ^ m = 0 := by
  have hexp : ∀ z : ℂ, (b * z ^ k + c * z ^ (k + 1)) ^ m
      = ∑ r ∈ Finset.range (m + 1),
          (b ^ r * c ^ (m - r) * (m.choose r : ℂ)) * z ^ (k * m + (m - r)) := by
    intro z
    rw [add_pow]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr' : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hid : k * r + (k + 1) * (m - r) = k * m + (m - r) := by
      have hsum : r + (m - r) = m := by omega
      calc k * r + (k + 1) * (m - r)
          = k * (r + (m - r)) + (m - r) := by ring
        _ = k * m + (m - r) := by rw [hsum]
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul,
      show b ^ r * z ^ (k * r) * (c ^ (m - r) * z ^ ((k + 1) * (m - r))) * (m.choose r : ℂ)
        = b ^ r * c ^ (m - r) * (m.choose r : ℂ) * (z ^ (k * r) * z ^ ((k + 1) * (m - r)))
        from by ring, ← pow_add, hid]
  simp_rw [hexp]
  rw [MeasureTheory.integral_finsetSum _ (fun r _ =>
    ((integrableOn_image_pow P _).const_mul _))]
  refine Finset.sum_eq_zero fun r hr => ?_
  rw [MeasureTheory.integral_const_mul,
    moment_image_eq_zero hP h0 hinj (le_trans hk (by omega)), mul_zero]

/-- **The general vanishing lemma behind the holomorphic witness bound.**  For any polynomial `g`,
the observable `z^k · g(z)` has vanishing `m`-th moment on `P 𝔻` as soon as `deg P ≤ k·m`: every
exponent appearing in `(z^k g(z))^m = z^{km} g(z)^m` is at least `km`, and those moments vanish.

This is the `l`-term form of `integral_image_two_term` (take `g = Σ bᵢ zⁱ`), and it is what makes
the balanced choice `k ≈ l ≈ √n` possible.  It is unconditional; what the full bound
`δ(P𝔻) ≤ ⌈2√n⌉ - 1` still needs is the *solvability* of the remaining low-order conditions,
which is the projective dimension theorem. -/
theorem integral_image_pow_mul {P : Polynomial ℂ} {k m : ℕ} (g : Polynomial ℂ)
    (hP : P.natDegree ≠ 0) (h0 : P.eval 0 = 0)
    (hinj : Set.InjOn (fun w => P.eval w) (ball 0 1)) (hk : P.natDegree ≤ k * m) :
    ∫ z in (fun w => P.eval w) '' (ball (0 : ℂ) 1), (z ^ k * g.eval z) ^ m = 0 := by
  classical
  have hrw : ∀ z : ℂ, (z ^ k * g.eval z) ^ m
      = ∑ j ∈ (g ^ m).support, (g ^ m).coeff j * z ^ (k * m + j) := by
    intro z
    rw [mul_pow, ← pow_mul, ← Polynomial.eval_pow]
    rw [Polynomial.eval_eq_sum, Polynomial.sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [pow_add]; ring
  simp_rw [hrw]
  rw [MeasureTheory.integral_finsetSum _
    (fun j _ => (integrableOn_image_pow P (k * m + j)).const_mul _)]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [MeasureTheory.integral_const_mul,
    moment_image_eq_zero hP h0 hinj (le_trans hk (Nat.le_add_right _ _)), mul_zero]

/-- The expansion behind `integral_image_pow_mul`, kept as an identity: the `m`-th moment of
`z^k g(z)` is the corresponding combination of the moments `∫ z^{km+j}`.  Summing over a fixed
range rather than over the support is what lets the coefficients of `g` be treated as unknowns,
so that each surviving moment condition becomes an honest polynomial in them. -/
theorem integral_image_pow_mul_eq {P : Polynomial ℂ} (k m N : ℕ) (g : Polynomial ℂ)
    (hN : (g ^ m).natDegree < N) :
    ∫ z in (fun w => P.eval w) '' (ball (0 : ℂ) 1), (z ^ k * g.eval z) ^ m
      = ∑ j ∈ Finset.range N, (g ^ m).coeff j
          * ∫ z in (fun w => P.eval w) '' (ball (0 : ℂ) 1), z ^ (k * m + j) := by
  classical
  have hrw : ∀ z : ℂ, (z ^ k * g.eval z) ^ m
      = ∑ j ∈ Finset.range N, (g ^ m).coeff j * z ^ (k * m + j) := by
    intro z
    rw [mul_pow, ← pow_mul, ← Polynomial.eval_pow, Polynomial.eval_eq_sum_range' hN,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [pow_add]; ring
  simp_rw [hrw]
  rw [MeasureTheory.integral_finsetSum _
    (fun j _ => (integrableOn_image_pow P (k * m + j)).const_mul _)]
  exact Finset.sum_congr rfl fun j _ => MeasureTheory.integral_const_mul _ _

end SemialgMoments

end
end