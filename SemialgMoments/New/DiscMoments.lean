module

public import SemialgMoments.PairThms

/-!
# Orthogonality of powers on the disc

`∫_𝔻 z^p conj(z)^q dA = 0` whenever `p ≠ q`, by rotation invariance: the substitution
`z ↦ u z` with `‖u‖ = 1` multiplies the integrand by `u^{p-q}`, and `u` can be chosen so that
this factor is not `1`.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments

open MeasureTheory Metric Complex

/-- A unit complex number whose `(p, q)`-twist is not `1`, for `p ≠ q`. -/
theorem exists_unit_twist {p q : ℕ} (hpq : p ≠ q) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ u ^ p * (starRingEnd ℂ u) ^ q ≠ 1 := by
  set d : ℝ := (p : ℝ) - (q : ℝ) with hd
  have hd0 : d ≠ 0 := by
    rw [hd, sub_ne_zero]
    exact_mod_cast fun h => hpq (by exact_mod_cast h)
  have hdC : ((d : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hd0
  have hpq' : (p : ℂ) - (q : ℂ) = ((d : ℝ) : ℂ) := by rw [hd]; push_cast; ring
  refine ⟨Complex.exp ((1 / d : ℝ) * Complex.I), Complex.norm_exp_ofReal_mul_I _, ?_⟩
  have hconj : (starRingEnd ℂ) (Complex.exp ((1 / d : ℝ) * Complex.I))
      = Complex.exp (-(((1 / d : ℝ) : ℂ) * Complex.I)) := by
    rw [← Complex.exp_conj]
    simp [Complex.conj_I]
  rw [hconj, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
  have hone : ((1 / d : ℝ) : ℂ) = 1 / ((d : ℝ) : ℂ) := by push_cast; ring
  have hval : (p : ℂ) * (((1 / d : ℝ) : ℂ) * Complex.I)
      + (q : ℂ) * -(((1 / d : ℝ) : ℂ) * Complex.I) = ((1 : ℝ) : ℂ) * Complex.I := by
    rw [hone, show (p : ℂ) * (1 / ((d : ℝ) : ℂ) * Complex.I)
        + (q : ℂ) * -(1 / ((d : ℝ) : ℂ) * Complex.I)
        = ((p : ℂ) - (q : ℂ)) * (1 / ((d : ℝ) : ℂ) * Complex.I) from by ring, hpq']
    field_simp
    norm_num
  rw [hval]
  intro h
  have h1 := congrArg Complex.re h
  rw [Complex.exp_ofReal_mul_I_re, Complex.one_re] at h1
  exact Real.cos_one_pos.ne' (by linarith [Real.cos_one_le]) |>.elim

/-- **Orthogonality of powers on the unit disc.**  Distinct holomorphic and antiholomorphic
degrees are orthogonal for area measure.  This is the mechanism behind every "witness" of low
degree: the moments of a polynomial in `z` against `conj(z)` pair only in equal degrees. -/
theorem integral_disc_pow_conj {p q : ℕ} (hpq : p ≠ q) :
    ∫ z : ℂ, z ^ p * (starRingEnd ℂ z) ^ q * disc z = 0 := by
  obtain ⟨u, hu, hum⟩ := exists_unit_twist hpq
  let e : ℂ ≃ₗᵢ[ℝ] ℂ := rotation ⟨u, mem_sphere_zero_iff_norm.2 hu⟩
  have h1 := e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding
    (fun z => z ^ p * (starRingEnd ℂ z) ^ q * disc z)
  have h2 : ∀ z : ℂ, (fun z : ℂ => z ^ p * (starRingEnd ℂ z) ^ q * disc z) (e z)
      = (u ^ p * (starRingEnd ℂ u) ^ q) * (z ^ p * (starRingEnd ℂ z) ^ q * disc z) := by
    intro z
    have h3 : e z = u * z := rotation_apply _ _
    have h4 : disc (u * z) = disc z := by
      simp only [disc, Set.indicator, mem_ball_zero_iff, norm_mul, hu, one_mul]
    simp only [h3, h4, map_mul, mul_pow]
    ring
  simp_rw [h2] at h1
  rw [integral_const_mul] at h1
  have h5 : (u ^ p * (starRingEnd ℂ u) ^ q - 1) *
      ∫ z : ℂ, z ^ p * (starRingEnd ℂ z) ^ q * disc z = 0 := by linear_combination h1
  exact (mul_eq_zero.1 h5).resolve_left (sub_ne_zero.2 hum)

/-- Anything continuous is integrable against the disc indicator. -/
theorem integrable_disc_mul {f : ℂ → ℂ} (hf : Continuous f) :
    Integrable (fun z => f z * disc z) := by
  have hrw : (fun z => f z * disc z) = (ball (0 : ℂ) 1).indicator f := by
    ext w; by_cases h : w ∈ ball (0 : ℂ) 1 <;> simp [disc, Set.indicator, h]
  rw [hrw, integrable_indicator_iff measurableSet_ball]
  exact (hf.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set
    ball_subset_closedBall

/-- **Orthogonality for polynomials.**  If every nonzero coefficient of `F` sits in degree `≥ n`
and `G` has degree `< n`, then `F` and `G` are orthogonal on the disc.

This is the mechanism of the holomorphic-witness bound: for an injective polynomial `P` of
degree `n` with `P 0 = 0`, the integrand `P^j * P'` has no coefficient below degree `j`, while
`conj (P')` has degree `< n`, so all moments of `P(𝔻)` from `n` on vanish. -/
theorem integral_disc_orthogonal {F G : Polynomial ℂ} {n : ℕ}
    (hF : ∀ k, k < n → F.coeff k = 0) (hG : G.natDegree < n) :
    ∫ z : ℂ, F.eval z * (starRingEnd ℂ) (G.eval z) * disc z = 0 := by
  have hcont : ∀ a b : ℕ, Continuous fun z : ℂ => z ^ a * (starRingEnd ℂ z) ^ b :=
    fun a b => (continuous_pow a).mul ((Complex.continuous_conj).pow b)
  have hne : ∀ a ∈ F.support, ∀ b ∈ G.support, a ≠ b := by
    intro a ha b hb
    have h1 : n ≤ a := by
      by_contra hc
      exact (Polynomial.mem_support_iff.mp ha) (hF a (by omega))
    have h2 : b < n := lt_of_le_of_lt (Polynomial.le_natDegree_of_mem_supp b hb) hG
    omega
  have hexp : ∀ z : ℂ, F.eval z * (starRingEnd ℂ) (G.eval z) * disc z
      = ∑ a ∈ F.support, ∑ b ∈ G.support,
          (F.coeff a * (starRingEnd ℂ) (G.coeff b)) *
            (z ^ a * (starRingEnd ℂ z) ^ b * disc z) := by
    intro z
    have hFe : F.eval z = ∑ a ∈ F.support, F.coeff a * z ^ a := by
      rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    have hGe : (starRingEnd ℂ) (G.eval z)
        = ∑ b ∈ G.support, (starRingEnd ℂ) (G.coeff b) * (starRingEnd ℂ z) ^ b := by
      rw [Polynomial.eval_eq_sum, Polynomial.sum_def, map_sum]
      exact Finset.sum_congr rfl fun b _ => by rw [map_mul, map_pow]
    rw [hFe, hGe, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ => by ring
  simp_rw [hexp]
  rw [integral_finsetSum _ (fun a _ =>
    integrable_finsetSum _ fun b _ => (integrable_disc_mul (hcont a b)).const_mul _)]
  refine Finset.sum_eq_zero fun a ha => ?_
  rw [integral_finsetSum _ (fun b _ => (integrable_disc_mul (hcont a b)).const_mul _)]
  refine Finset.sum_eq_zero fun b hb => ?_
  rw [integral_const_mul, integral_disc_pow_conj (hne a ha b hb), mul_zero]

/-- The radial value completing orthogonality: `∫_𝔻 z^p conj(z)^p dA = π/(p+1)`.
Together with `integral_disc_pow_conj` this gives every pairing of powers on the disc. -/
theorem integral_disc_pow_conj_self (p : ℕ) :
    ∫ z : ℂ, z ^ p * (starRingEnd ℂ z) ^ p * disc z = ((Real.pi / (p + 1) : ℝ) : ℂ) := by
  have hf : ∀ z : ℂ, z ^ p * (starRingEnd ℂ z) ^ p * disc z
      = (fun y : ℝ => ((y ^ (2 * p) * (if y < 1 then 1 else 0) : ℝ) : ℂ)) ‖z‖ := by
    intro z
    rw [← mul_pow, Complex.mul_conj, normSq_eq_norm_sq]
    simp only [disc, Set.indicator, mem_ball_zero_iff]
    split <;> push_cast <;> ring
  have hlem := integral_fun_norm_addHaar (μ := (volume : Measure ℂ))
    (fun y : ℝ => ((y ^ (2 * p) * (if y < 1 then 1 else 0) : ℝ) : ℂ))
  simp_rw [hf]
  rw [hlem]
  have hdim : Module.finrank ℝ ℂ = 2 := Complex.finrank_real_complex
  have hball : (volume : Measure ℂ).real (ball 0 1) = Real.pi := by
    simp [Measure.real, Complex.volume_ball]
  have hrad : ∫ y in Set.Ioi (0:ℝ), (y : ℝ) ^ (2 - 1) •
      ((y ^ (2 * p) * (if y < 1 then 1 else 0) : ℝ) : ℂ)
      = ((1 / (2 * (p:ℝ) + 2) : ℝ) : ℂ) := by
    have hpt : ∀ y : ℝ, (y : ℝ) ^ (2 - 1) •
        ((y ^ (2 * p) * (if y < 1 then 1 else 0) : ℝ) : ℂ)
        = ((y ^ (2 * p + 1) * (if y < 1 then 1 else 0) : ℝ) : ℂ) := by
      intro y
      rw [Complex.real_smul]
      split <;> push_cast <;> ring
    simp_rw [hpt]
    rw [integral_complex_ofReal]
    congr 1
    have hind : ∀ y : ℝ, y ^ (2 * p + 1) * (if y < 1 then (1:ℝ) else 0)
        = Set.indicator (Set.Iio 1) (fun y => y ^ (2 * p + 1)) y := by
      intro y; by_cases h : y < 1 <;> simp [Set.indicator, h]
    simp_rw [hind]
    rw [setIntegral_indicator measurableSet_Iio,
      show Set.Ioi (0:ℝ) ∩ Set.Iio 1 = Set.Ioo 0 1 from rfl,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1), integral_pow]
    push_cast; ring
  rw [hdim, hball, hrad]
  have hp : ((p : ℂ) + 1) ≠ 0 := by
    exact_mod_cast (Nat.cast_add_one_ne_zero p : ((p : ℂ) + 1) ≠ 0)
  simp only [nsmul_eq_mul, Complex.real_smul]
  push_cast
  field_simp

/-- **The complete pairing of powers on the disc**, both cases in one statement. -/
theorem integral_disc_pow_conj_eq (a b : ℕ) :
    ∫ z : ℂ, z ^ a * (starRingEnd ℂ z) ^ b * disc z
      = if a = b then ((Real.pi / (a + 1) : ℝ) : ℂ) else 0 := by
  by_cases h : a = b
  · subst h; simp [integral_disc_pow_conj_self a]
  · simp [h, integral_disc_pow_conj h]

/-! ### Mixed moments of the disc -/

/-- `x^i y^j` written in the monomial basis `z^a conj(z)^b`. -/
theorem re_pow_mul_im_pow (i j : ℕ) (z : ℂ) :
    (z.re : ℂ) ^ i * (z.im : ℂ) ^ j
      = ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
          (((2 : ℂ) ^ i)⁻¹ * (((2 : ℂ) * Complex.I) ^ j)⁻¹ *
            (i.choose a : ℂ) * (j.choose b : ℂ) * (-1 : ℂ) ^ (j - b)) *
          (z ^ (a + b) * (starRingEnd ℂ z) ^ ((i - a) + (j - b))) := by
  have hre : (z.re : ℂ) = (z + (starRingEnd ℂ) z) / 2 := by
    rw [Complex.add_conj]; push_cast; ring
  have him : (z.im : ℂ) = (z - (starRingEnd ℂ) z) / (2 * Complex.I) := by
    rw [Complex.sub_conj]
    field_simp [Complex.I_ne_zero]
    push_cast; ring
  rw [hre, him, div_pow, div_pow, add_pow, sub_eq_add_neg, add_pow, div_mul_div_comm,
    Finset.sum_mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [neg_pow]
  field_simp
  ring

/-- **Every mixed moment of the unit disc is `π` times an algebraic number.**
This is what makes `thm_6_2` applicable to a disc, and it is the disc half of the survey's
Proposition 8.1 (stadium) moment assertion. -/
theorem mixed_moment_disc (i j : ℕ) :
    ∃ α ∈ Problem26.KZ.Qbar,
      ∫ z : ℂ, ((z.re : ℂ) ^ i * (z.im : ℂ) ^ j) * disc z = (Real.pi : ℂ) * α := by
  classical
  have hcont : ∀ a b : ℕ, Continuous fun z : ℂ => z ^ a * (starRingEnd ℂ z) ^ b :=
    fun a b => (continuous_pow a).mul ((Complex.continuous_conj).pow b)
  have hnat : ∀ n : ℕ, ((n : ℂ)) ∈ Problem26.KZ.Qbar := by
    intro n
    have h := Problem26.KZ.Qbar.algebraMap_mem (n : ℚ)
    simpa using h
  have hI : Complex.I ∈ Problem26.KZ.Qbar := by
    have h2 : ((2 : ℂ))⁻¹ ∈ Problem26.KZ.Qbar := inv_mem (by
      simpa using hnat 2)
    have := mul_mem Problem26.KZ.two_I_mem_Qbar h2
    simpa [mul_comm, mul_assoc] using this
  set c : ℕ → ℕ → ℂ := fun a b =>
    ((2 : ℂ) ^ i)⁻¹ * (((2 : ℂ) * Complex.I) ^ j)⁻¹ *
      (i.choose a : ℂ) * (j.choose b : ℂ) * (-1 : ℂ) ^ (j - b) with hcdef
  have hc_mem : ∀ a b, c a b ∈ Problem26.KZ.Qbar := by
    intro a b
    have h2 : ((2 : ℂ)) ∈ Problem26.KZ.Qbar := by simpa using hnat 2
    refine mul_mem (mul_mem (mul_mem (mul_mem (inv_mem (pow_mem h2 _))
      (inv_mem (pow_mem (mul_mem h2 hI) _))) ?_) ?_) ?_
    · exact hnat _
    · exact hnat _
    · exact pow_mem (neg_mem (one_mem _)) _
  refine ⟨∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
      c a b * (if a + b = (i - a) + (j - b) then (((a + b : ℕ) : ℂ) + 1)⁻¹ else 0), ?_, ?_⟩
  · refine sum_mem fun a _ => sum_mem fun b _ => mul_mem (hc_mem a b) ?_
    split
    · exact inv_mem (add_mem (hnat _) (one_mem _))
    · exact zero_mem _
  · have hexp : ∀ z : ℂ, ((z.re : ℂ) ^ i * (z.im : ℂ) ^ j) * disc z
        = ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
            c a b * (z ^ (a + b) * (starRingEnd ℂ z) ^ ((i - a) + (j - b)) * disc z) := by
      intro z
      rw [re_pow_mul_im_pow i j z, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun b _ => by rw [hcdef]; ring
    simp_rw [hexp]
    rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ fun b _ =>
      (integrable_disc_mul (hcont _ _)).const_mul _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ (fun b _ => (integrable_disc_mul (hcont _ _)).const_mul _),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [integral_const_mul, integral_disc_pow_conj_eq]
    split
    · push_cast
      field_simp
    · simp

end SemialgMoments

end
end
