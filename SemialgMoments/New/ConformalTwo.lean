module

public import SemialgMoments.New.ConformalHol
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Theorem `thm:conformal`(1): `2 ≤ δ_hol(P𝔻) ≤ ⌈2√n⌉ - 1`

* `coeff_one_ne_zero_of_injOn` : a polynomial injective on the disc with `P(0) = 0` has
  `P'(0) ≠ 0` (the manuscript's remark "`a₁ ≠ 0` for such `P`").  If `P = c t^r u(t)` with
  `r ≥ 2`, `u(0) = 1`, then `P = c φ^r` for the local coordinate `φ = t u^{1/r}`, and two points
  with `φ`-values `η` and `ζη`, `ζ = e^{2πi/r}`, have the same image.
* `two_le_deltaHol` : no holomorphic witness has degree one.  This is the manuscript's argument
  for `f = αz + γ`: the cutoff `∫ zⁿ = 0` forces `γ = 0`, and then `μ_{n-1} = π a₁ⁿ ā_n ≠ 0`.
* `conformal_one` : `δ ≤ δ_hol`, `2 ≤ δ_hol` and `δ_hol ≤ ⌈2√n⌉ - 1` together.

The manuscript's `2 ≤ δ` also excludes witnesses `αz + βz̄ + γ` with `αβ ≠ 0`, via part (4),
that is via Theorem `thm:disc`.  That theorem is not formalised, so `2 ≤ δ` is not stated here.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments
namespace Conformal

open MeasureTheory Metric Polynomial Filter Topology

/-- **An injective polynomial has nonzero derivative at `0`.**  For `P` with `P(0) = 0`, injective
on the unit disc, `P'(0) = P_1 ≠ 0`. -/
theorem coeff_one_ne_zero_of_injOn {P : ℂ[X]} (h0 : P.eval 0 = 0)
    (hinj : Set.InjOn (fun w => P.eval w) (ball 0 1)) : P.coeff 1 ≠ 0 := by
  intro h1
  have hP : P ≠ 0 := by
    rintro rfl
    have h := hinj (mem_ball_self one_pos)
      (show (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 by
        rw [mem_ball_zero_iff]; norm_num) (by simp)
    norm_num at h
  set r := P.natTrailingDegree with hr
  have hcr : P.coeff r ≠ 0 := mt trailingCoeff_eq_zero.mp hP
  have hr2 : 2 ≤ r := by
    by_contra hlt
    push Not at hlt
    interval_cases hrr : r
    · rw [coeff_zero_eq_eval_zero] at hcr; exact hcr h0
    · exact hcr h1
  obtain ⟨R, hR⟩ : X ^ r ∣ P :=
    X_pow_dvd_iff.mpr fun d hd => coeff_eq_zero_of_lt_natTrailingDegree hd
  set c := R.eval 0 with hcdef
  have hc : c ≠ 0 := by
    have h2 : P.coeff r = R.coeff 0 := by
      rw [hR, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self]
    rw [hcdef, ← coeff_zero_eq_eval_zero, ← h2]
    exact hcr
  set u : ℂ → ℂ := fun t => R.eval t / c with hu
  have hu0 : u 0 = 1 := div_self hc
  have hucont : Continuous u := R.continuous.div_const c
  have hev : ∀ᶠ t in 𝓝 (0 : ℂ), u t ∈ Complex.slitPlane :=
    hucont.continuousAt.preimage_mem_nhds
      (by rw [hu0]; exact Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane)
  obtain ⟨δ0, hδ0, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
  set v : ℂ → ℂ := fun t => Complex.exp (Complex.log (u t) / r) with hv
  set φ : ℂ → ℂ := fun t => t * v t with hφ
  have hvd : ∀ t ∈ ball (0 : ℂ) δ0, DifferentiableAt ℂ v t := fun t ht =>
    (((R.differentiableAt.div_const c).clog (hball t ht)).div_const _).cexp
  have hφd : ∀ t ∈ ball (0 : ℂ) δ0, DifferentiableAt ℂ φ t := fun t ht =>
    differentiableAt_id.mul (hvd t ht)
  have hrne : (r : ℂ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  have hφP : ∀ t ∈ ball (0 : ℂ) δ0, P.eval t = c * φ t ^ r := by
    intro t ht
    have hut : u t ≠ 0 := Complex.slitPlane_ne_zero (hball t ht)
    have hvr : v t ^ r = u t := by
      rw [hv, ← Complex.exp_nat_mul, mul_div_cancel₀ _ hrne, Complex.exp_log hut]
    rw [hR, eval_mul, eval_pow, eval_X, hφ, mul_pow, hvr, hu]
    field_simp
  -- `φ` is a local diffeomorphism at `0`
  have han : AnalyticAt ℂ φ 0 := Complex.analyticAt_iff_eventually_differentiableAt.mpr
    (Metric.eventually_nhds_iff_ball.mpr ⟨δ0, hδ0, hφd⟩)
  have hv0 : v 0 = 1 := by simp [hv, hu0]
  have hderiv : HasDerivAt φ 1 0 := by
    have h := (hasDerivAt_id' (0 : ℂ)).mul (hvd 0 (mem_ball_self hδ0)).hasDerivAt
    convert h using 1
    simp [hv0]
  have hstrict : HasStrictDerivAt φ 1 0 := by
    have h := han.hasStrictDerivAt
    rwa [hderiv.deriv] at h
  have hmap := hstrict.map_nhds_eq one_ne_zero
  set δ := min δ0 1 with hδ
  have hδpos : 0 < δ := lt_min hδ0 one_pos
  have himg : φ '' ball 0 δ ∈ 𝓝 (φ 0) := by
    rw [← hmap]; exact Filter.image_mem_map (ball_mem_nhds 0 hδpos)
  have hφ0 : φ 0 = 0 := by simp [hφ]
  rw [hφ0] at himg
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.mp himg
  set ζ := Complex.exp (2 * Real.pi * Complex.I / r) with hζdef
  have hζ : IsPrimitiveRoot ζ r := Complex.isPrimitiveRoot_exp r (by omega)
  set η : ℂ := ((ε / 2 : ℝ) : ℂ) with hηdef
  have hηn : ‖η‖ = ε / 2 := by
    rw [hηdef, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hη : η ∈ ball (0 : ℂ) ε := by rw [mem_ball_zero_iff, hηn]; linarith
  have hζη : ζ * η ∈ ball (0 : ℂ) ε := by
    rw [mem_ball_zero_iff, norm_mul, hζ.norm'_eq_one (by omega), one_mul, hηn]; linarith
  obtain ⟨t1, ht1, hφ1⟩ := hεsub hη
  obtain ⟨t2, ht2, hφ2⟩ := hεsub hζη
  have hsub : ball (0 : ℂ) δ ⊆ ball 0 δ0 := ball_subset_ball (min_le_left _ _)
  have hsub1 : ball (0 : ℂ) δ ⊆ ball 0 1 := ball_subset_ball (min_le_right _ _)
  have heq : P.eval t1 = P.eval t2 := by
    rw [hφP t1 (hsub ht1), hφP t2 (hsub ht2), hφ1, hφ2, mul_pow, hζ.pow_eq_one, one_mul]
  have ht : t1 = t2 := hinj (hsub1 ht1) (hsub1 ht2) heq
  have hηeq : η = ζ * η := by rw [← hφ2, ← ht, hφ1]
  have hη0 : η ≠ 0 := by
    intro h; rw [h, norm_zero] at hηn; linarith
  have hζ1 : ζ = 1 := by
    have h2 : (ζ - 1) * η = 0 := by linear_combination -hηeq
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right hη0)
  exact hζ.ne_one (by omega) hζ1

/-- Polynomials are integrable on `P(𝔻)`. -/
theorem integrableOn_img_eval (P r : ℂ[X]) :
    IntegrableOn (fun z : ℂ => r.eval z) (img P) volume := by
  obtain ⟨R, hR⟩ : ∃ R : ℝ, img P ⊆ closedBall 0 R := by
    have hc : IsCompact ((fun w => P.eval w) '' (closedBall (0 : ℂ) 1)) :=
      (isCompact_closedBall 0 1).image (P.continuous_aeval.comp continuous_id)
    obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall 0
    exact ⟨R, (Set.image_mono ball_subset_closedBall).trans hR⟩
  exact (r.continuous.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set hR

/-- `∫_{P𝔻} g(q(z)) = ∑_j g_j ∫_{P𝔻} q(z)^j`. -/
theorem integral_img_comp (P g q : ℂ[X]) :
    ∫ z in img P, (g.comp q).eval z
      = ∑ j ∈ Finset.range (g.natDegree + 1), g.coeff j * ∫ z in img P, (q ^ j).eval z := by
  have hrw : ∀ z, (g.comp q).eval z
      = ∑ j ∈ Finset.range (g.natDegree + 1), g.coeff j * (q ^ j).eval z := by
    intro z
    rw [eval_comp, eval_eq_sum_range]
    simp [eval_pow]
  simp_rw [hrw]
  rw [integral_finsetSum _ (fun j _ => (integrableOn_img_eval P _).const_mul _)]
  exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _

/-- The area of `P(𝔻)` is nonzero. -/
theorem moment_zero_img_ne {P : ℂ[X]} (h0 : P.eval 0 = 0)
    (hinj : Set.InjOn (fun w => P.eval w) (ball 0 1)) : ∫ z in img P, z ^ 0 ≠ 0 := by
  have ha1 := coeff_one_ne_zero_of_injOn h0 hinj
  set N := P.natDegree + 1
  have hd := natDegree_derivative_le P
  rw [moment_img P hinj 0 (N := N) (by rw [pow_zero, one_mul]; omega) (by omega)]
  have hval : ∑ u ∈ Finset.range N, (P ^ 0 * derivative P).coeff u * starRingEnd ℂ (P.coeff (u + 1))
      = ((∑ u ∈ Finset.range N, ((u : ℝ) + 1) * Complex.normSq (P.coeff (u + 1)) : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [pow_zero, one_mul, coeff_derivative,
      show P.coeff (u + 1) * ((u : ℂ) + 1) * starRingEnd ℂ (P.coeff (u + 1))
        = ((u : ℂ) + 1) * (P.coeff (u + 1) * starRingEnd ℂ (P.coeff (u + 1))) by ring,
      Complex.mul_conj]
  rw [hval]
  refine mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (Complex.ofReal_ne_zero.mpr ?_)
  refine ne_of_gt (Finset.sum_pos' (fun u _ => mul_nonneg (by positivity) (Complex.normSq_nonneg _))
    ⟨0, Finset.mem_range.mpr (by omega), ?_⟩)
  exact mul_pos (by positivity) (Complex.normSq_pos.mpr (by simpa using ha1))

/-- `μ_{n-1} = π a₁ⁿ ā_n` for `n = deg P`. -/
theorem moment_pred_img {P : ℂ[X]} (h0 : P.eval 0 = 0)
    (hinj : Set.InjOn (fun w => P.eval w) (ball 0 1)) (hn : 1 ≤ P.natDegree) :
    ∫ z in img P, z ^ (P.natDegree - 1)
      = Real.pi * (P.coeff 1 ^ P.natDegree * starRingEnd ℂ P.leadingCoeff) := by
  set n := P.natDegree with hndef
  obtain ⟨R0, hR0⟩ : X ∣ P := X_dvd_iff.mpr (by rw [coeff_zero_eq_eval_zero]; exact h0)
  have hR00 : R0.coeff 0 = P.coeff 1 := by
    rw [hR0, coeff_X_mul]
  set N := (P ^ (n - 1) * derivative P).natDegree + n + 1 with hN
  have hd := natDegree_derivative_le P
  rw [moment_img P hinj (n - 1) (N := N) (by omega) (by omega)]
  congr 1
  rw [Finset.sum_eq_single (n - 1)]
  · have hc : (P ^ (n - 1) * derivative P).coeff (n - 1) = P.coeff 1 ^ n := by
      rw [hR0, mul_pow, mul_assoc, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
        coeff_zero_eq_eval_zero, eval_mul, eval_pow, ← coeff_zero_eq_eval_zero, hR00,
        ← coeff_zero_eq_eval_zero, coeff_derivative, ← hR0]
      rw [show P.coeff (0 + 1) * ((0 : ℕ) + 1 : ℂ) = P.coeff 1 by simp]
      rw [← pow_succ, Nat.sub_add_cancel hn]
    rw [hc, Nat.sub_add_cancel hn, leadingCoeff]
  · intro u _ hu
    rcases Nat.lt_or_ge u (n - 1) with hlt | hge
    · have : (P ^ (n - 1) * derivative P).coeff u = 0 := by
        rw [hR0, mul_pow, mul_assoc, coeff_X_pow_mul', ite_eq_right (by omega)]
      rw [this, zero_mul]
    · rw [coeff_eq_zero_of_natDegree_lt (p := P) (n := u + 1) (by omega), map_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

/-- **No holomorphic witness of degree one: `2 ≤ δ_hol(P𝔻)`** for `deg P ≥ 2`. -/
theorem two_le_deltaHol {P : ℂ[X]} (h0 : P.eval 0 = 0) (hn : 2 ≤ P.natDegree)
    (hinj : Set.InjOn (fun w => P.eval w) (ball 0 1)) : (2 : ℕ∞) ≤ deltaHol (img P) := by
  refine le_deltaHol fun q hq => ?_
  by_contra hlt
  push Not at hlt
  have hq1 : q.natDegree = 1 := by
    have h := hq.1
    have : q.natDegree < 2 := by exact_mod_cast hlt
    omega
  set n := P.natDegree with hndef
  set α := q.coeff 1 with hα
  set γ := q.coeff 0 with hγ
  have hα0 : α ≠ 0 := by
    have := leadingCoeff_ne_zero.mpr (show q ≠ 0 by
      intro h; rw [h, natDegree_zero] at hq1; exact absurd hq1 (by norm_num))
    rwa [leadingCoeff, hq1] at this
  have hqform : q = C α * X + C γ := eq_X_add_C_of_natDegree_le_one hq1.le
  have hW : ∀ m, 1 ≤ m → ∫ z in img P, (q ^ m).eval z = 0 := by
    intro m hm; simp_rw [eval_pow]; exact hq.2 m hm
  -- `γ = 0`
  have hγ0 : γ = 0 := by
    set g : ℂ[X] := (X - C γ) ^ n with hg
    have hgc : g.comp q = C (α ^ n) * X ^ n := by
      rw [hg, pow_comp, sub_comp, X_comp, C_comp, hqform, add_sub_cancel_right, mul_pow, C_pow]
    have h1 := integral_img_comp P g q
    rw [hgc, Finset.sum_eq_single 0] at h1
    · have hl : ∫ z in img P, (C (α ^ n) * X ^ n).eval z = 0 := by
        simp only [eval_mul, eval_C, eval_pow, eval_X]
        rw [integral_const_mul, moment_image_eq_zero (by omega) h0 hinj le_rfl, mul_zero]
      rw [hl, pow_zero] at h1
      have hg0 : g.coeff 0 = (-γ) ^ n := by
        rw [coeff_zero_eq_eval_zero, hg]; simp
      rw [hg0] at h1
      have hμ0 := moment_zero_img_ne h0 hinj
      simp only [eval_one, pow_zero] at h1 hμ0
      have h2 := (mul_eq_zero.mp h1.symm).resolve_right hμ0
      exact neg_eq_zero.mp (pow_eq_zero_iff (by omega) |>.mp h2)
    · intro j _ hj
      rw [hW j (by omega), mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  -- then `α^{n-1} μ_{n-1} = 0`, while `μ_{n-1} = π a₁ⁿ ā_n ≠ 0`
  have h1 := hW (n - 1) (by omega)
  rw [hqform, hγ0, C_0, add_zero] at h1
  simp only [eval_pow, eval_mul, eval_C, eval_X, mul_pow] at h1
  rw [integral_const_mul, moment_pred_img h0 hinj (by omega)] at h1
  have ha1 := coeff_one_ne_zero_of_injOn h0 hinj
  have hlead : P.leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.mpr (by intro h; rw [h, natDegree_zero] at hndef; omega)
  refine (mul_ne_zero (pow_ne_zero _ hα0) (mul_ne_zero
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    (mul_ne_zero (pow_ne_zero _ ha1) ((_root_.map_ne_zero _).mpr hlead)))) h1

/-- **Theorem `thm:conformal`(1), holomorphic form.**  For `P` with `P(0) = 0`, of degree
`n ≥ 2`, injective on the disc:

  `δ(P𝔻) ≤ δ_hol(P𝔻)`,  `2 ≤ δ_hol(P𝔻) ≤ ⌈2√n⌉ - 1`. -/
theorem conformal_one {P : ℂ[X]} (h0 : P.eval 0 = 0) (hn : 2 ≤ P.natDegree)
    (hinj : Set.InjOn (fun w => P.eval w) (ball 0 1)) :
    delta (img P) ≤ deltaHol (img P) ∧ (2 : ℕ∞) ≤ deltaHol (img P) ∧
      deltaHol (img P) ≤ ((ceilTwoSqrt P.natDegree - 1 : ℕ) : ℕ∞) :=
  ⟨delta_le_deltaHol _, two_le_deltaHol h0 hn hinj,
    deltaHol_image_le_ceil_two_sqrt (by omega) h0 hinj⟩

end Conformal
end SemialgMoments
