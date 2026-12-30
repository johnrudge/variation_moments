module

public import SemialgMoments.New.FiltVarCases

/-!
# Filtered variation: finite Nilsson expansions are unique

`FiltVarGerm n z₀ D` (in `FiltVarCases.lean`) asserts that *some* finite Nilsson expansion of `D`
has coefficients in `π 𝒮_{n-1-j}`, whereas the hypothesis `FiltVarFor` quantifies over *all*
finite Nilsson expansions.  The two agree because the functions `t^β (log t)^j` are linearly
independent as germs at a point of the positive real axis:

* `nilsson_coeff_eq_zero`: if `Σ c_{β,j} t^β (log t)^j = 0` near `t₀ > 0` then all `c_{β,j} = 0`.
* `FiltVarGerm.forall_rep`: if `FiltVarGerm n t₀ D`, then *every* finite Nilsson expansion of `D`
  near `t₀` has its coefficients in `π 𝒮_{n-1-j}`.
* `filtVarConclusion_polyG`, `filtVarConclusion_square`: hence the conclusion of the hypothesis
  `FiltVarFor`, in its "for all expansions" form, holds for the germs of the unconditional cases.
  This is the non-vacuity check for `FiltVarHyp`: its conclusion is satisfied, in the minimal
  dimension, by the very germs that `dim_lower_bound` feeds to it.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments.FiltVar

open Complex Filter Topology Set Metric Problem26

/-- The exponential polynomial `Σ c_{β,j} e^{βz} z^j`: a Nilsson sum in the variable
`z = log t`. -/
def expPoly (T : Finset (ℚ × ℕ)) (c : ℚ × ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑ p ∈ T, c p * exp (((p.1 : ℚ) : ℂ) * z) * z ^ p.2

theorem nilsson_exp (T : Finset (ℚ × ℕ)) (c : ℚ × ℕ → ℂ) {z : ℂ} (hz1 : -Real.pi < z.im)
    (hz2 : z.im ≤ Real.pi) : nilsson T c (exp z) = expPoly T c z := by
  simp only [nilsson, expPoly]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Complex.cpow_def_of_ne_zero (exp_ne_zero z), log_exp hz1 hz2, mul_comm z]

theorem differentiable_expPoly (T : Finset (ℚ × ℕ)) (c : ℚ × ℕ → ℂ) :
    Differentiable ℂ (expPoly T c) := by
  unfold expPoly
  fun_prop

theorem expPoly_eq_zero_of_nilsson {T : Finset (ℚ × ℕ)} {c : ℚ × ℕ → ℂ} {t₀ : ℝ} (ht₀ : 0 < t₀)
    (h : nilsson T c =ᶠ[𝓝 (t₀ : ℂ)] 0) : ∀ z, expPoly T c z = 0 := by
  have hx : exp ((Real.log t₀ : ℝ) : ℂ) = (t₀ : ℂ) := by
    rw [← ofReal_exp, Real.exp_log ht₀]
  have htend : Tendsto exp (𝓝 ((Real.log t₀ : ℝ) : ℂ)) (𝓝 (t₀ : ℂ)) := by
    have := (continuous_exp.tendsto ((Real.log t₀ : ℝ) : ℂ))
    rwa [hx] at this
  have hopen : IsOpen {z : ℂ | -Real.pi < z.im ∧ z.im < Real.pi} :=
    (isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const)
  have hmem : ((Real.log t₀ : ℝ) : ℂ) ∈ {z : ℂ | -Real.pi < z.im ∧ z.im < Real.pi} := by
    simp [Real.pi_pos]
  have hev : expPoly T c =ᶠ[𝓝 ((Real.log t₀ : ℝ) : ℂ)] 0 := by
    filter_upwards [htend.eventually h, hopen.mem_nhds hmem] with z hz hzi
    rw [← nilsson_exp T c hzi.1 hzi.2.le]
    exact hz
  have han : AnalyticOnNhd ℂ (expPoly T c) univ :=
    (differentiable_expPoly T c).differentiableOn.analyticOnNhd isOpen_univ
  intro z
  exact han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ _) hev
    (mem_univ z)

/-- One term of an exponential polynomial, normalised by the leading term `e^{β* x} x^{j*}`. -/
theorem tendsto_term (c : ℂ) {β βs : ℚ} {j js : ℕ}
    (hle : β < βs ∨ (β = βs ∧ j ≤ js)) :
    Tendsto (fun x : ℝ => c * exp (((β : ℚ) : ℂ) * (x : ℂ)) * (x : ℂ) ^ j
        / (exp (((βs : ℚ) : ℂ) * (x : ℂ)) * (x : ℂ) ^ js)) atTop
      (𝓝 (if (β, j) = (βs, js) then c else 0)) := by
  by_cases heq : (β, j) = (βs, js)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true heq)]
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    have := exp_ne_zero (((β : ℚ) : ℂ) * (x : ℂ))
    field_simp
  · rw [ite_eq_right_of_eq_false _ _ (eq_false heq)]
    rcases hle with hlt | ⟨rfl, hj⟩
    · -- exponential decay
      have hδ : (0 : ℝ) < ((βs : ℝ) - (β : ℝ)) := by
        have : (β : ℝ) < (βs : ℝ) := by exact_mod_cast hlt
        linarith
      have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (j : ℝ) _ hδ).const_mul ‖c‖
      rw [mul_zero] at h1
      refine squeeze_zero_norm' ?_ h1
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      have hx0 : (0 : ℝ) < x := by linarith
      have hxj : (1 : ℝ) ≤ x ^ js := one_le_pow₀ hx
      rw [norm_div, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hx0.le, norm_exp, norm_exp]
      have hre1 : (((β : ℚ) : ℂ) * (x : ℂ)).re = (β : ℝ) * x := by simp
      have hre2 : (((βs : ℚ) : ℂ) * (x : ℂ)).re = (βs : ℝ) * x := by simp
      rw [hre1, hre2, Real.rpow_natCast]
      have hexp : Real.exp ((β : ℝ) * x) = Real.exp (-((βs : ℝ) - (β : ℝ)) * x)
          * Real.exp ((βs : ℝ) * x) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp, div_le_iff₀ (by positivity)]
      have hA : 0 ≤ ‖c‖ * (x ^ j * Real.exp (-((βs : ℝ) - (β : ℝ)) * x)) *
          Real.exp ((βs : ℝ) * x) := by positivity
      nlinarith [hA, hxj]
    · -- same exponent, lower power of the logarithm
      have hjlt : j < js := lt_of_le_of_ne hj fun h => heq (by rw [h])
      obtain ⟨e, rfl⟩ : ∃ e, js = j + (e + 1) := ⟨js - j - 1, by omega⟩
      have h1 : Tendsto (fun x : ℝ => ‖c‖ * (x ^ (e + 1))⁻¹) atTop (𝓝 (‖c‖ * 0)) :=
        ((tendsto_pow_atTop (Nat.succ_ne_zero e)).inv_tendsto_atTop).const_mul _
      rw [mul_zero] at h1
      refine squeeze_zero_norm' ?_ h1
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
      have hne := exp_ne_zero (((β : ℚ) : ℂ) * (x : ℂ))
      have e1 : c * exp (((β : ℚ) : ℂ) * (x : ℂ)) * (x : ℂ) ^ j
          / (exp (((β : ℚ) : ℂ) * (x : ℂ)) * (x : ℂ) ^ (j + (e + 1)))
          = c * ((x : ℂ) ^ (e + 1))⁻¹ := by
        rw [pow_add]
        field_simp
      rw [e1, norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx.le]

/-- **Linear independence of `e^{βz} z^j`.** -/
theorem coeff_eq_zero_of_expPoly {T : Finset (ℚ × ℕ)} {c : ℚ × ℕ → ℂ}
    (h : ∀ z, expPoly T c z = 0) : ∀ p ∈ T, c p = 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨p₀, hp₀, hc₀⟩ := hcon
  have hne : (T.filter fun p => c p ≠ 0).Nonempty := ⟨p₀, Finset.mem_filter.2 ⟨hp₀, hc₀⟩⟩
  obtain ⟨ps, hps, hmax⟩ := Finset.exists_max_image _ (fun p : ℚ × ℕ => toLex p) hne
  obtain ⟨hpsT, hcps⟩ := Finset.mem_filter.1 hps
  have hterm : ∀ p ∈ T, Tendsto (fun x : ℝ => c p * exp (((p.1 : ℚ) : ℂ) * (x : ℂ)) * (x : ℂ) ^ p.2
      / (exp (((ps.1 : ℚ) : ℂ) * (x : ℂ)) * (x : ℂ) ^ ps.2)) atTop
      (𝓝 (if p = ps then c ps else 0)) := by
    intro p hp
    by_cases hcp : c p = 0
    · have hz : (if p = ps then c ps else 0) = 0 := by
        split_ifs with hpp
        · rw [← hpp]; exact hcp
        · rfl
      rw [hz]
      refine tendsto_const_nhds.congr fun x => ?_
      rw [hcp]; simp
    · have hle := hmax p (Finset.mem_filter.2 ⟨hp, hcp⟩)
      have hle' : p.1 < ps.1 ∨ (p.1 = ps.1 ∧ p.2 ≤ ps.2) := Prod.Lex.le_iff.1 hle
      have := tendsto_term (c p) hle'
      have hif : (if (p.1, p.2) = (ps.1, ps.2) then c p else 0) = if p = ps then c ps else 0 := by
        by_cases hpp : p = ps
        · subst hpp; simp
        · have : ¬ (p.1, p.2) = (ps.1, ps.2) := fun h =>
            hpp (Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
          rw [ite_eq_right_of_eq_false _ _ (eq_false this), ite_eq_right_of_eq_false _ _ (eq_false hpp)]
      rw [hif] at this
      exact this
  have hsum := tendsto_finsetSum T hterm
  rw [Finset.sum_ite_eq' T ps, ite_eq_left_of_eq_true _ _ (eq_true hpsT)] at hsum
  have hzero : (fun x : ℝ => ∑ p ∈ T, c p * exp (((p.1 : ℚ) : ℂ) * (x : ℂ)) * (x : ℂ) ^ p.2
      / (exp (((ps.1 : ℚ) : ℂ) * (x : ℂ)) * (x : ℂ) ^ ps.2)) = fun _ => 0 := by
    funext x
    rw [← Finset.sum_div]
    have := h (x : ℂ)
    rw [expPoly] at this
    rw [this, zero_div]
  rw [hzero] at hsum
  exact hcps (tendsto_nhds_unique hsum tendsto_const_nhds)

/-- **Uniqueness of finite Nilsson expansions**: `t^β (log t)^j` are linearly independent germs
at a point of the positive real axis. -/
theorem nilsson_coeff_eq_zero {T : Finset (ℚ × ℕ)} {c : ℚ × ℕ → ℂ} {t₀ : ℝ} (ht₀ : 0 < t₀)
    (h : nilsson T c =ᶠ[𝓝 (t₀ : ℂ)] 0) : ∀ p ∈ T, c p = 0 :=
  coeff_eq_zero_of_expPoly (expPoly_eq_zero_of_nilsson ht₀ h)

open Classical in
/-- **"Some expansion" implies "every expansion".**  If the germ `D` at a point `t₀ > 0` satisfies
`FiltVarGerm n t₀ D`, then every finite Nilsson expansion of `D` near `t₀` has coefficients in
`π 𝒮_{n-1-j}`. -/
theorem FiltVarGerm.forall_rep {n : ℕ} {t₀ : ℝ} (ht₀ : 0 < t₀) {D : ℂ → ℂ}
    (h : FiltVarGerm n (t₀ : ℂ) D) (T' : Finset (ℚ × ℕ)) (c' : ℚ × ℕ → ℂ)
    (hrep : D =ᶠ[𝓝 (t₀ : ℂ)] nilsson T' c') : ∀ p ∈ T', piSA n p.2 (c' p) := by
  obtain ⟨T, c, hD, hc⟩ := h
  set d : ℚ × ℕ → ℂ := fun p => (if p ∈ T' then c' p else 0) - (if p ∈ T then c p else 0) with hd
  have hsum : ∀ t, nilsson (T' ∪ T) d t = nilsson T' c' t - nilsson T c t := by
    intro t
    simp only [nilsson, hd, sub_mul, Finset.sum_sub_distrib]
    congr 1
    · rw [← Finset.sum_subset (Finset.subset_union_left (s₁ := T') (s₂ := T))
        (fun p _ hp => by simp [hp])]
      exact Finset.sum_congr rfl fun p hp => by simp [hp]
    · rw [← Finset.sum_subset (Finset.subset_union_right (s₁ := T') (s₂ := T))
        (fun p _ hp => by simp [hp])]
      exact Finset.sum_congr rfl fun p hp => by simp [hp]
  have hz : nilsson (T' ∪ T) d =ᶠ[𝓝 (t₀ : ℂ)] 0 := by
    filter_upwards [hD, hrep] with t h1 h2
    rw [hsum, ← h1, ← h2]
    simp
  have hzero := nilsson_coeff_eq_zero ht₀ hz
  intro p hp
  have hp0 := hzero p (Finset.mem_union_left _ hp)
  by_cases hpT : p ∈ T
  · have : c' p = c p := by simpa [hd, hp, hpT, sub_eq_zero] using hp0
    rw [this]
    exact hc p hpT
  · exact Or.inl (by simpa [hd, hp, hpT] using hp0)

/-- **Non-vacuity check for `FiltVarHyp`, polylogarithm family.**  For `G = π^k Li_d(t)/t` and
the circuit about `1`, *every* finite Nilsson expansion of `γG - G` has coefficients in
`π 𝒮_{n-1-j}` with `n = k + d` — the conclusion of `FiltVarFor (k + d)` for this germ and loop. -/
theorem filtVarConclusion_polyG (k j : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {F : unitInterval → ℂ → ℂ} (hF : Monodromy.IsContinuation (circ r) F)
    (h0 : F 0 =ᶠ[𝓝 (circ r 0)] fun t => (Real.pi : ℂ) ^ k * polyG (j + 1) t)
    (T : Finset (ℚ × ℕ)) (c : ℚ × ℕ → ℂ)
    (hrep : (fun t => F 1 t - (Real.pi : ℂ) ^ k * polyG (j + 1) t) =ᶠ[𝓝 (circ r 1)] nilsson T c) :
    ∀ p ∈ T, piSA (k + (j + 1)) p.2 (c p) := by
  have hb : circ r 1 = ((1 - r : ℝ) : ℂ) := by rw [circ_one]; push_cast; ring
  have hg := filtVar_polyG k j hr0 hr1 hF h0
  rw [hb] at hg hrep
  exact hg.forall_rep (by linarith) T c hrep

/-- **Non-vacuity check for `FiltVarHyp`, the observable `x²`**: every finite Nilsson expansion
of `γG - G` has coefficients in `π 𝒮_{-j}` (`n = 1`). -/
theorem filtVarConclusion_square {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {F : unitInterval → ℂ → ℂ} (hF : Monodromy.IsContinuation (circ r) F)
    (h0 : F 0 =ᶠ[𝓝 (circ r 0)] sqG) (T : Finset (ℚ × ℕ)) (c : ℚ × ℕ → ℂ)
    (hrep : (fun t => F 1 t - sqG t) =ᶠ[𝓝 (circ r 1)] nilsson T c) :
    ∀ p ∈ T, piSA 1 p.2 (c p) := by
  have hb : circ r 1 = ((1 - r : ℝ) : ℂ) := by rw [circ_one]; push_cast; ring
  have hg := filtVar_square hr0 hr1 hF h0
  rw [hb] at hg hrep
  exact hg.forall_rep (by linarith) T c hrep

/-- **The lower bound is sharp at the level of the hypothesis**: in `n = k + d - 1` variables the
conclusion of filtered variation *fails* for the germ `π^k Li_d(t)/t` (`d = j + 1`), because the
coefficient `-2πi π^k/(d-1)!` of `t^{-1}(log t)^{d-1}` is not in `π 𝒮_{n-d}`. -/
theorem not_piSA_polyCoeff {n k j : ℕ} (hn : n < k + (j + 1)) : ¬ piSA n j (polyCoeff k j) := by
  rintro (h0 | ⟨hjn, a, ha, hca⟩)
  · exact polyCoeff_ne_zero k j h0
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · omega
    · have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
      have hfac : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
      have h4 : a = -(2 * I) * (Real.pi : ℂ) ^ k / (j.factorial : ℂ) := by
        apply mul_left_cancel₀ hpi
        rw [← hca, polyCoeff]
        ring
      have h2 : (Real.pi : ℂ) ^ k = (I * (j.factorial : ℂ) / 2) * a := by
        rw [h4]
        field_simp
        rw [I_sq]
        ring
      have hmem : (Real.pi : ℂ) ^ k ∈ saSpan (n - 1 - j) := by
        rw [h2]
        refine qbar_mul_mem_saSpan ?_ ha
        exact div_mem (mul_mem I_mem_Qbar (natCast_mem _ _))
          (by exact_mod_cast natCast_mem KZ.Qbar 2)
      have := (pi_pow_mem_saSpan_iff hk).1 hmem
      omega

end SemialgMoments.FiltVar
