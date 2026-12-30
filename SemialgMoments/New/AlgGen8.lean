module

public import SemialgMoments.New.AlgGen7

/-!
# Laurent coefficients at infinity

`tendsto_mul_of_hasSum`: if `r(s) = Σ_m N_m s^{-m-1}` for large `|s|`, then `s r(s) → N_0`.
-/

open MeasureTheory Metric Set Filter Bornology Topology Problem26 Problem26.Thimble
open OAI.NumberTheory.Transcendence

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false

@[expose] public section
noncomputable section

namespace SemialgMoments

/-- A geometric bound on the coefficients of a convergent germ at `∞`. -/
theorem norm_coeff_le {N : ℕ → ℂ} {ρ : ℝ} {r : ℂ → ℂ}
    (h : ∀ s : ℂ, ρ < ‖s‖ → HasSum (fun m => N m * s⁻¹ ^ (m + 1)) (r s)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m, ‖N m‖ ≤ C * (max ρ 0 + 1) ^ (m + 1) := by
  set ρ₁ : ℝ := max ρ 0 + 1 with hρ₁
  have hρ₁0 : 0 < ρ₁ := by
    have := le_max_right ρ 0
    rw [hρ₁]; linarith
  set s₀ : ℂ := (ρ₁ : ℂ) with hs₀d
  have hs₀ : ‖s₀‖ = ρ₁ := by
    rw [hs₀d, Complex.norm_real, Real.norm_of_nonneg hρ₁0.le]
  have hs₀ρ : ρ < ‖s₀‖ := by
    rw [hs₀, hρ₁]
    have := le_max_left ρ 0
    linarith
  have hs₀0 : s₀ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hs₀
    exact absurd hs₀.symm hρ₁0.ne'
  have h0 : Tendsto (fun m => ‖N m * s₀⁻¹ ^ (m + 1)‖) atTop (𝓝 0) := by
    have := (h s₀ hs₀ρ).summable.tendsto_atTop_zero
    simpa using this.norm
  obtain ⟨C, hC⟩ := h0.bddAbove_range
  have hCm : ∀ m, ‖N m * s₀⁻¹ ^ (m + 1)‖ ≤ C := fun m => hC ⟨m, rfl⟩
  refine ⟨C, (norm_nonneg _).trans (hCm 0), fun m => ?_⟩
  have h1 : ‖N m * s₀⁻¹ ^ (m + 1)‖ = ‖N m‖ * (ρ₁ ^ (m + 1))⁻¹ := by
    rw [norm_mul, norm_pow, norm_inv, hs₀, ← inv_pow]
  have h2 := hCm m
  rw [h1] at h2
  have h3 : (0 : ℝ) < ρ₁ ^ (m + 1) := by positivity
  rw [← div_eq_mul_inv, div_le_iff₀ h3] at h2
  exact h2

/-- `s r(s) → N_0` at infinity. -/
theorem tendsto_mul_of_hasSum {N : ℕ → ℂ} {ρ : ℝ} {r : ℂ → ℂ}
    (h : ∀ s : ℂ, ρ < ‖s‖ → HasSum (fun m => N m * s⁻¹ ^ (m + 1)) (r s)) :
    Tendsto (fun s => s * r s) (cobounded ℂ) (𝓝 (N 0)) := by
  obtain ⟨C, hC0, hC⟩ := norm_coeff_le h
  set ρ₁ : ℝ := max ρ 0 + 1 with hρ₁
  have hρ₁0 : 0 < ρ₁ := by
    have := le_max_right ρ 0
    rw [hρ₁]; linarith
  have key : ∀ s : ℂ, 2 * ρ₁ < ‖s‖ → ‖s * r s - N 0‖ ≤ (2 * C * ρ₁ ^ 2) * ‖s‖⁻¹ := by
    intro s hs
    have hsn : 0 < ‖s‖ := by nlinarith
    have hs0 : s ≠ 0 := norm_pos_iff.1 hsn
    have hsρ : ρ < ‖s‖ := by
      have h1 := le_max_left ρ 0
      nlinarith
    have h1 : HasSum (fun m => N m * s⁻¹ ^ m) (s * r s) := by
      refine ((h s hsρ).mul_left s).congr_fun fun m => ?_
      rw [pow_succ]
      field_simp
    have h2 : HasSum (fun j => N (j + 1) * s⁻¹ ^ (j + 1)) (s * r s - N 0) := by
      have h3 := (hasSum_nat_add_iff' (f := fun m => N m * s⁻¹ ^ m) 1).2 h1
      simpa using h3
    set x : ℝ := ρ₁ * ‖s‖⁻¹ with hx
    have hx0 : 0 ≤ x := by positivity
    have hx1 : x ≤ 1 / 2 := by
      rw [hx, mul_inv_le_iff₀ hsn]
      nlinarith
    have hxlt : x < 1 := by linarith
    have hgeo : HasSum (fun j => (C * ρ₁ ^ 2 * ‖s‖⁻¹) * x ^ j)
        ((C * ρ₁ ^ 2 * ‖s‖⁻¹) * (1 - x)⁻¹) := (hasSum_geometric_of_lt_one hx0 hxlt).mul_left _
    have hbd : ∀ j, ‖N (j + 1) * s⁻¹ ^ (j + 1)‖ ≤ (C * ρ₁ ^ 2 * ‖s‖⁻¹) * x ^ j := by
      intro j
      rw [norm_mul, norm_pow, norm_inv]
      have h4 : ‖N (j + 1)‖ ≤ C * ρ₁ ^ (j + 2) := by
        have := hC (j + 1)
        rw [show j + 1 + 1 = j + 2 by ring] at this
        exact this
      have h5 : (C * ρ₁ ^ 2 * ‖s‖⁻¹) * x ^ j = (C * ρ₁ ^ (j + 2)) * ‖s‖⁻¹ ^ (j + 1) := by
        rw [hx, mul_pow]
        ring
      rw [h5]
      gcongr
    have h6 := tsum_of_norm_bounded hgeo hbd
    rw [h2.tsum_eq] at h6
    refine h6.trans ?_
    have h7 : (1 - x)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    have h8 : 0 ≤ C * ρ₁ ^ 2 * ‖s‖⁻¹ := by positivity
    calc C * ρ₁ ^ 2 * ‖s‖⁻¹ * (1 - x)⁻¹ ≤ C * ρ₁ ^ 2 * ‖s‖⁻¹ * 2 := by gcongr
      _ = 2 * C * ρ₁ ^ 2 * ‖s‖⁻¹ := by ring
  have hz : Tendsto (fun s : ℂ => s * r s - N 0) (cobounded ℂ) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun s : ℂ => (2 * C * ρ₁ ^ 2) * ‖s‖⁻¹) ?_ ?_
    · filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop (2 * ρ₁)] with s hs
      exact key s hs
    · have := (tendsto_inv_atTop_zero.comp (tendsto_norm_cobounded_atTop (E := ℂ))).const_mul
        (2 * C * ρ₁ ^ 2)
      rw [mul_zero] at this
      exact this
  have := hz.add_const (N 0)
  simpa using this

/-! ## Shifting a principal part -/

/-- Multiplying a principal part at `a` by `s` shifts its coefficients. -/
theorem sum_shift (a s : ℂ) (hsa : s ≠ a) (c : ℕ → ℂ) (n : ℕ) (hc : c n = 0) :
    s * ∑ k ∈ Finset.range n, c k * (s - a)⁻¹ ^ (k + 1)
      = c 0 + ∑ j ∈ Finset.range n, (c (j + 1) + a * c j) * (s - a)⁻¹ ^ (j + 1) := by
  have hu : s - a ≠ 0 := sub_ne_zero.2 hsa
  have h1 : ∑ k ∈ Finset.range n, c k * (s - a)⁻¹ ^ k
      = c 0 + ∑ j ∈ Finset.range n, c (j + 1) * (s - a)⁻¹ ^ (j + 1) := by
    have h2 : ∑ k ∈ Finset.range (n + 1), c k * (s - a)⁻¹ ^ k
        = (∑ j ∈ Finset.range n, c (j + 1) * (s - a)⁻¹ ^ (j + 1)) + c 0 * (s - a)⁻¹ ^ 0 :=
      Finset.sum_range_succ' _ n
    rw [Finset.sum_range_succ, hc, zero_mul, add_zero] at h2
    rw [h2]
    ring
  have h3 : (s - a) * ∑ k ∈ Finset.range n, c k * (s - a)⁻¹ ^ (k + 1)
      = ∑ k ∈ Finset.range n, c k * (s - a)⁻¹ ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : (s - a) * (s - a)⁻¹ ^ (k + 1) = (s - a)⁻¹ ^ k := by
      rw [pow_succ, show (s - a) * ((s - a)⁻¹ ^ k * (s - a)⁻¹)
        = (s - a)⁻¹ ^ k * ((s - a) * (s - a)⁻¹) from by ring, mul_inv_cancel₀ hu, mul_one]
    calc (s - a) * (c k * (s - a)⁻¹ ^ (k + 1))
        = c k * ((s - a) * (s - a)⁻¹ ^ (k + 1)) := by ring
      _ = c k * (s - a)⁻¹ ^ k := by rw [hk]
  have h4 : a * ∑ k ∈ Finset.range n, c k * (s - a)⁻¹ ^ (k + 1)
      = ∑ j ∈ Finset.range n, a * c j * (s - a)⁻¹ ^ (j + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have h5 : s * ∑ k ∈ Finset.range n, c k * (s - a)⁻¹ ^ (k + 1)
      = (s - a) * ∑ k ∈ Finset.range n, c k * (s - a)⁻¹ ^ (k + 1)
        + a * ∑ k ∈ Finset.range n, c k * (s - a)⁻¹ ^ (k + 1) := by ring
  rw [h5, h3, h4, h1, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-! ## All coefficients at infinity -/

/-- **If a function is meromorphic on `ℂ`, has an expansion `Σ_m N_m s^{-m-1}` near `∞`, and all
the coefficients of its principal parts at its (algebraic) poles lie in `π𝒫`, then every `N_m`
lies in `π𝒫`.** -/
theorem piP_coeff_infty : ∀ (m : ℕ) {r : ℂ → ℂ} {Z : Finset ℂ} {n : ℂ → ℕ} {c : ℂ → ℕ → ℂ}
    {hfun : ℂ → ℂ → ℂ} {N : ℕ → ℂ} {ρ : ℝ},
    (∀ a ∈ Z, a ∈ KZ.Qbar) →
    (∀ s ∉ (Z : Set ℂ), DifferentiableAt ℂ r s) →
    (∀ a ∈ Z, AnalyticAt ℂ (hfun a) a) →
    (∀ a ∈ Z, ∀ᶠ s in 𝓝[≠] a,
      r s = (∑ k ∈ Finset.range (n a), c a k * (s - a)⁻¹ ^ (k + 1)) + hfun a s) →
    (∀ a ∈ Z, ∀ k, n a ≤ k → c a k = 0) →
    (∀ a ∈ Z, ∀ k, piP (c a k)) →
    (∀ s : ℂ, ρ < ‖s‖ → HasSum (fun m => N m * s⁻¹ ^ (m + 1)) (r s)) →
    piP (N m) := by
  intro m
  induction m with
  | zero =>
    intro r Z n c hfun N ρ hZQ hr han hpp hcz hcP hser
    -- `s r(s) → N 0`
    have hmul := tendsto_mul_of_hasSum hser
    -- `r → 0`
    have htend : Tendsto r (cocompact ℂ) (𝓝 0) := by
      rw [← Metric.cobounded_eq_cocompact]
      have h1 : Tendsto (fun s : ℂ => (s * r s) * (s - 0)⁻¹) (cobounded ℂ) (𝓝 (N 0 * 0)) :=
        hmul.mul (tendsto_sub_inv_cobounded 0)
      rw [mul_zero] at h1
      refine h1.congr' ?_
      filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop 0] with s hs
      have hs0 : s ≠ 0 := norm_pos_iff.1 hs
      rw [sub_zero]
      field_simp
    -- the expansion with one extra (vanishing) term
    have hpp1 : ∀ a ∈ Z, ∀ᶠ s in 𝓝[≠] a,
        r s = (∑ k ∈ Finset.range (n a + 1), c a k * (s - a)⁻¹ ^ (k + 1)) + hfun a s := by
      intro a ha
      filter_upwards [hpp a ha] with s hs
      rw [hs, Finset.sum_range_succ, hcz a ha (n a) le_rfl, zero_mul, add_zero]
    have hsum := eq_sum_principal_parts (r := r) (Z := Z) hr (n := fun a => n a + 1) (c := c)
      (hf := hfun) han hpp1 htend
    obtain ⟨C, hC⟩ := Z.finite_toSet.isBounded.exists_norm_le
    have hfarZ : ∀ᶠ s : ℂ in cobounded ℂ, s ∉ (Z : Set ℂ) := by
      filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop C] with s hs h
      exact absurd (hC s h) (not_le.2 hs)
    have hlim : Tendsto (fun s : ℂ => s * r s) (cobounded ℂ) (𝓝 (∑ a ∈ Z, c a 0)) := by
      have h1 : Tendsto (fun s : ℂ =>
          ∑ a ∈ Z, s * ∑ k ∈ Finset.range (n a + 1), c a k * (s - a)⁻¹ ^ (k + 1))
          (cobounded ℂ) (𝓝 (∑ a ∈ Z, c a 0)) :=
        tendsto_finsetSum _ fun a _ => tendsto_mul_pp a (c a) (n a)
      refine h1.congr' ?_
      filter_upwards [hfarZ] with s h1
      rw [hsum s h1, Finset.mul_sum]
    rw [tendsto_nhds_unique hmul hlim]
    exact piP_sum Z fun a ha => hcP a ha 0
  | succ m ih =>
    intro r Z n c hfun N ρ hZQ hr han hpp hcz hcP hser
    refine ih (r := fun s => s * r s - N 0) (Z := Z) (n := n)
      (c := fun a j => c a (j + 1) + a * c a j)
      (hfun := fun a s => c a 0 + s * hfun a s - N 0) (N := fun j => N (j + 1))
      (ρ := max ρ 0) hZQ ?_ ?_ ?_ ?_ ?_ ?_
    · intro s hs
      exact ((differentiableAt_id.mul (hr s hs)).sub_const _)
    · intro a ha
      exact ((analyticAt_const.add (analyticAt_id.mul (han a ha))).sub analyticAt_const)
    · intro a ha
      filter_upwards [hpp a ha, self_mem_nhdsWithin] with s hs hsa
      have hsa' : s ≠ a := hsa
      show s * r s - N 0 = _
      rw [hs, mul_add, sum_shift a s hsa' (c a) (n a) (hcz a ha (n a) le_rfl)]
      ring
    · intro a ha k hk
      rw [hcz a ha (k + 1) (hk.trans (Nat.le_succ k)), hcz a ha k hk, mul_zero, add_zero]
    · intro a ha k
      exact piP_add (hcP a ha (k + 1)) (piP_mul (qbar_mem_periodRing (hZQ a ha)) (hcP a ha k))
    · intro s hs
      have hs0 : s ≠ 0 := by
        have := le_max_right ρ 0
        exact norm_pos_iff.1 (by linarith)
      have hsρ : ρ < ‖s‖ := lt_of_le_of_lt (le_max_left ρ 0) hs
      have h1 : HasSum (fun m => N m * s⁻¹ ^ m) (s * r s) := by
        refine ((hser s hsρ).mul_left s).congr_fun fun m => ?_
        rw [pow_succ]
        field_simp
      have h2 := (hasSum_nat_add_iff' (f := fun m => N m * s⁻¹ ^ m) 1).2 h1
      simpa using h2

end SemialgMoments

end
