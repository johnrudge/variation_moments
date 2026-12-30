module

public import SemialgMoments.Families.NilGerm

/-!
# Summable families of Nilsson polynomials

`convExp_tsum`: if `F = Σ'_α Σ_{j ≤ J} (log r)^j r^{k₀/e} P_{α j}(r^{1/e})` with polynomials
`P_{α j}(ζ) = Σ_{n ∈ S α} b_{α j n} ζ^n` and `Σ_n |b_{α j n}| ρ₀^n ≤ w_α`, `w` summable, then `F`
has a convergent expansion with `g_j(ζ) = Σ'_α P_{α j}(ζ)`, holomorphic on `‖ζ‖ < ρ₀`.
-/

@[expose] public section
noncomputable section

open Complex Filter Topology Set

namespace SemialgMoments.ArithVar

variable {ι : Type*} (S : ι → Finset ℕ) (b : ι → ℕ → ℕ → ℂ)

/-- The polynomial `Σ_{n ∈ S α} b_{α j n} ζ^n`. -/
def npoly (α : ι) (j : ℕ) (ζ : ℂ) : ℂ := ∑ n ∈ S α, b α j n * ζ ^ n

/-- The coefficient functions `g_j = Σ'_α P_{α j}`. -/
def gsum (j : ℕ) (ζ : ℂ) : ℂ := ∑' α, npoly S b α j ζ

/-- The expansion as a function of `r`. -/
def nsum (e : ℕ) (k₀ : ℤ) (J : ℕ) (r : ℝ) : ℂ :=
  ∑ j ∈ Finset.range (J + 1), ((Real.log r : ℝ) : ℂ) ^ j * ((r ^ ((k₀ : ℝ) / (e : ℝ)) : ℝ) : ℂ) *
    gsum S b j ((r ^ ((1 : ℝ) / (e : ℝ)) : ℝ) : ℂ)

variable {S b} {w : ι → ℝ} {ρ₀ : ℝ}

theorem npoly_le (hb : ∀ α j, ∑ n ∈ S α, ‖b α j n‖ * ρ₀ ^ n ≤ w α) (α : ι) (j : ℕ) {ζ : ℂ}
    (hζ : ‖ζ‖ ≤ ρ₀) : ‖npoly S b α j ζ‖ ≤ w α := by
  refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum fun n _ => ?_) (hb α j))
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hζ n) (norm_nonneg _)

theorem gsum_differentiableOn (hw : Summable w)
    (hb : ∀ α j, ∑ n ∈ S α, ‖b α j n‖ * ρ₀ ^ n ≤ w α) (j : ℕ) :
    DifferentiableOn ℂ (gsum S b j) (Metric.ball 0 ρ₀) :=
  differentiableOn_tsum_of_summable_norm hw
    (fun α => (Differentiable.fun_sum fun n _ =>
      (differentiable_const _).mul (differentiable_id.pow n)).differentiableOn)
    Metric.isOpen_ball fun α ζ hζ =>
      npoly_le hb α j (by rw [mem_ball_zero_iff] at hζ; exact hζ.le)

theorem gsum_analyticAt (hw : Summable w) (hρ : 0 < ρ₀)
    (hb : ∀ α j, ∑ n ∈ S α, ‖b α j n‖ * ρ₀ ^ n ≤ w α) (j : ℕ) :
    AnalyticAt ℂ (gsum S b j) 0 :=
  (gsum_differentiableOn hw hb j).analyticAt (Metric.ball_mem_nhds 0 hρ)

theorem tsum_eq_nsum (hw : Summable w) (hb : ∀ α j, ∑ n ∈ S α, ‖b α j n‖ * ρ₀ ^ n ≤ w α)
    (e : ℕ) (k₀ : ℤ) (J : ℕ) {r : ℝ} (hr : 0 < r) (hrρ : r ^ ((1 : ℝ) / (e : ℝ)) ≤ ρ₀) :
    ∑' α, ∑ j ∈ Finset.range (J + 1), ((Real.log r : ℝ) : ℂ) ^ j *
        ((r ^ ((k₀ : ℝ) / (e : ℝ)) : ℝ) : ℂ) * npoly S b α j ((r ^ ((1 : ℝ) / (e : ℝ)) : ℝ) : ℂ) =
      nsum S b e k₀ J r := by
  have hζ : ‖(((r ^ ((1 : ℝ) / (e : ℝ)) : ℝ)) : ℂ)‖ ≤ ρ₀ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; exact hrρ
  have hs : ∀ j, Summable fun α => npoly S b α j ((r ^ ((1 : ℝ) / (e : ℝ)) : ℝ) : ℂ) := fun j =>
    Summable.of_norm_bounded hw fun α => npoly_le hb α j hζ
  rw [Summable.tsum_finsetSum fun j _ => (hs j).mul_left _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [tsum_mul_left]
  rfl

/-- **A summable family of Nilsson polynomials has a convergent expansion.** -/
theorem convExp_tsum (hw : Summable w) (hρ : 0 < ρ₀)
    (hb : ∀ α j, ∑ n ∈ S α, ‖b α j n‖ * ρ₀ ^ n ≤ w α) {e : ℕ} (he : 0 < e) (k₀ : ℤ) (J : ℕ)
    {F : ℝ → ℂ} (hF : ∀ᶠ r in 𝓝[>] (0 : ℝ), F r = ∑' α, ∑ j ∈ Finset.range (J + 1),
      ((Real.log r : ℝ) : ℂ) ^ j * ((r ^ ((k₀ : ℝ) / (e : ℝ)) : ℝ) : ℂ) *
        npoly S b α j ((r ^ ((1 : ℝ) / (e : ℝ)) : ℝ) : ℂ)) :
    ConvExp F e k₀ J (gsum S b) where
  pos := he
  an := gsum_analyticAt hw hρ hb
  eq := by
    have he' : (0 : ℝ) < e := by exact_mod_cast he
    have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ^ ((1 : ℝ) / (e : ℝ)) ≤ ρ₀ := by
      have hc : ContinuousWithinAt (fun r : ℝ => r ^ ((1 : ℝ) / (e : ℝ))) (Ici 0) 0 :=
        (Real.continuousAt_rpow_const 0 _ (Or.inr (by positivity))).continuousWithinAt
      have ht : Tendsto (fun r : ℝ => r ^ ((1 : ℝ) / (e : ℝ))) (𝓝[>] 0) (𝓝 0) := by
        have := (hc.tendsto).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
        rwa [Real.zero_rpow (by positivity)] at this
      exact ht.eventually (ge_mem_nhds hρ)
    filter_upwards [hF, hev, self_mem_nhdsWithin] with r h1 h2 h3
    rw [h1, tsum_eq_nsum hw hb e k₀ J h3 h2]
    rfl

end SemialgMoments.ArithVar
