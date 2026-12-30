module

public import SemialgMoments.Families.MonoCore

/-!
# Expansion of a single contribution `Fa α`
-/

@[expose] public section
noncomputable section

open Real Set MeasureTheory Finset

namespace SemialgMoments.MonoDens

open LogMono

variable {k : ℕ}

/-- The binomial expansion of `(-log(r/v))^j (r/v)^μ`. -/
theorem binom_term {r v : ℝ} (hr : 0 < r) (hv : 0 < v) (μ : ℝ) {j : ℕ} (hj : j < k + 1) :
    lmono μ j (r / v) = ∑ i ∈ range (k + 1), (if i ≤ j then ((j.choose i : ℝ) * (-1) ^ i *
      Real.log r ^ i * Real.log v ^ (j - i)) else 0) * (r ^ μ * v ^ (-μ)) := by
  rw [lmono, Real.log_div hr.ne' hv.ne', Real.div_rpow hr.le hv.le, Real.rpow_neg hv.le,
    show -(Real.log r - Real.log v) = -Real.log r + Real.log v by ring, add_pow, Finset.sum_mul]
  simp_rw [ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  have hf : (range (k + 1)).filter (fun i => i ≤ j) = range (j + 1) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hf]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [neg_pow]
  field_simp

/-- The real coefficient attached to `(μ, j, i)` at the scale `v`. -/
def tR (Cδ : ℝ) (a : ℝ → ℕ → ℝ) (μ : ℝ) (j i : ℕ) (v : ℝ) : ℝ :=
  if i ≤ j then Cδ * a μ j * (j.choose i : ℝ) * (-1) ^ i * Real.log v ^ (j - i) * v ^ (-μ) else 0

/-- **The expansion of `v⁻¹ dens(r/v)`.** -/
theorem scaled_expansion (δ α : Fin (k + 1) → ℕ) (a : ℝ → ℕ → ℝ)
    (hrep : ∀ ρ ∈ Ioc (0 : ℝ) 1, Hn k (lam δ α) ρ =
      ∑ μ ∈ Finset.univ.image (lam δ α), ∑ j ∈ range (k + 1), a μ j * lmono μ j ρ)
    {r v : ℝ} (hr : 0 < r) (hrv : r < v) :
    v⁻¹ * dens k δ α (r / v) = ∑ i ∈ range (k + 1), Real.log r ^ i * r⁻¹ *
      ∑ μ ∈ Finset.univ.image (lam δ α),
        (∑ j ∈ range (k + 1), tR (∏ i, (δ i : ℝ))⁻¹ a μ j i v) * r ^ μ := by
  have hv : 0 < v := hr.trans hrv
  have hrv' : r / v ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hr hv, (div_lt_one hv).2 hrv⟩
  set Cδ : ℝ := (∏ i, (δ i : ℝ))⁻¹
  set Λ := Finset.univ.image (lam δ α)
  let T : ℝ → ℕ → ℕ → ℝ := fun μ j i => if i ≤ j then Cδ * r⁻¹ * a μ j *
    ((j.choose i : ℝ) * (-1) ^ i * Real.log r ^ i * Real.log v ^ (j - i)) * (r ^ μ * v ^ (-μ))
    else 0
  have hL : v⁻¹ * dens k δ α (r / v) = ∑ μ ∈ Λ, ∑ j ∈ range (k + 1), ∑ i ∈ range (k + 1),
      T μ j i := by
    rw [dens_formula δ α hrv', hrep _ ⟨hrv'.1, hrv'.2.le⟩, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [binom_term hr hv μ (Finset.mem_range.1 hj), Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [T, Cδ]
    split_ifs
    · field_simp
    · simp
  have hR : ∑ i ∈ range (k + 1), Real.log r ^ i * r⁻¹ * ∑ μ ∈ Λ,
      (∑ j ∈ range (k + 1), tR Cδ a μ j i v) * r ^ μ =
      ∑ μ ∈ Λ, ∑ j ∈ range (k + 1), ∑ i ∈ range (k + 1), T μ j i := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    simp only [T, tR]
    split_ifs
    · ring
    · simp
  rw [hL, hR]

/-- `|log v| ≤ L` and `v^{-μ} ≤ c₀^{-μ}` on `[c₀, C₀]`. -/
theorem tR_le (Cδ : ℝ) (hC : 0 ≤ Cδ) (a : ℝ → ℕ → ℝ) {μ : ℝ} (hμ : 0 ≤ μ) {j i : ℕ}
    (hj : j < k + 1) {c₀ C₀ v : ℝ} (hc₀ : 0 < c₀) (hv : c₀ ≤ v) (hvC : v ≤ C₀) :
    |tR Cδ a μ j i v| ≤ Cδ * |a μ j| * 2 ^ k * (1 + |Real.log c₀| + |Real.log C₀|) ^ k *
      c₀ ^ (-μ) := by
  have hv0 : 0 < v := hc₀.trans_le hv
  set L := 1 + |Real.log c₀| + |Real.log C₀|
  have hL1 : 1 ≤ L := by simp only [L]; linarith [abs_nonneg (Real.log c₀), abs_nonneg (Real.log C₀)]
  have hlog : |Real.log v| ≤ L := by
    have h1 := Real.log_le_log hc₀ hv
    have h2 := Real.log_le_log hv0 hvC
    rw [abs_le]; constructor
    · linarith [neg_abs_le (Real.log c₀), abs_nonneg (Real.log C₀)]
    · linarith [le_abs_self (Real.log C₀), abs_nonneg (Real.log c₀)]
  have hpow : v ^ (-μ) ≤ c₀ ^ (-μ) := Real.rpow_le_rpow_of_nonpos hc₀ hv (by linarith)
  unfold tR
  split_ifs with hij
  · rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hC, abs_pow, abs_neg, abs_one,
      one_pow, mul_one, abs_of_nonneg (Real.rpow_nonneg hv0.le _), Nat.abs_cast, abs_pow]
    have hch : (j.choose i : ℝ) ≤ 2 ^ k := by
      have : j.choose i ≤ 2 ^ k :=
        (Nat.choose_le_two_pow j i).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      exact_mod_cast this
    have hl : |Real.log v| ^ (j - i) ≤ L ^ k :=
      (pow_le_pow_left₀ (abs_nonneg _) hlog _).trans (pow_le_pow_right₀ hL1 (by omega))
    have h0 : 0 ≤ Cδ * |a μ j| := mul_nonneg hC (abs_nonneg _)
    have h3 : 0 ≤ |Real.log v| ^ (j - i) := by positivity
    have h4 : 0 ≤ v ^ (-μ) := Real.rpow_nonneg hv0.le _
    calc Cδ * |a μ j| * (j.choose i : ℝ) * |Real.log v| ^ (j - i) * v ^ (-μ)
        ≤ Cδ * |a μ j| * 2 ^ k * L ^ k * c₀ ^ (-μ) := by
          gcongr
    _ = _ := rfl
  · rw [abs_zero]
    have : 0 ≤ c₀ ^ (-μ) := Real.rpow_nonneg hc₀.le _
    positivity

end SemialgMoments.MonoDens
