module

public import SemialgMoments.Shifts.MobNils
public import SemialgMoments.Shifts.MobSeries

/-!
# The substitution `t ↦ t/(1+bt)` on convergent Nilsson series

`gB b` converges on every radius `r` with `|b| r < 1`, with majorant sum `r/(1-|b|r)` and sum
`mob b t` (`absConv_gB`, `majorant_gB`, `eval_gB`). Hence `p(t/(1+bt))` is a convergent Nilsson
series at `t₁` whenever `p` is one at `mob b t₁` (`mob_mem_CR`).
-/

@[expose] public section
noncomputable section

open Set Metric Complex Filter Topology PowerSeries
open scoped PowerSeries
open SemialgMoments.Monodromy SemialgMoments.PSEval SemialgMoments.ThmE.Analytic

namespace SemialgMoments.Shifts

variable {b : ℂ} {r : ℝ}

theorem norm_coeff_gB (b : ℂ) (r : ℝ) (n : ℕ) :
    ‖coeff (n + 1) (gB b)‖ * r ^ (n + 1) = r * (‖b‖ * r) ^ n := by
  simp only [gB, coeff_mk, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
    Nat.add_sub_cancel, norm_pow, norm_neg]
  ring

theorem hasSum_majorant_gB (hr : 0 ≤ r) (hbr : ‖b‖ * r < 1) :
    HasSum (fun n => ‖coeff n (gB b)‖ * r ^ n) (r / (1 - ‖b‖ * r)) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_one]
  have h0 : ‖coeff 0 (gB b)‖ = 0 := by simp [gB]
  rw [h0, sub_zero]
  have := (hasSum_geometric_of_lt_one (mul_nonneg (norm_nonneg b) hr) hbr).mul_left r
  convert this using 1
  · funext n; exact norm_coeff_gB b r n
  · rw [div_eq_mul_inv]

theorem absConv_gB (hr : 0 ≤ r) (hbr : ‖b‖ * r < 1) : AbsConv (gB b) r :=
  (hasSum_majorant_gB hr hbr).summable

theorem majorant_gB (hr : 0 ≤ r) (hbr : ‖b‖ * r < 1) :
    ∑' n, ‖coeff n (gB b)‖ * r ^ n = r / (1 - ‖b‖ * r) :=
  (hasSum_majorant_gB hr hbr).tsum_eq

theorem eval_gB {t : ℂ} (hbt : ‖b * t‖ < 1) : eval (gB b) t = mob b t := by
  have hne : 1 + b * t ≠ 0 := by
    intro h
    have : b * t = -1 := by linear_combination h
    rw [this] at hbt; simp at hbt
  have hg := hasSum_geometric_of_norm_lt_one (show ‖-(b * t)‖ < 1 by rwa [norm_neg])
  have h1 : HasSum (fun n => coeff (n + 1) (gB b) * t ^ (n + 1)) (t * (1 - -(b * t))⁻¹) := by
    convert hg.mul_left t using 1
    funext n
    simp only [gB, coeff_mk, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel]
    rw [neg_mul_eq_neg_mul, mul_pow, pow_succ]; ring
  have h2 : HasSum (fun n => coeff n (gB b) * t ^ n) (t * (1 - -(b * t))⁻¹) := by
    rw [← hasSum_nat_add_iff' 1]
    simpa [gB] using h1
  rw [eval, h2.tsum_eq, mob, sub_neg_eq_add, div_eq_mul_inv]

variable {S : Set ℂ} {t₁ : ℂ}

/-- **Convergent Nilsson series under `t ↦ t/(1+bt)`.** -/
theorem mob_mem_CR (hS : S.Finite) (hinf : b ≠ 0 → b⁻¹ ∈ S) (ht : 1 + b * t₁ ≠ 0) {ρ : ℝ}
    (hρ : ‖mob b t₁‖ < ρ) {p : ℂ⟦X⟧} (hp : p ∈ CR (mob b t₁) hS ρ hρ) (hr : 0 ≤ r)
    (hbr : ‖b‖ * r < 1) (hrρ : r / (1 - ‖b‖ * r) ≤ ρ) (ht₁ : ‖t₁‖ < r) :
    p.subst (gB b) ∈ CR t₁ (mobS_finite b hS) r ht₁ := by
  have hg := absConv_gB hr hbr
  have hM : ∑' n, ‖coeff n (gB b)‖ * r ^ n ≤ ρ := by rw [majorant_gB hr hbr]; exact hrρ
  refine ⟨absConv_subst hr (constantCoeff_gB b) hg hp.1 hM, ?_⟩
  obtain ⟨φ, hφ⟩ := hp.2
  refine ⟨mobN ht hinf hS φ, ?_⟩
  refine (rep_mobO ht (φ : O S (mob b t₁))).trans ?_
  have h1 := hφ.comp_tendsto (analyticAt_mob ht).continuousAt.tendsto
  have h2 : ∀ᶠ z in 𝓝 t₁, ‖z‖ < r :=
    (continuous_norm.continuousAt).eventually (gt_mem_nhds ht₁)
  filter_upwards [h1, h2] with z hz1 hz2
  simp only [Function.comp_apply] at hz1 ⊢
  have hbz : ‖b * z‖ < 1 := by
    rw [norm_mul]
    calc ‖b‖ * ‖z‖ ≤ ‖b‖ * r := mul_le_mul_of_nonneg_left hz2.le (norm_nonneg _)
      _ < 1 := hbr
  rw [hz1, eval_subst hr (constantCoeff_gB b) hg hp.1 hM hz2.le, eval_gB hbz]

end SemialgMoments.Shifts

end
