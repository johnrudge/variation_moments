module

public import SemialgMoments.Families.MonoDens
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Bochner form of the monomial push-forward identity
-/

@[expose] public section
noncomputable section

open Real Set MeasureTheory ENNReal

namespace SemialgMoments.MonoDens

variable {k : ℕ} (δ α : Fin (k + 1) → ℕ) (hδ : ∀ i, 0 < δ i)
include hδ

theorem measurable_mono : Measurable fun t : Fin (k + 1) → ℝ => ∏ i, t i ^ δ i := by fun_prop

theorem prod_pow_mem {t : Fin (k + 1) → ℝ} (ht : t ∈ cube (k + 1)) (β : Fin (k + 1) → ℕ) :
    0 ≤ ∏ i, t i ^ β i ∧ ∏ i, t i ^ β i ≤ 1 :=
  ⟨Finset.prod_nonneg fun i _ => pow_nonneg ((Set.mem_univ_pi.1 ht) i).1.le _,
   Finset.prod_le_one₀ (fun i _ => pow_nonneg ((Set.mem_univ_pi.1 ht) i).1.le _)
    fun i _ => pow_le_one₀ ((Set.mem_univ_pi.1 ht) i).1.le ((Set.mem_univ_pi.1 ht) i).2.le⟩

omit hδ in
theorem volume_cube (n : ℕ) : volume (cube n) = 1 := by
  rw [cube, volume_pi_pi]; simp

theorem lint_dens_le : ∫⁻ r in Ioo 0 1, ENNReal.ofReal (dens k δ α r) ≤ 1 := by
  have h := push k δ α hδ (fun _ => 1) measurable_const
  simp only [one_mul] at h
  rw [← h]
  calc ∫⁻ t in cube (k + 1), ENNReal.ofReal (∏ i, t i ^ α i)
      ≤ ∫⁻ _t in cube (k + 1), 1 := setLIntegral_mono measurable_const fun t ht =>
        ENNReal.ofReal_le_one.2 (prod_pow_mem δ hδ ht α).2
    _ = 1 := by rw [setLIntegral_const, volume_cube, one_mul]

theorem dens_integrable : Integrable (dens k δ α) := by
  refine ⟨(measurable_dens δ α hδ).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (dens_nonneg δ α))]
  have : ∫⁻ r, ENNReal.ofReal (dens k δ α r) = ∫⁻ r in Ioo 0 1, ENNReal.ofReal (dens k δ α r) := by
    rw [← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun r => ?_
    by_cases hr : r ∈ Ioo (0 : ℝ) 1
    · rw [indicator_of_mem hr]
    · rw [indicator_of_notMem hr, dens, indicator_of_notMem hr, ENNReal.ofReal_zero]
  rw [this]
  exact (lint_dens_le δ α hδ).trans_lt ENNReal.one_lt_top

theorem integral_dens_le : ∫ r, dens k δ α r ≤ 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (dens_nonneg δ α))
    (measurable_dens δ α hδ).aestronglyMeasurable]
  have : ∫⁻ r, ENNReal.ofReal (dens k δ α r) = ∫⁻ r in Ioo 0 1, ENNReal.ofReal (dens k δ α r) := by
    rw [← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun r => ?_
    by_cases hr : r ∈ Ioo (0 : ℝ) 1
    · rw [indicator_of_mem hr]
    · rw [indicator_of_notMem hr, dens, indicator_of_notMem hr, ENNReal.ofReal_zero]
  rw [this]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by
    rw [ENNReal.ofReal_one]; exact lint_dens_le δ α hδ)

/-- The push-forward identity for nonnegative bounded test functions. -/
theorem push_int_nonneg {φ : ℝ → ℝ} (hφ : Measurable φ) (hφ0 : ∀ r, 0 ≤ φ r) {B : ℝ}
    (hB : ∀ r, φ r ≤ B) :
    ∫ t in cube (k + 1), φ (∏ i, t i ^ δ i) * ∏ i, t i ^ α i = ∫ r, φ r * dens k δ α r := by
  have h := push k δ α hδ (fun r => ENNReal.ofReal (φ r)) (ENNReal.measurable_ofReal.comp hφ)
  have hL : ∫ t in cube (k + 1), φ (∏ i, t i ^ δ i) * ∏ i, t i ^ α i =
      (∫⁻ t in cube (k + 1), ENNReal.ofReal (φ (∏ i, t i ^ δ i)) *
        ENNReal.ofReal (∏ i, t i ^ α i)).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae]
    · congr 1
      refine setLIntegral_congr_fun (measurableSet_cube _) fun t ht => ?_
      rw [ENNReal.ofReal_mul (hφ0 _)]
    · exact (ae_restrict_iff' (measurableSet_cube _)).2 (Filter.Eventually.of_forall
        fun t ht => mul_nonneg (hφ0 _) (prod_pow_mem δ hδ ht α).1)
    · exact ((hφ.comp (measurable_mono δ hδ)).mul (by fun_prop)).aestronglyMeasurable
  have hR : ∫ r, φ r * dens k δ α r =
      (∫⁻ r in Ioo 0 1, ENNReal.ofReal (φ r) * ENNReal.ofReal (dens k δ α r)).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun r =>
      mul_nonneg (hφ0 r) (dens_nonneg δ α r))
      ((hφ.mul (measurable_dens δ α hδ)).aestronglyMeasurable)]
    congr 1
    rw [← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun r => ?_
    by_cases hr : r ∈ Ioo (0 : ℝ) 1
    · rw [indicator_of_mem hr, ENNReal.ofReal_mul (hφ0 _)]
    · rw [indicator_of_notMem hr, dens, indicator_of_notMem hr, mul_zero, ENNReal.ofReal_zero]
  rw [hL, hR, h]

/-- **The push-forward identity** for bounded real test functions. -/
theorem push_int {φ : ℝ → ℝ} (hφ : Measurable φ) {B : ℝ} (hB : ∀ r, |φ r| ≤ B) :
    ∫ t in cube (k + 1), φ (∏ i, t i ^ δ i) * ∏ i, t i ^ α i = ∫ r, φ r * dens k δ α r := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have h1 := push_int_nonneg δ α hδ (φ := fun r => φ r + B) (hφ.add measurable_const)
    (fun r => by linarith [neg_abs_le (φ r), hB r]) (B := 2 * B)
    (fun r => by linarith [le_abs_self (φ r), hB r])
  have h2 := push_int_nonneg δ α hδ (φ := fun _ => B) measurable_const (fun _ => hB0)
    (B := B) (fun _ => le_rfl)
  have hfin : IsFiniteMeasure (volume.restrict (cube (k + 1))) :=
    ⟨by rw [Measure.restrict_apply_univ, volume_cube]; exact ENNReal.one_lt_top⟩
  have hi : ∀ ψ : ℝ → ℝ, Measurable ψ → (∀ r, |ψ r| ≤ 2 * B + B) →
      IntegrableOn (fun t : Fin (k + 1) → ℝ => ψ (∏ i, t i ^ δ i) * ∏ i, t i ^ α i)
        (cube (k + 1)) := fun ψ hψ hψB => by
    refine Integrable.of_bound (C := 2 * B + B)
      ((hψ.comp (measurable_mono δ hδ)).mul (by fun_prop)).aestronglyMeasurable ?_
    refine (ae_restrict_iff' (measurableSet_cube _)).2 (Filter.Eventually.of_forall fun t ht => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (prod_pow_mem δ hδ ht α).1]
    nlinarith [hψB (∏ i, t i ^ δ i), abs_nonneg (ψ (∏ i, t i ^ δ i)), (prod_pow_mem δ hδ ht α).1,
      (prod_pow_mem δ hδ ht α).2]
  have hd := dens_integrable δ α hδ
  have hj : ∀ ψ : ℝ → ℝ, Measurable ψ → (∀ r, |ψ r| ≤ 2 * B + B) →
      Integrable fun r => ψ r * dens k δ α r := fun ψ hψ hψB =>
    hd.bdd_mul hψ.aestronglyMeasurable (Filter.Eventually.of_forall fun r => by
      rw [Real.norm_eq_abs]; exact hψB r)
  have e1 : ∫ t in cube (k + 1), φ (∏ i, t i ^ δ i) * ∏ i, t i ^ α i =
      (∫ t in cube (k + 1), (φ (∏ i, t i ^ δ i) + B) * ∏ i, t i ^ α i) -
        ∫ t in cube (k + 1), B * ∏ i, t i ^ α i := by
    rw [← integral_sub (hi (fun r => φ r + B) (hφ.add measurable_const) fun r => by
        rw [abs_le]; constructor <;> linarith [abs_le.1 (hB r)])
      (hi (fun _ => B) measurable_const fun r => by rw [abs_of_nonneg hB0]; linarith)]
    congr 1; funext t; ring
  have e2 : ∫ r, φ r * dens k δ α r =
      (∫ r, (φ r + B) * dens k δ α r) - ∫ r, B * dens k δ α r := by
    rw [← integral_sub (hj (fun r => φ r + B) (hφ.add measurable_const) fun r => by
        rw [abs_le]; constructor <;> linarith [abs_le.1 (hB r)])
      (hj (fun _ => B) measurable_const fun r => by rw [abs_of_nonneg hB0]; linarith)]
    congr 1; funext r; ring
  rw [e1, e2, h1, h2]

/-- The push-forward identity with a scale `V > 0`. -/
theorem push_scaled {φ : ℝ → ℝ} (hφ : Measurable φ) {B : ℝ} (hB : ∀ r, |φ r| ≤ B) {V : ℝ}
    (hV : 0 < V) :
    ∫ t in cube (k + 1), φ ((∏ i, t i ^ δ i) * V) * ∏ i, t i ^ α i =
      ∫ r, φ r * (V⁻¹ * dens k δ α (r / V)) := by
  have h := push_int δ α hδ (φ := fun r => φ (r * V)) (hφ.comp (measurable_id.mul_const V))
    (fun r => hB _)
  rw [h]
  have := Measure.integral_comp_mul_right (fun r => φ r * dens k δ α (r / V)) V
  simp only [mul_div_cancel_right₀ _ hV.ne'] at this
  rw [this, abs_of_pos (inv_pos.2 hV), smul_eq_mul, ← integral_const_mul]
  congr 1; funext r; ring

end SemialgMoments.MonoDens
