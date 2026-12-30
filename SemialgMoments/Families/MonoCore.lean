module

public import SemialgMoments.Families.MonoInt
public import SemialgMoments.Families.NilSum

/-!
# The exact-monomial core with parameters: single multi-indices

For a weight `Σ_α c_α(X) t^α` on `(0,1)^{k+1} × (0,1)^m` and the map `t^δ V(X)`, the contribution
of one multi-index `α` has the density `Fa α r = ∫_X c_α(X) V(X)⁻¹ dens_α(r / V(X)) dX`.
-/

@[expose] public section
noncomputable section

open Real Set MeasureTheory ENNReal

namespace SemialgMoments.MonoDens

/-- `Σ_α q^{|α|}` converges for `0 ≤ q < 1`. -/
theorem summable_qpow {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∀ n : ℕ, Summable fun α : Fin n → ℕ => q ^ ∑ i, α i
  | 0 => Summable.of_finite
  | n + 1 => by
    have h := (summable_geometric_of_lt_one hq0 hq1).mul_of_nonneg (summable_qpow hq0 hq1 n)
      (fun _ => pow_nonneg hq0 _) (fun _ => pow_nonneg hq0 _)
    rw [← (Fin.consEquiv fun _ : Fin (n + 1) => ℕ).summable_iff]
    refine h.congr fun p => ?_
    simp only [Function.comp_apply, Fin.consEquiv, Equiv.coe_fn_mk, Fin.sum_univ_succ,
      Fin.cons_zero, Fin.cons_succ, pow_add]

variable {k m : ℕ} (δ : Fin (k + 1) → ℕ) (V : (Fin m → ℝ) → ℝ)
  (c : (Fin (k + 1) → ℕ) → (Fin m → ℝ) → ℂ)

/-- The density contributed by the multi-index `α`. -/
def Fa (α : Fin (k + 1) → ℕ) (r : ℝ) : ℂ :=
  ∫ X in cube m, c α X * (((V X)⁻¹ * dens k δ α (r / V X) : ℝ) : ℂ)

variable {δ V c} (hδ : ∀ i, 0 < δ i)

include hδ in
theorem scaled_integrable (α : Fin (k + 1) → ℕ) {v : ℝ} (hv : 0 < v) :
    Integrable (fun r => v⁻¹ * dens k δ α (r / v)) ∧ ∫ r, v⁻¹ * dens k δ α (r / v) ≤ 1 := by
  refine ⟨((dens_integrable δ α hδ).comp_div hv.ne').const_mul _, ?_⟩
  rw [integral_const_mul, Measure.integral_comp_div, abs_of_pos hv, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hv.ne', one_mul]
  exact integral_dens_le δ α hδ

include hδ in
theorem measurable_scaled (hVm : Measurable V) (α : Fin (k + 1) → ℕ) :
    Measurable fun p : (Fin m → ℝ) × ℝ => (V p.1)⁻¹ * dens k δ α (p.2 / V p.1) :=
  (hVm.comp measurable_fst).inv.mul ((measurable_dens δ α hδ).comp
    (measurable_snd.div (hVm.comp measurable_fst)))

instance : IsFiniteMeasure (volume.restrict (cube m)) :=
  ⟨by rw [Measure.restrict_apply_univ, volume_cube]; exact ENNReal.one_lt_top⟩

variable {c0 : ℝ} (hc0 : 0 < c0) (hV : ∀ X ∈ cube m, c0 ≤ V X) {M q : ℝ}
  (hc : ∀ α, ∀ X ∈ cube m, ‖c α X‖ ≤ M * q ^ ∑ i, α i)

include hδ hc0 hV hc in
/-- Joint integrability of `φ(r) c_α(X) V⁻¹ dens(r/V)`. -/
theorem joint_integrable (hVm : Measurable V) (hcm : ∀ α, Measurable (c α))
    (α : Fin (k + 1) → ℕ) {φ : ℝ → ℝ} (hφ : Measurable φ) {B : ℝ} (hB : ∀ r, |φ r| ≤ B) :
    Integrable (fun p : (Fin m → ℝ) × ℝ => (φ p.2 : ℂ) * (c α p.1 *
      (((V p.1)⁻¹ * dens k δ α (p.2 / V p.1) : ℝ) : ℂ))) ((volume.restrict (cube m)).prod volume) ∧
    ∫ X in cube m, ∫ r, ‖(φ r : ℂ) * (c α X * (((V X)⁻¹ * dens k δ α (r / V X) : ℝ) : ℂ))‖ ≤
      B * (M * q ^ ∑ i, α i) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hmeas : Measurable (fun p : (Fin m → ℝ) × ℝ => (φ p.2 : ℂ) * (c α p.1 *
      (((V p.1)⁻¹ * dens k δ α (p.2 / V p.1) : ℝ) : ℂ))) :=
    (Complex.measurable_ofReal.comp (hφ.comp measurable_snd)).mul (((hcm α).comp measurable_fst).mul
      (Complex.measurable_ofReal.comp (measurable_scaled hδ hVm α)))
  have hnorm : ∀ X ∈ cube m, ∀ r, ‖(φ r : ℂ) * (c α X * (((V X)⁻¹ * dens k δ α (r / V X) : ℝ) : ℂ))‖
      ≤ B * (M * q ^ ∑ i, α i) * ((V X)⁻¹ * dens k δ α (r / V X)) := by
    intro X hX r
    have hv := hc0.trans_le (hV X hX)
    have hd : 0 ≤ (V X)⁻¹ * dens k δ α (r / V X) :=
      mul_nonneg (inv_nonneg.2 hv.le) (dens_nonneg δ α _)
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_of_nonneg hd]
    have := hc α X hX
    have h0 : 0 ≤ ‖c α X‖ := norm_nonneg _
    have := hB r
    nlinarith [abs_nonneg (φ r), mul_le_mul this (hc α X hX) h0 hB0]
  have hint : ∀ X ∈ cube m, Integrable fun r => (φ r : ℂ) * (c α X *
      (((V X)⁻¹ * dens k δ α (r / V X) : ℝ) : ℂ)) := by
    intro X hX
    have hv := hc0.trans_le (hV X hX)
    refine Integrable.mono' (((scaled_integrable hδ α hv).1).const_mul (B * (M * q ^ ∑ i, α i)))
      (hmeas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun r => hnorm X hX r)
  have hbd : ∀ X ∈ cube m, ∫ r, ‖(φ r : ℂ) * (c α X * (((V X)⁻¹ * dens k δ α (r / V X) : ℝ) : ℂ))‖
      ≤ B * (M * q ^ ∑ i, α i) := by
    intro X hX
    have hv := hc0.trans_le (hV X hX)
    have hK : 0 ≤ B * (M * q ^ ∑ i, α i) := (norm_nonneg _).trans ((hnorm X hX 0).trans
      (le_of_eq rfl)) |> fun _ => by
        have := (norm_nonneg (c α X)).trans (hc α X hX)
        exact mul_nonneg hB0 this
    calc _ ≤ ∫ r, B * (M * q ^ ∑ i, α i) * ((V X)⁻¹ * dens k δ α (r / V X)) :=
          integral_mono (hint X hX).norm (((scaled_integrable hδ α hv).1).const_mul _)
            (hnorm X hX)
      _ = B * (M * q ^ ∑ i, α i) * ∫ r, (V X)⁻¹ * dens k δ α (r / V X) := integral_const_mul _ _
      _ ≤ B * (M * q ^ ∑ i, α i) * 1 :=
          mul_le_mul_of_nonneg_left (scaled_integrable hδ α hv).2 hK
      _ = _ := mul_one _
  have hbd0 : 0 ≤ B * (M * q ^ ∑ i, α i) := by
    have := Set.mem_univ_pi.2 fun _ : Fin m => (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Ioo 0 1)
    exact mul_nonneg hB0 ((norm_nonneg _).trans (hc α _ this))
  constructor
  · rw [integrable_prod_iff hmeas.aestronglyMeasurable]
    refine ⟨(ae_restrict_iff' (measurableSet_cube m)).2 (Filter.Eventually.of_forall hint), ?_⟩
    refine Integrable.of_bound (C := B * (M * q ^ ∑ i, α i))
      (hmeas.norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable ?_
    refine (ae_restrict_iff' (measurableSet_cube m)).2 (Filter.Eventually.of_forall fun X hX => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact hbd X hX
  · calc _ ≤ ∫ _X in cube m, B * (M * q ^ ∑ i, α i) :=
          setIntegral_mono_on (Integrable.of_bound (C := B * (M * q ^ ∑ i, α i))
            (hmeas.norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
            ((ae_restrict_iff' (measurableSet_cube m)).2 (Filter.Eventually.of_forall fun X hX => by
              rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
              exact hbd X hX))) (integrableOn_const (by rw [volume_cube]; exact ENNReal.one_ne_top))
            (measurableSet_cube m) hbd
      _ = _ := by rw [setIntegral_const, measureReal_def, volume_cube]; simp

include hδ hc0 hV hc in
/-- **One multi-index**: the push-forward identity. -/
theorem single_identity (hVm : Measurable V) (hcm : ∀ α, Measurable (c α))
    (α : Fin (k + 1) → ℕ) {φ : ℝ → ℝ} (hφ : Measurable φ) {B : ℝ} (hB : ∀ r, |φ r| ≤ B) :
    ∫ X in cube m, ∫ t in cube (k + 1), (φ ((∏ i, t i ^ δ i) * V X) : ℂ) *
        (c α X * ∏ i, ((t i : ℂ) ^ α i)) = ∫ r, (φ r : ℂ) * Fa δ V c α r := by
  have hJ := joint_integrable hδ hc0 hV hc hVm hcm α hφ hB
  have inner : ∀ X ∈ cube m, ∫ t in cube (k + 1), (φ ((∏ i, t i ^ δ i) * V X) : ℂ) *
      (c α X * ∏ i, ((t i : ℂ) ^ α i)) = ∫ r, (φ r : ℂ) * (c α X *
        (((V X)⁻¹ * dens k δ α (r / V X) : ℝ) : ℂ)) := by
    intro X hX
    have hv := hc0.trans_le (hV X hX)
    have h1 : ∀ t : Fin (k + 1) → ℝ, (φ ((∏ i, t i ^ δ i) * V X) : ℂ) * (c α X * ∏ i, ((t i : ℂ) ^ α i)) =
        c α X * ((φ ((∏ i, t i ^ δ i) * V X) * ∏ i, t i ^ α i : ℝ) : ℂ) := fun t => by
      push_cast; ring
    simp_rw [h1]
    rw [integral_const_mul, integral_complex_ofReal, push_scaled δ α hδ hφ hB hv,
      ← integral_complex_ofReal,
      ← integral_const_mul]
    congr 1; funext r; push_cast; ring
  rw [setIntegral_congr_fun (measurableSet_cube m) inner, integral_integral_swap hJ.1]
  congr 1; funext r
  rw [integral_const_mul]
  rfl

include hδ hc0 hV hc in
theorem Fa_integrable (hVm : Measurable V) (hcm : ∀ α, Measurable (c α))
    (α : Fin (k + 1) → ℕ) :
    Integrable (Fa δ V c α) ∧ ∫ r, ‖Fa δ V c α r‖ ≤ M * q ^ ∑ i, α i := by
  have hJ := joint_integrable hδ hc0 hV hc hVm hcm α (φ := fun _ => 1) measurable_const
    (B := 1) (fun _ => by simp)
  simp only [Complex.ofReal_one, one_mul, one_mul] at hJ
  refine ⟨hJ.1.integral_prod_right, ?_⟩
  calc ∫ r, ‖Fa δ V c α r‖
      ≤ ∫ r, ∫ X in cube m, ‖c α X * (((V X)⁻¹ * dens k δ α (r / V X) : ℝ) : ℂ)‖ :=
        integral_mono hJ.1.integral_prod_right.norm hJ.1.norm.integral_prod_right
          fun r => norm_integral_le_integral_norm _
    _ = ∫ X in cube m, ∫ r, ‖c α X * (((V X)⁻¹ * dens k δ α (r / V X) : ℝ) : ℂ)‖ :=
        (integral_integral_swap hJ.1.norm).symm
    _ ≤ _ := hJ.2

end SemialgMoments.MonoDens
