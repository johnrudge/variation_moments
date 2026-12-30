module

public import SemialgMoments.Families.MonoSum

/-!
# The exact-monomial core with parameters

For `W(X,t) = Σ_α c_α(X) t^α` with `|c_α| ≤ M q^{|α|}`, `q < 1`, and `c₀ ≤ V ≤ C₀`, the
push-forward of `W dX dt` under `(X,t) ↦ t^δ V(X)` has a density `Fs = Σ_α Fa α` which has a
convergent Nilsson expansion at `0`, is continuous on `(0, c₀)` and is integrable.
-/

@[expose] public section
noncomputable section

open Real Set MeasureTheory Finset Filter Topology

namespace SemialgMoments.MonoDens

open LogMono SemialgMoments.ArithVar

/-- A series of integrable functions with summable `L¹` norms has an integrable sum. -/
theorem integrable_tsum_of_le {ι α : Type*} [Countable ι] [MeasurableSpace α] {μ : Measure α}
    {f : ι → α → ℂ} (hf : ∀ i, Integrable (f i) μ) {w : ι → ℝ} (hw : Summable w)
    (hfw : ∀ i, ∫ x, ‖f i x‖ ∂μ ≤ w i) :
    Integrable (fun x => ∑' i, f i x) μ ∧ ∫⁻ x, ∑' i, ‖f i x‖ₑ ∂μ ≠ ⊤ := by
  have hS : ∑' i, ∫⁻ x, ‖f i x‖ₑ ∂μ ≠ ⊤ := by
    have h1 : ∀ i, ∫⁻ x, ‖f i x‖ₑ ∂μ = ENNReal.ofReal (∫ x, ‖f i x‖ ∂μ) := fun i =>
      (ofReal_integral_norm_eq_lintegral_enorm (hf i)).symm
    simp_rw [h1]
    have hn : ∀ i, 0 ≤ ∫ x, ‖f i x‖ ∂μ := fun i => integral_nonneg fun _ => norm_nonneg _
    have hs : Summable fun i => ∫ x, ‖f i x‖ ∂μ := Summable.of_nonneg_of_le hn hfw hw
    rw [← ENNReal.ofReal_tsum_of_nonneg hn hs]
    exact ENNReal.ofReal_ne_top
  have hL : ∫⁻ x, ∑' i, ‖f i x‖ₑ ∂μ ≠ ⊤ := by
    rwa [lintegral_tsum fun i => (hf i).aestronglyMeasurable.enorm]
  refine ⟨⟨?_, ?_⟩, hL⟩
  · have hae : ∀ᵐ x ∂μ, ∑' i, ‖f i x‖ₑ < ⊤ :=
      ae_lt_top' (AEMeasurable.ennreal_tsum fun i => (hf i).aestronglyMeasurable.enorm) hL
    refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset ι))
      (f := fun s x => ∑ i ∈ s, f i x)
      (fun s => Finset.aestronglyMeasurable_fun_sum _ fun i _ => (hf i).aestronglyMeasurable) ?_
    filter_upwards [hae] with x hx
    exact (Summable.of_norm (tsum_enorm_ne_top_iff_summable_norm.1 hx.ne)).hasSum
  · rw [hasFiniteIntegral_iff_enorm]
    exact lt_of_le_of_lt (lintegral_mono fun x => enorm_tsum_le_tsum_enorm) (lt_top_iff_ne_top.2 hL)

theorem setInt_norm_le {n : ℕ} {f : (Fin n → ℝ) → ℂ} {C : ℝ} (hC : ∀ x ∈ cube n, ‖f x‖ ≤ C) :
    ∫ x in cube n, ‖f x‖ ≤ C := by
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := cube n) (f := fun x => ‖f x‖)
    (C := C) (by rw [volume_cube]; exact ENNReal.one_lt_top)
    (fun x hx => by rw [norm_norm]; exact hC x hx)
  rw [measureReal_def, volume_cube, ENNReal.toReal_one, mul_one] at this
  exact (Real.le_norm_self _).trans this

theorem norm_setInt_le {n : ℕ} {f : (Fin n → ℝ) → ℂ} {C : ℝ} (hC : ∀ x ∈ cube n, ‖f x‖ ≤ C) :
    ‖∫ x in cube n, f x‖ ≤ C := by
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := cube n) (f := f)
    (C := C) (by rw [volume_cube]; exact ENNReal.one_lt_top) hC
  rwa [measureReal_def, volume_cube, ENNReal.toReal_one, mul_one] at this

theorem intOn_of_bound {n : ℕ} {f : (Fin n → ℝ) → ℂ}
    (hf : AEStronglyMeasurable f (volume.restrict (cube n))) {C : ℝ}
    (hC : ∀ x ∈ cube n, ‖f x‖ ≤ C) : IntegrableOn f (cube n) :=
  Integrable.of_bound hf C ((ae_restrict_iff' (measurableSet_cube n)).2 (Eventually.of_forall hC))

theorem norm_monom_le {k : ℕ} {t : Fin (k + 1) → ℝ} (ht : t ∈ cube (k + 1))
    (α : Fin (k + 1) → ℕ) : ‖∏ i, ((t i : ℂ) ^ α i)‖ ≤ 1 := by
  have h : (∏ i, ((t i : ℂ) ^ α i)) = ((∏ i, t i ^ α i : ℝ) : ℂ) := by push_cast; rfl
  rw [h, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (prod_pow_mem (fun _ => α 0 + 1) (fun _ => Nat.succ_pos _) ht α).1]
  exact (prod_pow_mem (fun _ => α 0 + 1) (fun _ => Nat.succ_pos _) ht α).2

variable {k m : ℕ} {δ : Fin (k + 1) → ℕ} {V : (Fin m → ℝ) → ℝ}
  {c : (Fin (k + 1) → ℕ) → (Fin m → ℝ) → ℂ}

/-- The total density. -/
def Fs (δ : Fin (k + 1) → ℕ) (V : (Fin m → ℝ) → ℝ) (c : (Fin (k + 1) → ℕ) → (Fin m → ℝ) → ℂ)
    (r : ℝ) : ℂ :=
  ∑' α, Fa δ V c α r

/-- **The exact-monomial core.** -/
theorem em_core (hδ : ∀ i, 0 < δ i) {c0 C0 M q : ℝ} (hc0 : 0 < c0)
    (hV : ∀ X ∈ cube m, c0 ≤ V X) (hVC : ∀ X ∈ cube m, V X ≤ C0) (hVm : Measurable V)
    (hcm : ∀ α, Measurable (c α)) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hc : ∀ α, ∀ X ∈ cube m, ‖c α X‖ ≤ M * q ^ ∑ i, α i) :
    NilGerm (Fs δ V c) ∧ ContinuousOn (Fs δ V c) (Ioo 0 c0) ∧ Integrable (Fs δ V c) ∧
    ∀ φ : ℝ → ℝ, Measurable φ → ∀ B : ℝ, (∀ r, |φ r| ≤ B) →
      ∫ X in cube m, ∫ t in cube (k + 1), (φ ((∏ i, t i ^ δ i) * V X) : ℂ) *
        ∑' α, c α X * ∏ i, ((t i : ℂ) ^ α i) = ∫ r, (φ r : ℂ) * Fs δ V c r := by
  have hX : (fun _ : Fin m => (1 / 2 : ℝ)) ∈ cube m :=
    Set.mem_univ_pi.2 fun _ => ⟨by norm_num, by norm_num⟩
  have hM : 0 ≤ M := by
    have := (norm_nonneg _).trans (hc 0 _ hX)
    simpa using this
  set Kc : ℝ := (∏ i, (δ i : ℝ))⁻¹ * 2 ^ k * (1 + |Real.log c0| + |Real.log C0|) ^ k *
    BB k (∏ i, (δ i : ℝ))
  have hKc : 0 ≤ Kc := mul_nonneg (by positivity) (BB_nonneg (one_le_prod δ hδ) k)
  have hw0 : Summable fun α : Fin (k + 1) → ℕ => M * q ^ (∑ i, α i) :=
    (summable_qpow hq0 hq1 (k + 1)).mul_left M
  have hw : Summable fun α : Fin (k + 1) → ℕ => M * q ^ (∑ i, α i) * Kc := hw0.mul_right Kc
  have hb := bb_le hc0 hV hVC hVm hcm hδ hc hM hq0
  have hEpos : 0 < En δ := Finset.prod_pos fun i _ => hδ i
  have hρ : 0 < c0 ^ ((1 : ℝ) / (En δ : ℝ)) := Real.rpow_pos_of_pos hc0 _
  have hexp : ∀ r ∈ Ioo 0 c0, Fs δ V c r = ∑' α, ∑ i ∈ range (k + 1),
      ((Real.log r : ℝ) : ℂ) ^ i * ((r ^ ((((-(En δ : ℤ)) : ℤ) : ℝ) / (En δ : ℝ)) : ℝ) : ℂ) *
        npoly (Sb δ) (bb δ V c) α i ((r ^ ((1 : ℝ) / (En δ : ℝ)) : ℝ) : ℂ) := fun r hr =>
    tsum_congr fun α => Fa_expansion hc0 hV hVC hVm hcm hδ (hc α) hr.1 hr.2
  have hFi := fun α => Fa_integrable hδ hc0 hV hc hVm hcm α
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), Fs δ V c r = ∑' α, ∑ i ∈ range (k + 1),
      ((Real.log r : ℝ) : ℂ) ^ i * ((r ^ ((((-(En δ : ℤ)) : ℤ) : ℝ) / (En δ : ℝ)) : ℝ) : ℂ) *
        npoly (Sb δ) (bb δ V c) α i ((r ^ ((1 : ℝ) / (En δ : ℝ)) : ℝ) : ℂ) := by
    filter_upwards [Ioo_mem_nhdsGT hc0] with r hr
    exact hexp r hr
  refine ⟨⟨En δ, -(En δ : ℤ), k, gsum (Sb δ) (bb δ V c),
    convExp_tsum hw hρ hb hEpos _ k hev⟩, ?_, ?_, ?_⟩
  · -- continuity
    have hcont : ContinuousOn (nsum (Sb δ) (bb δ V c) (En δ) (-(En δ : ℤ)) k) (Ioo 0 c0) := by
      unfold nsum
      refine continuousOn_finsetSum _ fun j _ => ?_
      have h1 : ContinuousOn (fun r : ℝ => ((Real.log r : ℝ) : ℂ)) (Ioo 0 c0) :=
        Complex.continuous_ofReal.comp_continuousOn
          (Real.continuousOn_log.mono fun r hr => hr.1.ne')
      have h2 : ∀ p : ℝ, ContinuousOn (fun r : ℝ => ((r ^ p : ℝ) : ℂ)) (Ioo 0 c0) := fun p =>
        Complex.continuous_ofReal.comp_continuousOn fun r hr =>
          (Real.continuousAt_rpow_const r p (Or.inl hr.1.ne')).continuousWithinAt
      have h3 : ContinuousOn (fun r : ℝ =>
          gsum (Sb δ) (bb δ V c) j ((r ^ ((1 : ℝ) / (En δ : ℝ)) : ℝ) : ℂ)) (Ioo 0 c0) :=
        (gsum_differentiableOn hw hb j).continuousOn.comp (h2 _) fun r hr => by
          rw [Metric.mem_ball, dist_zero_right, Complex.norm_real,
            Real.norm_of_nonneg (Real.rpow_nonneg hr.1.le _)]
          exact Real.rpow_lt_rpow hr.1.le hr.2 (by have := En_pos hδ; positivity)
      exact ((h1.pow j).mul (h2 _)).mul h3
    refine hcont.congr fun r hr => ?_
    rw [hexp r hr, tsum_eq_nsum hw hb _ _ _ hr.1
      (Real.rpow_le_rpow hr.1.le hr.2.le (by have := En_pos hδ; positivity))]
  · exact (integrable_tsum_of_le (fun α => (hFi α).1) hw0 (fun α => (hFi α).2)).1
  · intro φ hφ B hB
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
    have hMq : ∀ α : Fin (k + 1) → ℕ, 0 ≤ M * q ^ (∑ i, α i) := fun α =>
      mul_nonneg hM (pow_nonneg hq0 _)
    have hmono : ∀ α : Fin (k + 1) → ℕ,
        Measurable fun t : Fin (k + 1) → ℝ => ∏ i, ((t i : ℂ) ^ α i) := fun α =>
      Finset.measurable_prod _ fun i _ =>
        (Complex.measurable_ofReal.comp (measurable_pi_apply i)).pow_const _
    have hφm : Measurable fun p : (Fin m → ℝ) × (Fin (k + 1) → ℝ) =>
        ((φ ((∏ i, p.2 i ^ δ i) * V p.1) : ℝ) : ℂ) :=
      Complex.measurable_ofReal.comp (hφ.comp
        (((measurable_mono δ hδ).comp measurable_snd).mul (hVm.comp measurable_fst)))
    have hHm : ∀ α : Fin (k + 1) → ℕ, Measurable fun p : (Fin m → ℝ) × (Fin (k + 1) → ℝ) =>
        ((φ ((∏ i, p.2 i ^ δ i) * V p.1) : ℝ) : ℂ) * (c α p.1 * ∏ i, ((p.2 i : ℂ) ^ α i)) :=
      fun α => hφm.mul (((hcm α).comp measurable_fst).mul ((hmono α).comp measurable_snd))
    have hHb : ∀ α : Fin (k + 1) → ℕ, ∀ X ∈ cube m, ∀ t ∈ cube (k + 1),
        ‖((φ ((∏ i, t i ^ δ i) * V X) : ℝ) : ℂ) * (c α X * ∏ i, ((t i : ℂ) ^ α i))‖ ≤
          B * (M * q ^ (∑ i, α i)) := by
      intro α X hX t ht
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h1 := norm_monom_le ht α
      have h2 := hc α X hX
      calc |φ ((∏ i, t i ^ δ i) * V X)| * (‖c α X‖ * ‖∏ i, ((t i : ℂ) ^ α i)‖)
          ≤ B * ((M * q ^ (∑ i, α i)) * 1) := by
            gcongr
            · exact hB _
      _ = _ := by ring
    -- the inner integrals
    set G : (Fin (k + 1) → ℕ) → (Fin m → ℝ) → ℂ := fun α X => ∫ t in cube (k + 1),
      ((φ ((∏ i, t i ^ δ i) * V X) : ℝ) : ℂ) * (c α X * ∏ i, ((t i : ℂ) ^ α i))
    have hA : ∀ X ∈ cube m, ∫ t in cube (k + 1), (φ ((∏ i, t i ^ δ i) * V X) : ℂ) *
        ∑' α, c α X * ∏ i, ((t i : ℂ) ^ α i) = ∑' α, G α X := by
      intro X hX
      have h : ∀ t : Fin (k + 1) → ℝ, (φ ((∏ i, t i ^ δ i) * V X) : ℂ) *
          ∑' α, c α X * ∏ i, ((t i : ℂ) ^ α i) = ∑' α, (φ ((∏ i, t i ^ δ i) * V X) : ℂ) *
            (c α X * ∏ i, ((t i : ℂ) ^ α i)) := fun t => tsum_mul_left.symm
      simp_rw [h]
      refine (integral_tsum_of_summable_integral_norm (fun α => ?_) ?_).symm
      · exact intOn_of_bound ((hHm α).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
          (hHb α X hX)
      · exact Summable.of_nonneg_of_le (fun α => integral_nonneg fun _ => norm_nonneg _)
          (fun α => setInt_norm_le (hHb α X hX)) (hw0.mul_left B)
    have hGb : ∀ α, ∀ X ∈ cube m, ‖G α X‖ ≤ B * (M * q ^ (∑ i, α i)) := fun α X hX =>
      norm_setInt_le (hHb α X hX)
    have hGi : ∀ α, IntegrableOn (G α) (cube m) := fun α =>
      intOn_of_bound ((hHm α).stronglyMeasurable.integral_prod_right'
        (ν := volume.restrict (cube (k + 1)))).aestronglyMeasurable (hGb α)
    rw [setIntegral_congr_fun (measurableSet_cube m) hA,
      ← integral_tsum_of_summable_integral_norm hGi
        (Summable.of_nonneg_of_le (fun α => integral_nonneg fun _ => norm_nonneg _)
          (fun α => setInt_norm_le (hGb α)) (hw0.mul_left B))]
    have hC : ∀ α, ∫ X in cube m, G α X = ∫ r, (φ r : ℂ) * Fa δ V c α r := fun α =>
      single_identity hδ hc0 hV hc hVm hcm α hφ hB
    simp_rw [hC]
    have hφFi : ∀ α, Integrable fun r => (φ r : ℂ) * Fa δ V c α r := fun α =>
      (hFi α).1.bdd_mul (Complex.measurable_ofReal.comp hφ).aestronglyMeasurable
        (Eventually.of_forall fun r => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hB r)
    have hφFb : ∀ α, ∫ r, ‖(φ r : ℂ) * Fa δ V c α r‖ ≤ B * (M * q ^ (∑ i, α i)) := by
      intro α
      calc ∫ r, ‖(φ r : ℂ) * Fa δ V c α r‖ ≤ ∫ r, B * ‖Fa δ V c α r‖ :=
            integral_mono (hφFi α).norm ((hFi α).1.norm.const_mul B) fun r => by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_right (hB r) (norm_nonneg _)
        _ = B * ∫ r, ‖Fa δ V c α r‖ := integral_const_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left (hFi α).2 hB0
    rw [integral_tsum_of_summable_integral_norm hφFi
      (Summable.of_nonneg_of_le (fun α => integral_nonneg fun _ => norm_nonneg _) hφFb
        (hw0.mul_left B))]
    congr 1; funext r
    rw [Fs, tsum_mul_left]

end SemialgMoments.MonoDens

