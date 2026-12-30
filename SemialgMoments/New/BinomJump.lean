module

public import SemialgMoments.New.BinomCont
public import SemialgMoments.Weyl

/-!
# The current of the jump across the positive axis, near `0`

If the moments of a nice pair are `C ∫ f₀^m dμ` with `f₀` real and bounded and `μ` finite, then near
`0` the measure `C (f₀)_* μ` on the positive axis is given by a semialgebraic current `(A, B)`:
`∫_{Im A > 0} ∂̄X(A) B = -C ∫ X(f₀) dμ` for `X ∈ C¹_c` supported in a cone around the positive axis
(`two_sided`). The unknown pair does not enter.
-/

open MeasureTheory Metric Set Filter Topology Problem26 Problem26.LayerA Problem26.Thimble
open OAI.NumberTheory.Transcendence

@[expose] public section
noncomputable section

namespace SemialgMoments

/-- `∫ ∂̄X · e = 0` for `e` holomorphic near the support of the test function `X`. -/
theorem integral_dbar_mul_holo {V : Set ℂ} (hV : IsOpen V) {e : ℂ → ℂ} (he : DifferentiableOn ℂ e V)
    {X : ℂ → ℂ} (hX : IsTestFn V X) : ∫ s, dbar X s * e s = 0 := by
  obtain ⟨h1, h2, h3⟩ := hX
  have hsupp : tsupport (fun s => X s * (s * e s)) ⊆ tsupport X := tsupport_mul_subset_left
  have hea : ∀ s ∈ V, ContDiffAt ℝ (⊤ : ℕ∞) (fun s => s * e s) s := fun s hs =>
    (contDiffAt_id.mul ((he.analyticOnNhd hV s hs).contDiffAt)).restrict_scalars ℝ
  have hY : ContDiff ℝ (⊤ : ℕ∞) (fun s => X s * (s * e s)) := by
    rw [contDiff_iff_contDiffAt]
    intro s
    by_cases hs : s ∈ tsupport X
    · exact h1.contDiffAt.mul (hea s (h3 hs))
    · have : (fun s => X s * (s * e s)) =ᶠ[𝓝 s] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport X).isOpen_compl.mem_nhds hs] with z hz
        rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq this
  have hYc : HasCompactSupport (fun s => X s * (s * e s)) := h2.mul_right
  have h4 := integral_dbar_mul_inv_sub _ hY hYc 0
  simp only [zero_mul, mul_zero, sub_zero] at h4
  rw [← h4]
  refine integral_congr_ae ?_
  have h0 : ∀ᵐ s : ℂ, s ≠ 0 := by simp [ae_iff]
  filter_upwards [h0] with s hs0
  by_cases hs : s ∈ tsupport X
  · have hd : DifferentiableAt ℂ (fun s => s * e s) s :=
      differentiableAt_id.mul ((he s (h3 hs)).differentiableAt (hV.mem_nhds (h3 hs)))
    have hz : dbar (fun s => s * e s) s = 0 := by
      have := hd.hasFDerivAt.restrictScalars ℝ
      rw [dbar, this.fderiv]
      have h5 : (fderiv ℂ (fun s => s * e s) s) Complex.I =
          Complex.I * (fderiv ℂ (fun s => s * e s) s) 1 := by
        rw [← smul_eq_mul, ← map_smul]; simp
      simp only [ContinuousLinearMap.coe_restrictScalars']
      rw [h5, ← mul_assoc, Complex.I_mul_I]; ring
    rw [dbar_mul (h1.differentiable (by simp) s) (hd.restrictScalars ℝ), hz]
    field_simp
    ring
  · rw [dbar_eq_zero_of_notMem hs, dbar_eq_zero_of_notMem fun h => hs (hsupp h)]
    simp

section

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {f₀ : α → ℝ} {B₀ : ℝ}

theorem differentiableAt_Phi_real (hf : Measurable f₀) (C : ℂ) {s₀ : ℂ} (hs : s₀.im ≠ 0) :
    DifferentiableAt ℂ (Phi μ (fun x => (f₀ x : ℂ)) fun _ => C) s₀ := by
  set d := |s₀.im| / 2 with hd
  have hd0 : 0 < d := by have := abs_pos.2 hs; positivity
  have hfc : Measurable fun x => (f₀ x : ℂ) := Complex.measurable_ofReal.comp hf
  have hb : ∀ s ∈ ball s₀ d, ∀ x, d ≤ ‖s - f₀ x‖ := by
    intro s hs x
    have h1 := Complex.abs_im_le_norm (s - f₀ x)
    have h2 := Complex.abs_im_le_norm (s₀ - s)
    rw [mem_ball, dist_comm, dist_eq_norm] at hs
    simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at h1 h2
    have := abs_sub_abs_le_abs_sub s₀.im s.im
    linarith
  have hi : ∀ s ∈ ball s₀ d, Integrable (fun x => (s - f₀ x)⁻¹ * C) μ := fun s hs => by
    refine Integrable.mono' (integrable_const (d⁻¹ * ‖C‖))
      ((hfc.const_sub s).inv.mul_const C).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [norm_mul, norm_inv]; gcongr; exact hb s hs x
  have := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (𝕜 := ℂ)
      (F := fun s x => (s - f₀ x)⁻¹ * C)
      (F' := fun s x => -((s - f₀ x) ^ 2)⁻¹ * C) (x₀ := s₀)
      (bound := fun x => (d ^ 2)⁻¹ * ‖C‖) (s := ball s₀ d) (ball_mem_nhds _ hd0)
      (Eventually.of_forall fun s => ((hfc.const_sub s).inv.mul_const C).aestronglyMeasurable)
      (hi s₀ (mem_ball_self hd0))
      ((((hfc.const_sub s₀).pow_const 2).inv.neg).mul_const C).aestronglyMeasurable ?_
      (integrable_const _) ?_).2
  · exact this.differentiableAt
  · refine ae_of_all _ fun x s hs => ?_
    rw [norm_mul, norm_neg, norm_inv, norm_pow]
    gcongr
    exact hb s hs x
  · refine ae_of_all _ fun x s hs => ?_
    have hne : s - f₀ x ≠ 0 := by
      have := hb s hs x
      intro h; rw [h, norm_zero] at this; linarith
    have h1 : HasDerivAt (fun s => s - (f₀ x : ℂ)) 1 s := (hasDerivAt_id s).sub_const _
    refine ((h1.inv hne).mul_const C).congr_deriv ?_
    simp [div_eq_mul_inv]

variable {N : ℕ} {f g : (Fin N → ℝ) → ℂ} {R : ℝ}

theorem two_sided (hn : Nice f g R) (hf₀ : Measurable f₀) (hb₀ : ∀ x, |f₀ x| ≤ B₀) (C : ℂ)
    (hmom : ∀ m, mom f g m = C * ∫ x, (f₀ x : ℂ) ^ m ∂μ) :
    ∃ b ρ : ℝ, 0 < b ∧ b < 1 ∧ 0 < ρ ∧ ρ ≤ 1 ∧
      ∃ (M : ℕ) (A B : (Fin M → ℝ) → ℂ), Geo.SA ∅ A ∧ Geo.SA ∅ B ∧
      (∀ K, IsCompact K → K ⊆ Sig b ρ → IntegrableOn B (A ⁻¹' K)) ∧
      ∀ X : ℂ → ℂ, ContDiff ℝ 1 X → HasCompactSupport X → tsupport X ⊆ Sig b ρ →
        ∫ u in A ⁻¹' {s | 0 < s.im}, dbar X (A u) * B u = -C * ∫ x, X (f₀ x) ∂μ := by
  have hfc : Measurable fun x => (f₀ x : ℂ) := Complex.measurable_ofReal.comp hf₀
  have hbc : ∀ x, ‖(f₀ x : ℂ)‖ ≤ B₀ := fun x => by rw [Complex.norm_real]; exact hb₀ x
  set H := Phi μ (fun x => (f₀ x : ℂ)) fun _ => C with hH
  have hHd : ∀ s : ℂ, s.im ≠ 0 → DifferentiableAt ℂ H s := fun s hs =>
    differentiableAt_Phi_real hf₀ C hs
  have hfar : ∀ s, max R B₀ < ‖s‖ → Phi volume f g s = H s := by
    intro s hs
    have h1 := hasSum_Phi hn.meas_f hn.bd hn.int_g ((le_max_left _ _).trans_lt hs)
    have h2 := hasSum_Phi hfc hbc (integrable_const (μ := μ) C) ((le_max_right _ _).trans_lt hs)
    refine h1.unique (h2.congr_fun fun m => ?_)
    have := hmom m
    simp only [mom] at this
    rw [this, integral_mul_const]; ring
  obtain ⟨E, R', hRR, hE, hEQ, hR'0, hth⟩ := thimbleThm N f g R hn
  obtain ⟨q, k, hq0, hk, hqT, hmiss⟩ := exists_bend hE
    (max (max (max R (max R B₀)) 0) R' + 1)
  have hq0' : (0 : ℝ) < q := by exact_mod_cast hq0
  have hIQ : Complex.I ∈ KZ.Qbar := mem_algebraicClosure_iff.mpr
    (.of_pow (n := 2) (by decide) (by rw [Complex.I_sq]; exact isAlgebraic_one.neg))
  have hk0 := ang_pos k
  set a := Real.cos (ang k) with ha
  set b := Real.cos (ang (k + 1)) with hb
  have ha0 : 0 < a := cos_ang_pos hk
  have hab : a < b := cos_ang_lt_succ hk
  set ρ := min 1 ((b - a) / (a * q)) with hρ
  have hρ0 : 0 < ρ := lt_min one_pos (div_pos (by linarith) (by positivity))
  have hbρ : a * (1 + q * ρ) ≤ b := by
    have h1 : ρ ≤ (b - a) / (a * q) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hside : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∃ (M : ℕ) (F G : (Fin M → ℝ) → ℂ) (e : ℂ → ℂ),
      Geo.SA ∅ F ∧ Geo.SA ∅ G ∧
      (∀ K, IsCompact K → K ⊆ Sig b ρ → IntegrableOn G (F ⁻¹' K)) ∧
      DifferentiableOn ℂ e (Sig b ρ) ∧
      (∀ φ : ℂ → ℂ, Continuous φ → HasCompactSupport φ → tsupport φ ⊆ Sig b ρ →
        (∫ s, φ s * Phi volume f g s) + (Real.pi : ℂ) * ∫ u, φ (F u) * G u = ∫ s, φ s * e s) ∧
      ∀ s ∈ Sig b ρ, σ * q * s.im < 0 → e s = H s := by
    intro σ hσ
    have hσa : |σ * q| = q := by
      rcases hσ with rfl | rfl <;> simp [abs_of_pos hq0']
    have hσ0 : σ * q ≠ 0 := by rw [← abs_pos, hσa]; exact hq0'
    refine side_cont hn hHd hfar hσ0 ?_ hk ?_ hρ0 (by rw [hσa]; exact hbρ)
    · rw [hσa]
      exact le_trans (mul_le_mul_of_nonneg_left (add_le_add_left (le_max_left _ _) 1) hq0'.le) hqT
    · refine hth 0 1 _ (zero_mem KZ.Qbar) (one_mem KZ.Qbar) one_ne_zero ?_ ?_ _ _
        (goodAngles_ang hk) (hmiss σ hσ)
      · refine mul_mem hIQ ?_
        rcases hσ with rfl | rfl
        · simp
        · simp
      · rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, hσa, norm_one,
          one_mul, norm_zero, add_zero]
        refine le_trans ?_ hqT
        gcongr; exact le_max_right _ _
  obtain ⟨M₁, F₁, G₁, eL, hF₁, hG₁, hloc₁, heL, hid₁, hL⟩ := hside 1 (Or.inl rfl)
  obtain ⟨M₂, F₂, G₂, eU, hF₂, hG₂, hloc₂, heU, hid₂, hU⟩ := hside (-1) (Or.inr rfl)
  have hSo : IsOpen (Sig b ρ) := isOpen_Sig b ρ
  have hb0 : 0 < b := ha0.trans hab
  -- the combined current
  have hG₁n : Geo.SA ∅ (fun u => -G₁ u) := by sadef
  obtain ⟨M, A, B, hA, hB, hAB⟩ := sum_two hF₂ hG₂ hF₁ hG₁n
  have hloc : ∀ K, IsCompact K → K ⊆ Sig b ρ → IntegrableOn B (A ⁻¹' K) := by
    intro K hK hKS
    have hind : ∀ {n : ℕ} (T k : (Fin n → ℝ) → ℂ), (fun x => K.indicator (fun _ => (1 : ℂ)) (T x) * k x) =
        (T ⁻¹' K).indicator k := by
      intro n T k
      ext x
      by_cases hx : T x ∈ K
      · rw [indicator_of_mem hx, indicator_of_mem (show x ∈ T ⁻¹' K from hx), one_mul]
      · rw [indicator_of_notMem hx, indicator_of_notMem (show x ∉ T ⁻¹' K from hx), zero_mul]
    have hm := hK.isClosed.measurableSet
    have h1 := (hAB (K.indicator fun _ => 1) (by
      rw [hind, integrable_indicator_iff (measurable_of_sa hF₂ hm)]
      exact hloc₂ _ hK hKS) (by
      rw [hind, integrable_indicator_iff (measurable_of_sa hF₁ hm)]
      exact (hloc₁ _ hK hKS).neg)).1
    rwa [hind, integrable_indicator_iff (measurable_of_sa hA hm)] at h1
  let J : ℂ → ℂ := fun s => eU s - eL s
  have hJc : ContinuousOn J (Sig b ρ) := heU.continuousOn.sub heL.continuousOn
  have hint : ∀ {φ e : ℂ → ℂ}, Continuous φ → HasCompactSupport φ → tsupport φ ⊆ Sig b ρ →
      ContinuousOn e (Sig b ρ) → Integrable fun s => φ s * e s := by
    intro φ e h1 h2 h3 he
    have h5 : IntegrableOn (fun s => φ s * e s) (tsupport φ) :=
      (h1.continuousOn.mul (he.mono h3)).integrableOn_compact h2.isCompact
    refine (integrableOn_iff_integrable_of_support_subset fun s hs => ?_).1 h5
    exact subset_tsupport φ fun h0 => hs (by simp only [h0, zero_mul])
  have hid : ∀ φ : ℂ → ℂ, Continuous φ → HasCompactSupport φ → tsupport φ ⊆ Sig b ρ →
      (Real.pi : ℂ) * ∫ u, φ (A u) * B u = ∫ s, φ s * J s := by
    intro φ h1 h2 h3
    have i2 := integrable_test hF₂ hG₂ hloc₂ h1 h2 h3
    have i1 : Integrable fun u => φ (F₁ u) * -G₁ u := by
      simpa using (integrable_test hF₁ hG₁ hloc₁ h1 h2 h3).neg
    have h4 : ∫ u, φ (F₁ u) * -G₁ u = -∫ u, φ (F₁ u) * G₁ u := by
      rw [← integral_neg]; simp
    have h5 : ∫ s, φ s * J s = (∫ s, φ s * eU s) - ∫ s, φ s * eL s := by
      rw [← integral_sub (hint h1 h2 h3 heU.continuousOn) (hint h1 h2 h3 heL.continuousOn)]
      exact integral_congr_ae (ae_of_all _ fun s => by simp only [J]; ring)
    rw [(hAB φ i2 i1).2, h4, h5, ← hid₂ φ h1 h2 h3, ← hid₁ φ h1 h2 h3]; ring
  set U : Set ℂ := {s | 0 < s.im} with hUdef
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  -- smooth test functions
  have smooth : ∀ X, IsTestFn (Sig b ρ) X →
      ∫ s in U, dbar X s * J s = -(Real.pi : ℂ) * (C * ∫ x, X (f₀ x) ∂μ) := by
    intro X hX
    have h1 := integral_dbar_mul_Phi hfc hbc (integrable_const (μ := μ) C) hX.1 hX.2.1
    have h2 := integral_dbar_mul_holo hSo heL hX
    rw [integral_mul_const] at h1
    have hdc := continuous_dbar hX.1
    have hds := hasCompactSupport_dbar hX.2.1
    have hdt := (tsupport_dbar_subset X).trans hX.2.2
    have i1 : Integrable fun s => dbar X s * H s := by
      obtain ⟨C', hC'⟩ := hdc.bounded_above_of_compact_support hds
      have h5 : IntegrableOn (fun s => dbar X s * H s) (tsupport (dbar X)) :=
        (integrableOn_Phi hfc hbc (integrable_const (μ := μ) C) hds.isCompact).bdd_mul
          hdc.aestronglyMeasurable (ae_of_all _ hC')
      refine (integrableOn_iff_integrable_of_support_subset fun s hs => ?_).1 h5
      exact subset_tsupport _ fun h0 => hs (by simp only [h0, zero_mul])
    have i2 := hint hdc hds hdt heL.continuousOn
    rw [mul_comm C, ← h1, ← sub_zero (∫ s, dbar X s * H s), ← h2, ← integral_sub i1 i2,
      ← integral_indicator hUo.measurableSet]
    refine integral_congr_ae ?_
    have hnull : ∀ᵐ s : ℂ, s.im ≠ 0 := by
      have h6 : (volume : Measure ℂ) {s | s.im = 0} = 0 := by
        have := Measure.addHaar_submodule (volume : Measure ℂ) (LinearMap.ker Complex.imLm)
          (fun h => by
            have h7 : Complex.I ∈ LinearMap.ker Complex.imLm := h ▸ Submodule.mem_top
            simp at h7)
        convert this using 2
        ext s; simp
      rw [ae_iff]; simpa using h6
    filter_upwards [hnull] with s hs
    by_cases hsS : s ∈ Sig b ρ
    · rcases lt_or_gt_of_ne hs with h | h
      · rw [indicator_of_notMem (show s ∉ U from fun h' => absurd h (not_lt.2 (le_of_lt h'))),
          hL s hsS (by rw [one_mul]; exact mul_neg_of_pos_of_neg hq0' h), sub_self]
      · rw [indicator_of_mem (show s ∈ U from h), ← hU s hsS (by nlinarith)]
        simp only [J]; ring
    · have h0 : dbar X s = 0 := image_eq_zero_of_notMem_tsupport fun h => hsS (hdt h)
      simp [indicator, h0]
  refine ⟨b, ρ, hb0, cos_ang_lt_one _, hρ0, min_le_left _ _, M, A, B, hA, hB, hloc,
    fun X hX hXc hXt => ?_⟩
  have hdc := continuous_dbar_c1 hX
  have hds := hasCompactSupport_dbar hXc
  have hdt := (tsupport_dbar_subset X).trans hXt
  -- `C¹` test functions
  have c1 : ∫ s in U, dbar X s * J s = -(Real.pi : ℂ) * (C * ∫ x, X (f₀ x) ∂μ) := by
    obtain ⟨K, Y, C', hK, hKS, hY, hYb, hYl⟩ := c1_approx hX hXc hSo hXt
    have hC' : 0 ≤ C' := (norm_nonneg _).trans (hYb 0 0).1
    have l1 : Tendsto (fun j => ∫ s in U, dbar (Y j) s * J s) atTop (𝓝 (∫ s in U, dbar X s * J s)) := by
      refine tendsto_integral_of_dominated_convergence (K.indicator fun s => C' * ‖J s‖) (fun j => ?_)
        ?_ (fun j => ae_of_all _ fun s => ?_) (ae_of_all _ fun s => ((hYl s).2).mul_const _)
      · exact (hint (continuous_dbar (hY j).1.1) (hasCompactSupport_dbar (hY j).1.2.1)
          ((tsupport_dbar_subset _).trans (hY j).1.2.2) hJc).1.restrict
      · refine Integrable.restrict ?_
        rw [integrable_indicator_iff hK.measurableSet]
        exact ((continuousOn_const.mul (hJc.mono hKS).norm)).integrableOn_compact hK
      · by_cases hs : s ∈ K
        · rw [indicator_of_mem hs, norm_mul]; gcongr; exact (hYb j s).2
        · have h0 : dbar (Y j) s = 0 := image_eq_zero_of_notMem_tsupport fun h =>
            hs ((hY j).2 (tsupport_dbar_subset _ h))
          rw [h0]; simp [hs]
    have l2 : Tendsto (fun j => ∫ x, Y j (f₀ x) ∂μ) atTop (𝓝 (∫ x, X (f₀ x) ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => C') (fun j => ?_)
        (integrable_const _) (fun j => ae_of_all _ fun x => (hYb j _).1)
        (ae_of_all _ fun x => (hYl _).1)
      exact ((hY j).1.1.continuous.measurable.comp hfc).aestronglyMeasurable
    refine tendsto_nhds_unique l1 (((l2.const_mul C).const_mul (-(Real.pi : ℂ))).congr fun j => ?_)
    exact (smooth _ (hY j).1).symm
  -- pass to the current
  set S := Sig b ρ ∩ U with hS
  have hSop : IsOpen S := hSo.inter hUo
  have hSb : Bornology.IsBounded S := by
    refine (isBounded_ball (x := (0 : ℂ)) (r := ρ)).subset fun s hs => ?_
    rw [mem_ball_zero_iff]; exact hs.1.2
  have hAm := measurable_of_sa hA
  have i3 : Integrable fun u => dbar X (A u) * B u := integrable_test hA hB hloc hdc hds hdt
  have i4 := hint hdc hds hdt hJc
  have key := weighted_identity' (P := fun _ => 0) (e := J) (W := dbar X) hSop hSb hAm
    (fun φ h1 h2 h3 => by simpa using hid φ h1 h2 (h3.trans inter_subset_left)) hdc.continuousOn
    (by simp) i3.integrableOn i4.integrableOn
  simp only [mul_zero, integral_zero, zero_add] at key
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have e1 : ∫ s in S, dbar X s * J s = ∫ s in U, dbar X s * J s := by
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hUo.measurableSet inter_subset_right ?_).symm
    intro s hs
    rw [image_eq_zero_of_notMem_tsupport (f := dbar X) fun h => hs.2 ⟨hdt h, hs.1⟩, zero_mul]
  have e2 : ∫ u in A ⁻¹' S, dbar X (A u) * B u = ∫ u in A ⁻¹' U, dbar X (A u) * B u := by
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (hAm hUo.measurableSet)
      (preimage_mono inter_subset_right) ?_).symm
    intro u hu
    rw [image_eq_zero_of_notMem_tsupport (f := dbar X) fun h => hu.2 ⟨hdt h, hu.1⟩, zero_mul]
  rw [e1, e2, c1] at key
  have := mul_left_cancel₀ hπ (key.trans (show _ = (Real.pi : ℂ) * (-C * ∫ x, X (f₀ x) ∂μ) by ring))
  exact this

end

end SemialgMoments

end
