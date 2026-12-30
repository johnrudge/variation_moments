module

public import SemialgMoments.Families.RaysAbsE
public import SemialgMoments.Families.ThmCW

/-!
# Lemma stieltjes, as stated

For `ν = (f₀)_*(g μ)` with moments presented in dimension `≤ n` and `H(s) = ∫ dν(u)/(s - u)`,
there is a finite set `E ⊆ ℝ` such that for every `ε > 0` with `(0, ε) ∩ E = ∅` there are `H^±`,
holomorphic on a neighbourhood of `(0, ε)`, agreeing with `H` above and below the axis, and on
`(0, ε)` the measure `ν` has the real analytic density `-(H^+ - H^-)/(2πi)`: this density is
integrable on `(0, ε)` and `ν(A) = ∫_A` density for every Borel `A ⊆ (0, ε)`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace SemialgMoments.ThmCMero

open SemialgMoments.ArithVar

section Dens

variable {α : Type} [MeasurableSpace α] {μ : Measure α} {f₀ : α → ℝ}

/-- From open subintervals of `(c, d)` to all Borel subsets (`π`-`λ`). -/
theorem dens_of_intervals (hf₀ : Measurable f₀) {h : α → ℂ} (hh : Integrable h μ) {D : ℝ → ℂ}
    {c d : ℝ} (hcd : c < d) (hD : IntegrableOn D (Ioo c d))
    (hI : ∀ a b, c ≤ a → a < b → b ≤ d → ∫ x in f₀ ⁻¹' Ioo a b, h x ∂μ = ∫ x in Ioo a b, D x) :
    ∀ A, MeasurableSet A → ∫ x in f₀ ⁻¹' (A ∩ Ioo c d), h x ∂μ = ∫ x in A ∩ Ioo c d, D x := by
  have hmeas : (inferInstance : MeasurableSpace ℝ) = MeasurableSpace.generateFrom
      (⋃ (a : ℚ) (b : ℚ) (_ : a < b), {Ioo (a : ℝ) (b : ℝ)}) := by
    rw [← Real.borel_eq_generateFrom_Ioo_rat]; exact (BorelSpace.measurable_eq)
  refine MeasurableSpace.induction_on_inter (C := fun A _ =>
      ∫ x in f₀ ⁻¹' (A ∩ Ioo c d), h x ∂μ = ∫ x in A ∩ Ioo c d, D x)
    hmeas Real.isPiSystem_Ioo_rat (by simp) ?_ ?_ ?_
  · intro t ht
    simp only [mem_iUnion, mem_singleton_iff] at ht
    obtain ⟨a, b, -, rfl⟩ := ht
    show ∫ x in f₀ ⁻¹' (Ioo (a : ℝ) b ∩ Ioo c d), h x ∂μ = ∫ x in Ioo (a : ℝ) b ∩ Ioo c d, D x
    rw [Ioo_inter_Ioo]
    by_cases hlt : max (a : ℝ) c < min (b : ℝ) d
    · exact hI _ _ (le_max_right _ _) hlt (min_le_right _ _)
    · rw [Ioo_eq_empty hlt]; simp
  · intro t htm hC
    have hwhole := hI c d le_rfl hcd le_rfl
    have hU : Ioo c d = (t ∩ Ioo c d) ∪ (tᶜ ∩ Ioo c d) := by
      ext x; by_cases hx : x ∈ t <;> simp [hx]
    have hdisj : Disjoint (t ∩ Ioo c d) (tᶜ ∩ Ioo c d) :=
      Set.disjoint_left.2 fun x h1 h2 => h2.1 h1.1
    have hm2 : MeasurableSet (tᶜ ∩ Ioo c d) := htm.compl.inter measurableSet_Ioo
    have e1 := setIntegral_union hdisj hm2 (hD.mono_set inter_subset_right)
      (hD.mono_set inter_subset_right)
    have e2 := setIntegral_union (μ := μ) (f := h) (hdisj.preimage f₀) (hf₀ hm2)
      hh.integrableOn hh.integrableOn
    rw [← preimage_union, ← hU] at e2
    rw [← hU] at e1
    rw [hwhole, e1, hC] at e2
    exact (add_left_cancel e2).symm
  · intro f hdis hfm hC
    have hd2 : Pairwise fun i j => Disjoint (f i ∩ Ioo c d) (f j ∩ Ioo c d) := fun i j hij =>
      (hdis hij).mono inter_subset_left inter_subset_left
    have hm2 : ∀ i, MeasurableSet (f i ∩ Ioo c d) := fun i => (hfm i).inter measurableSet_Ioo
    have s1 := hasSum_integral_iUnion hm2 hd2
      (hD.mono_set (iUnion_subset fun i => inter_subset_right))
    have s2 := hasSum_integral_iUnion (μ := μ) (f := h) (fun i => hf₀ (hm2 i))
      (fun i j hij => (hd2 hij).preimage f₀) hh.integrableOn
    rw [← iUnion_inter] at s1
    rw [← preimage_iUnion, ← iUnion_inter] at s2
    refine s2.unique ?_
    simp only [hC] at *
    exact s1

/-- A bound for the integral of `‖D‖` from bounds for the integrals of `D` over subsets. -/
theorem integral_norm_le_of_sets {D : ℝ → ℂ} {I : Set ℝ} (hI : IsOpen I)
    (hDc : ContinuousOn D I) (hDi : IntegrableOn D I) {K : ℝ}
    (hK : ∀ A, MeasurableSet A → A ⊆ I → ‖∫ x in A, D x‖ ≤ K) :
    ∫ x in I, ‖D x‖ ≤ 4 * K := by
  -- the real and imaginary parts
  have hpart : ∀ (r : ℝ → ℝ), ContinuousOn r I → IntegrableOn r I →
      (∀ A, MeasurableSet A → A ⊆ I → |∫ x in A, r x| ≤ K) → ∫ x in I, |r x| ≤ 2 * K := by
    intro r hrc hri hrK
    set Ap := I ∩ r ⁻¹' Ioi 0 with hAp
    set An := I ∩ r ⁻¹' Iic 0 with hAn
    have hApo : IsOpen Ap := hrc.isOpen_inter_preimage hI isOpen_Ioi
    have hAnm : MeasurableSet An := by
      have : An = I \ Ap := by ext x; simp [hAp, hAn, not_lt]
      rw [this]; exact hI.measurableSet.diff hApo.measurableSet
    have hU : I = Ap ∪ An := by ext x; by_cases h : 0 < r x <;> simp [hAp, hAn, h, not_lt.1]
    have hdisj : Disjoint Ap An := Set.disjoint_left.2 fun x h1 h2 =>
      absurd h1.2 (not_lt.2 h2.2)
    have hai : IntegrableOn (fun x => |r x|) I := hri.abs
    rw [hU, setIntegral_union hdisj hAnm (hai.mono_set (hU ▸ subset_union_left))
      (hai.mono_set (hU ▸ subset_union_right))]
    have h1 : ∫ x in Ap, |r x| = ∫ x in Ap, r x :=
      setIntegral_congr_fun hApo.measurableSet fun x hx => abs_of_pos hx.2
    have h2 : ∫ x in An, |r x| = -∫ x in An, r x := by
      rw [← integral_neg]
      exact setIntegral_congr_fun hAnm fun x hx => abs_of_nonpos hx.2
    rw [h1, h2]
    have k1 := hrK Ap hApo.measurableSet inter_subset_left
    have k2 := hrK An hAnm inter_subset_left
    have := abs_le.1 k1
    have := abs_le.1 k2
    linarith
  have hDre : IntegrableOn (fun x => (D x).re) I := by simpa using hDi.re
  have hDim : IntegrableOn (fun x => (D x).im) I := by simpa using hDi.im
  have hre := hpart (fun x => (D x).re) (Complex.continuous_re.comp_continuousOn hDc) hDre
    fun A hA hAI => by
      have e := integral_re (hDi.mono_set hAI)
      simp only [RCLike.re_to_complex] at e
      rw [e]
      exact (abs_re_le_norm _).trans (hK A hA hAI)
  have him := hpart (fun x => (D x).im) (Complex.continuous_im.comp_continuousOn hDc) hDim
    fun A hA hAI => by
      have e := integral_im (hDi.mono_set hAI)
      simp only [RCLike.im_to_complex] at e
      rw [e]
      exact (abs_im_le_norm _).trans (hK A hA hAI)
  calc ∫ x in I, ‖D x‖ ≤ ∫ x in I, (|(D x).re| + |(D x).im|) := by
        refine setIntegral_mono_on hDi.norm (hDre.abs.add hDim.abs) hI.measurableSet
          fun x _ => norm_le_abs_re_add_abs_im _
    _ = (∫ x in I, |(D x).re|) + ∫ x in I, |(D x).im| := integral_add hDre.abs hDim.abs
    _ ≤ 4 * K := by linarith

/-- **The density on `(0, ε)`.** If `∫_{f₀⁻¹(c,d)} g dμ = ∫_c^d D` for all `0 < c < d < ε`, with `D`
continuous on `(0, ε)`, then `D` is integrable on `(0, ε)` and `(f₀)_*(g μ)` restricted to
`(0, ε)` is `D dx`. -/
theorem dens_on_Ioo [IsFiniteMeasure μ] (hf₀ : Measurable f₀) {g : α → ℂ} (hg : Integrable g μ)
    {D : ℝ → ℂ} {ε : ℝ} (hε : 0 < ε) (hDc : ContinuousOn D (Ioo 0 ε))
    (hI : ∀ c d, 0 < c → c < d → d < ε →
      ∫ x in f₀ ⁻¹' Ioo c d, g x ∂μ = ∫ x in Ioo c d, D x) :
    IntegrableOn D (Ioo 0 ε) ∧ ∀ A, MeasurableSet A → A ⊆ Ioo 0 ε →
      ∫ x in f₀ ⁻¹' A, g x ∂μ = ∫ x in A, D x := by
  set K := ∫ x, ‖g x‖ ∂μ with hKdef
  -- on compact subintervals
  have hloc : ∀ c d, 0 < c → c < d → d < ε → IntegrableOn D (Ioo c d) ∧
      ∀ A, MeasurableSet A → ∫ x in f₀ ⁻¹' (A ∩ Ioo c d), g x ∂μ = ∫ x in A ∩ Ioo c d, D x := by
    intro c d hc hcd hd
    have hsub : Icc c d ⊆ Ioo 0 ε := fun x hx => ⟨hc.trans_le hx.1, hx.2.trans_lt hd⟩
    have hDi : IntegrableOn D (Ioo c d) :=
      ((hDc.mono hsub).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    exact ⟨hDi, dens_of_intervals hf₀ hg hcd hDi fun a b ha hab hb =>
      hI a b (hc.trans_le ha) hab (hb.trans_lt hd)⟩
  have hbound : ∀ c d, 0 < c → c < d → d < ε → ∫ x in Ioo c d, ‖D x‖ ≤ 4 * K := by
    intro c d hc hcd hd
    obtain ⟨hDi, hA⟩ := hloc c d hc hcd hd
    refine integral_norm_le_of_sets isOpen_Ioo
      (hDc.mono (Ioo_subset_Ioo hc.le hd.le)) hDi fun A hAm hAI => ?_
    have := hA A hAm
    rw [inter_eq_left.2 hAI] at this
    rw [← this]
    exact (norm_integral_le_integral_norm _).trans
      (setIntegral_le_integral hg.norm (Eventually.of_forall fun x => norm_nonneg _))
  -- exhaustion of `(0, ε)`
  set a : ℕ → ℝ := fun k => ε / (k + 3) with ha
  set b : ℕ → ℝ := fun k => ε - ε / (k + 3) with hb
  have ha0 : ∀ k, 0 < a k := fun k => by positivity
  have hk3 : ∀ k : ℕ, (3 : ℝ) ≤ (k : ℝ) + 3 := fun k => by
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hab : ∀ k, a k < b k := fun k => by
    have h3 : ε / ((k : ℝ) + 3) ≤ ε / 3 := div_le_div_of_nonneg_left hε.le (by norm_num) (hk3 k)
    simp only [ha, hb]; linarith
  have hbε : ∀ k, b k < ε := fun k => by simp only [hb]; linarith [ha0 k]
  have hamono : Antitone a := fun i j hij => div_le_div_of_nonneg_left hε.le
    (by linarith [hk3 i]) (by have : (i : ℝ) ≤ j := by exact_mod_cast hij
                              linarith)
  have hbmono : Monotone b := fun i j hij => by
    simp only [hb]; linarith [hamono hij]
  have hat : Tendsto a atTop (𝓝 0) := by
    have : Tendsto (fun k : ℕ => ((k : ℝ) + 3)) atTop atTop :=
      tendsto_atTop_add_const_right _ 3 tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.div_atTop this
  have hbt : Tendsto b atTop (𝓝 ε) := by simpa using (tendsto_const_nhds (x := ε)).sub hat
  have hsubk : ∀ k, Icc (a k) (b k) ⊆ Ioo 0 ε := fun k x hx =>
    ⟨(ha0 k).trans_le hx.1, hx.2.trans_lt (hbε k)⟩
  have hDint : IntegrableOn D (Ioo 0 ε) := by
    rw [← integrableOn_Ioc_iff_integrableOn_Ioo]
    refine integrableOn_Ioc_of_intervalIntegral_norm_bounded (l := atTop) (I := 4 * K)
      (fun k => ((hDc.mono (hsubk k)).integrableOn_compact isCompact_Icc).mono_set
        Ioc_subset_Icc_self) hat hbt (Eventually.of_forall fun k => ?_)
    rw [integral_Ioc_eq_integral_Ioo]
    exact hbound _ _ (ha0 k) (hab k) (hbε k)
  refine ⟨hDint, fun A hAm hAI => ?_⟩
  set sk : ℕ → Set ℝ := fun k => A ∩ Ioo (a k) (b k) with hsk
  have hsm : Monotone sk := fun i j hij =>
    inter_subset_inter_right _ (Ioo_subset_Ioo (hamono hij) (hbmono hij))
  have hU : ⋃ k, sk k = A := by
    ext x
    refine ⟨fun hx => (mem_iUnion.1 hx).choose_spec.1, fun hx => ?_⟩
    have hx' := hAI hx
    obtain ⟨k, hk1, hk2⟩ := ((hat.eventually (gt_mem_nhds hx'.1)).and
      (hbt.eventually (lt_mem_nhds hx'.2))).exists
    exact mem_iUnion.2 ⟨k, hx, hk1, hk2⟩
  have hL := tendsto_setIntegral_of_monotone (μ := μ) (f := g)
    (s := fun k => f₀ ⁻¹' sk k) (fun k => hf₀ (hAm.inter measurableSet_Ioo))
    (fun i j hij => preimage_mono (hsm hij)) hg.integrableOn
  have hR := tendsto_setIntegral_of_monotone (μ := volume) (f := D)
    (fun k => hAm.inter measurableSet_Ioo) hsm (by rw [hU]; exact hDint.mono_set hAI)
  rw [← preimage_iUnion, hU] at hL
  rw [hU] at hR
  refine tendsto_nhds_unique hL ?_
  refine hR.congr fun k => ?_
  exact ((hloc (a k) (b k) (ha0 k) (hab k) (hbε k)).2 A hAm).symm

/-- **Lemma stieltjes.** Let `ν = (f₀)_*(g μ)` (`μ` finite, `g` bounded measurable, `f₀` bounded
measurable) have moments `M_m = ∫ g f₀^m dμ` with a presentation of dimension `≤ n`, and let
`H(s) = ∫ dν(u)/(s - u) = cTw μ g f₀ s`. There is a finite set `E ⊆ ℝ` such that for every `ε > 0`
with `(0, ε) ∩ E = ∅` there are `H^+, H^-`, holomorphic on a neighbourhood `U` of `(0, ε)`, which
agree with `H` above and below the real axis respectively; on `(0, ε)` the function
`-(H^+(x) - H^-(x))/(2πi)` is real analytic and integrable, and it is the density of `ν` there:
`ν(A) = ∫_A -(H^+ - H^-)/(2πi) dx` for every Borel `A ⊆ (0, ε)`. -/
theorem stieltjes_lit {n : ℕ} (P : SemialgPair) (hN : ∀ i, P.N i ≤ n)
    (μ : Measure α) [IsFiniteMeasure μ] (hf₀ : Measurable f₀) {B₀ : ℝ} (hb : ∀ x, |f₀ x| ≤ B₀)
    {g : α → ℂ} (hg : Measurable g) {Bg : ℝ} (hgB : ∀ z, ‖g z‖ ≤ Bg)
    (hmom : ∀ m, P.moment m = ∫ x, g x * (f₀ x : ℂ) ^ m ∂μ) :
    ∃ E : Set ℝ, E.Finite ∧ ∀ ε : ℝ, 0 < ε → (∀ x ∈ Ioo 0 ε, x ∉ E) →
      ∃ (U : Set ℂ) (Hp Hm : ℂ → ℂ), IsOpen U ∧ (∀ x ∈ Ioo 0 ε, (x : ℂ) ∈ U) ∧
        AnalyticOnNhd ℂ Hp U ∧ AnalyticOnNhd ℂ Hm U ∧
        (∀ s ∈ U, 0 < s.im → Hp s = cTw μ g f₀ s) ∧ (∀ s ∈ U, s.im < 0 → Hm s = cTw μ g f₀ s) ∧
        (∀ x ∈ Ioo 0 ε,
          AnalyticAt ℝ (fun y : ℝ => -(Hp (y : ℂ) - Hm (y : ℂ)) / (2 * Real.pi * I)) x) ∧
        IntegrableOn (fun y : ℝ => -(Hp (y : ℂ) - Hm (y : ℂ)) / (2 * Real.pi * I)) (Ioo 0 ε) ∧
        ∀ A, MeasurableSet A → A ⊆ Ioo 0 ε →
          ∫ x in f₀ ⁻¹' A, g x ∂μ = ∫ x in A, -(Hp (x : ℂ) - Hm (x : ℂ)) / (2 * Real.pi * I) := by
  set ρ0 : ℝ := (|B₀| + 1)⁻¹ with hρ0
  have hρ0p : 0 < ρ0 := by positivity
  obtain ⟨E, hE, hall⟩ :=
    ArithVar.VarN.raysAbsE n P hN (cTw μ g f₀) (fun s hs => analyticAt_cTw hg hgB hf₀ hs) hρ0p
      (fun t ht hti => by
        have ht0 : t ≠ 0 := fun h => by rw [h, Complex.zero_im] at hti; exact hti rfl
        refine seriesSum_eq_cTw hg hgB hf₀ hb hmom ?_ ht0
        have hpos' : (0 : ℝ) < |B₀| + 1 := by positivity
        have h1 : ‖t‖ * (|B₀| + 1) < 1 := by
          have := mul_lt_mul_of_pos_right ht hpos'
          rwa [hρ0, inv_mul_cancel₀ hpos'.ne'] at this
        nlinarith [norm_nonneg t, le_abs_self B₀])
  refine ⟨E, hE, fun ε hε hεE => ?_⟩
  obtain ⟨U, Hp, Hm, hUo, hxU, hHpa, hHma, hp, hm, -, -⟩ := hall ε hε hεE
  set D : ℝ → ℂ := fun y => -(Hp (y : ℂ) - Hm (y : ℂ)) / (2 * Real.pi * I) with hD
  have hDj : D = jumpDens Hp Hm := by
    funext y; simp only [hD, jumpDens]; ring
  have hDa : ∀ x ∈ Ioo 0 ε, AnalyticAt ℝ D x := by
    intro x hx
    have hof : AnalyticAt ℝ (fun y : ℝ => (y : ℂ)) x := Complex.ofRealCLM.analyticAt x
    have h1 : AnalyticAt ℝ (fun y : ℝ => Hp (y : ℂ)) x :=
      ((hHpa _ (hxU x hx)).restrictScalars (𝕜 := ℝ)).comp hof
    have h2 : AnalyticAt ℝ (fun y : ℝ => Hm (y : ℂ)) x :=
      ((hHma _ (hxU x hx)).restrictScalars (𝕜 := ℝ)).comp hof
    exact (h1.sub h2).neg.div_const
  have hDc : ContinuousOn D (Ioo 0 ε) := fun x hx => (hDa x hx).continuousAt.continuousWithinAt
  have hgi : Integrable g μ :=
    (integrable_const Bg).mono' hg.aestronglyMeasurable (Eventually.of_forall hgB)
  have hI : ∀ c d, 0 < c → c < d → d < ε →
      ∫ x in f₀ ⁻¹' Ioo c d, g x ∂μ = ∫ x in Ioo c d, D x := by
    intro c d hc hcd hd
    have h := ArithVar.stieltjes_IooW hg hgB hf₀ hUo hxU hHpa.continuousOn hHma.continuousOn hp hm
      (ψ := fun _ => (1 : ℂ)) continuousOn_const hc hcd hd
    have hl : (fun z => g z * (Ioo c d).indicator (fun _ => (1 : ℂ)) (f₀ z)) =
        (f₀ ⁻¹' Ioo c d).indicator g := by
      funext z
      by_cases hz : f₀ z ∈ Ioo c d
      · simp [indicator_of_mem hz, indicator_of_mem (show z ∈ f₀ ⁻¹' Ioo c d from hz)]
      · simp [indicator_of_notMem hz, indicator_of_notMem (show z ∉ f₀ ⁻¹' Ioo c d from hz)]
    rw [hl, integral_indicator (hf₀ measurableSet_Ioo)] at h
    rw [h, hDj]
    simp
  obtain ⟨hDi, hA⟩ := dens_on_Ioo hf₀ hgi hε hDc hI
  exact ⟨U, Hp, Hm, hUo, hxU, hHpa, hHma, hp, hm, hDa, hDi, hA⟩

end Dens

end SemialgMoments.ThmCMero

end
