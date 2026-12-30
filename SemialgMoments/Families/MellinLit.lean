module

public import SemialgMoments.Families.ThmCAtom
public import SemialgMoments.New.FilteredPrincipalParts
public import SemialgMoments.Thimble

/-!
# Lemma mellin (filtered principal parts), as stated

Let `t ≥ 0` be bounded real semialgebraic and `g` complex semialgebraic on `ℝ^N`, with
`t^{w₀} |g|` integrable for some `w₀ > 0`, and `I(w) = ∫_{t > 0} t^w g`. Then `I` continues from
`Re w > w₀` to a meromorphic function on `ℂ` (in particular on a half-plane `Re w > -δ`), and for
every `h ≥ 1` the coefficient of `w^{-h}` in its Laurent expansion at `0` lies in `𝒮_{N-h}`
(`𝒮_q = 0` for `q < 0`: the coefficient vanishes for `h > N`).

Proof: `t^k g` (`k > w₀` an integer) is integrable, so `ν = (t)_*(t^k g dx)` is a finite complex
measure whose moments have the presentation `(t, t^k g)` of dimension `N`. Theorem C with an atom
at `0` (`thmC_atom`) continues its Mellin transform `F(w) = I(w + k)`, with principal parts
in `𝒮_{N-h}` at every point; take `w ↦ F(w - k)`, glued with `I` on `Re w > w₀`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Complex
open scoped NNReal ENNReal

namespace SemialgMoments.ThmCMero

open SemialgMoments.ArithVar OAI.NumberTheory.Transcendence

section Weight

variable {α : Type} [MeasurableSpace α]

/-- The unit weight `b / |b|`. -/
def unitW (b : α → ℂ) (x : α) : ℂ := if b x = 0 then 0 else b x / (‖b x‖ : ℂ)

theorem norm_unitW_le (b : α → ℂ) (x : α) : ‖unitW b x‖ ≤ 1 := by
  unfold unitW
  split_ifs with h
  · simp
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.2 h)]

theorem measurable_unitW {b : α → ℂ} (hb : Measurable b) : Measurable (unitW b) :=
  Measurable.ite (measurableSet_eq_fun hb measurable_const) measurable_const
    (hb.div (Complex.measurable_ofReal.comp hb.norm))

theorem norm_mul_unitW (b : α → ℂ) (x : α) : (‖b x‖ : ℂ) * unitW b x = b x := by
  unfold unitW
  split_ifs with h
  · simp [h]
  · have : (‖b x‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h
    field_simp

theorem integral_wd {ν : Measure α} {b : α → ℂ} (hb : Measurable b) (φ : α → ℂ) :
    ∫ x, φ x ∂(ν.withDensity fun x => (‖b x‖₊ : ℝ≥0∞)) = ∫ x, (‖b x‖ : ℂ) * φ x ∂ν := by
  rw [integral_withDensity_eq_integral_smul hb.nnnorm]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp [NNReal.smul_def, Complex.real_smul]

theorem setIntegral_wd {ν : Measure α} {b : α → ℂ} (hb : Measurable b) {S : Set α}
    (hS : MeasurableSet S) (φ : α → ℂ) :
    ∫ x in S, φ x ∂(ν.withDensity fun x => (‖b x‖₊ : ℝ≥0∞)) =
      ∫ x in S, (‖b x‖ : ℂ) * φ x ∂ν := by
  rw [restrict_withDensity hS, integral_wd hb]

theorem isFinite_wd {ν : Measure α} {b : α → ℂ} (hb : Integrable b ν) :
    IsFiniteMeasure (ν.withDensity fun x => (‖b x‖₊ : ℝ≥0∞)) :=
  isFiniteMeasure_withDensity (by simpa [enorm_eq_nnnorm] using hb.2.ne)

end Weight

/-- **Lemma mellin.** -/
theorem mellin_lit {N : ℕ} (t : (Fin N → ℝ) → ℝ) (g : (Fin N → ℝ) → ℂ) (C w₀ : ℝ)
    (ht : Geo.SA ∅ t) (hg : Geo.SA ∅ g) (htC : ∀ u, 0 ≤ t u ∧ t u ≤ C) (hw₀ : 0 < w₀)
    (hint : Integrable (fun u => t u ^ w₀ * ‖g u‖)) :
    ∃ (Ic : ℂ → ℂ) (δ : ℝ), 0 < δ ∧
      (∀ w : ℂ, w₀ < w.re → Ic w = ∫ u in {u | 0 < t u}, (t u : ℂ) ^ w * g u) ∧
      AnalyticOnNhd ℂ Ic {w | w₀ < w.re} ∧ MeromorphicOn Ic univ ∧
      MeromorphicOn Ic {w | -δ < w.re} ∧
      ∃ (Jo : ℕ) (A : ℕ → ℂ) (G : ℂ → ℂ), AnalyticAt ℂ G 0 ∧ (∀ h, A h ∈ saSpan (N - h)) ∧ (∀ h, N < h → A h = 0) ∧
        ∀ᶠ w in 𝓝[≠] 0, Ic w = (∑ j ∈ Finset.range Jo, A (j + 1) / w ^ (j + 1)) + G w := by
  classical
  -- measurability and the constants
  have hct : Geo.SA ∅ (fun u => ((t u : ℝ) : ℂ)) := by sadef
  have htm : Measurable t := by
    have h1 := Complex.measurable_re.comp (measurable_of_sa hct)
    have h2 : (Complex.re ∘ fun u => ((t u : ℝ) : ℂ)) = t := by funext u; simp
    rwa [h2] at h1
  have hgm : Measurable g := measurable_of_sa hg
  have hC0 : 0 ≤ C := (htC 0).1.trans (htC 0).2
  have htb : ∀ u, |t u| ≤ C := fun u => abs_le.2 ⟨by linarith [(htC u).1], (htC u).2⟩
  set k : ℕ := ⌈w₀⌉₊ + 1 with hkdef
  have hk : w₀ < k := by
    have := Nat.le_ceil w₀
    simp only [hkdef, Nat.cast_add, Nat.cast_one]; linarith
  -- the measure `t^k |g| dx` and the presentation
  set b : (Fin N → ℝ) → ℂ := fun u => ((t u : ℝ) : ℂ) ^ k * g u with hbdef
  have hbsa : Geo.SA ∅ b := by
    have s1 := hct
    have s2 := hg
    sadef
  have hbm : Measurable b := measurable_of_sa hbsa
  have hpowle : ∀ u, t u ^ k ≤ C ^ ((k : ℝ) - w₀) * t u ^ w₀ := by
    intro u
    have h0 := (htC u).1
    have e : t u ^ k = t u ^ w₀ * t u ^ ((k : ℝ) - w₀) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add' h0 (by linarith)]
      congr 1; ring
    rw [e, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow h0 (htC u).2 (by linarith)) (Real.rpow_nonneg h0 _)
  have hbi : Integrable b := by
    refine (hint.const_mul (C ^ ((k : ℝ) - w₀))).mono' hbm.aestronglyMeasurable
      (Eventually.of_forall fun u => ?_)
    simp only [hbdef, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (htC u).1]
    calc t u ^ k * ‖g u‖ ≤ C ^ ((k : ℝ) - w₀) * t u ^ w₀ * ‖g u‖ :=
          mul_le_mul_of_nonneg_right (hpowle u) (norm_nonneg _)
      _ = C ^ ((k : ℝ) - w₀) * (t u ^ w₀ * ‖g u‖) := by ring
  set μ' : Measure (Fin N → ℝ) := volume.withDensity fun x => (‖b x‖₊ : ℝ≥0∞) with hμ'
  haveI : IsFiniteMeasure μ' := isFinite_wd hbi
  have hfi : ∀ m : ℕ, Integrable (fun u => ((t u : ℝ) : ℂ) ^ m * b u) := fun m => by
    refine (hbi.norm.const_mul (C ^ m)).mono' ((Complex.measurable_ofReal.comp htm).pow_const m
      |>.mul hbm).aestronglyMeasurable (Eventually.of_forall fun u => ?_)
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (htC u).1]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (htC u).1 (htC u).2 m) (norm_nonneg _)
  let P : SemialgPair :=
    { r := 1, N := fun _ => N, f := fun _ u => ((t u : ℝ) : ℂ), g := fun _ u => b u,
      semialg_f := fun _ => semialgFun_iff.2 hct, semialg_g := fun _ => semialgFun_iff.2 hbsa,
      integrable := fun _ m => hfi m }
  have hmom : ∀ m, P.moment m = ∫ x, unitW b x * (t x : ℂ) ^ m ∂μ' := by
    intro m
    rw [hμ', integral_wd hbm]
    simp only [SemialgPair.moment, P, Finset.univ_unique, Finset.sum_singleton]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show ((t x : ℝ) : ℂ) ^ m * b x = (‖b x‖ : ℂ) * (unitW b x * ((t x : ℝ) : ℂ) ^ m)
    rw [show (‖b x‖ : ℂ) * (unitW b x * ((t x : ℝ) : ℂ) ^ m) = b x * ((t x : ℝ) : ℂ) ^ m by
      rw [← mul_assoc, norm_mul_unitW], mul_comm]
  obtain ⟨e, F, -, hF, hFa, hFm, hFp⟩ := thmC_atom P (fun _ => le_rfl) μ' htm
    (ae_of_all _ fun u => (htC u).1) htb (measurable_unitW hbm) (norm_unitW_le b) hmom
  -- the Mellin integral and `F`
  set Mel : ℂ → ℂ := fun w => ∫ u in {u | 0 < t u}, (t u : ℂ) ^ w * g u with hIdef
  have hSm : MeasurableSet {u | 0 < t u} := measurableSet_lt measurable_const htm
  have hIF : ∀ w : ℂ, (k : ℝ) ≤ w.re → Mel w = F (w - k) := by
    intro w hw
    rw [hF (w - k) (by simp; linarith), hμ', setIntegral_wd hbm hSm]
    refine setIntegral_congr_fun hSm fun u hu => ?_
    have hu' : 0 < t u := hu
    have hne : ((t u : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hu'.ne'
    rw [← mul_assoc, norm_mul_unitW]
    simp only [hbdef]
    rw [← cpow_natCast, mul_comm (((t u : ℝ) : ℂ) ^ (k : ℂ)) (g u), mul_assoc, ← cpow_add _ _ hne]
    ring_nf
  -- `I` is holomorphic on `Re w > w₀`
  set b₀ : (Fin N → ℝ) → ℂ := fun u => if 0 < t u then ((t u : ℝ) : ℂ) ^ (w₀ : ℂ) * g u else 0
    with hb₀def
  have hb₀m : Measurable b₀ := Measurable.ite hSm
    (((Complex.measurable_ofReal.comp htm).pow_const _).mul hgm) measurable_const
  have hb₀i : Integrable b₀ := by
    refine hint.mono' hb₀m.aestronglyMeasurable (Eventually.of_forall fun u => ?_)
    simp only [hb₀def]
    split_ifs with h
    · rw [norm_mul, norm_cpow_eq_rpow_re_of_pos h, ofReal_re]
    · simp only [norm_zero]; exact mul_nonneg (Real.rpow_nonneg (htC u).1 _) (norm_nonneg _)
  set μ'' : Measure (Fin N → ℝ) := volume.withDensity fun x => (‖b₀ x‖₊ : ℝ≥0∞) with hμ''
  haveI : IsFiniteMeasure μ'' := isFinite_wd hb₀i
  have hImI : ∀ w : ℂ, w₀ < w.re → Mel w = mI μ'' (unitW b₀) t (w - w₀) := by
    intro w hw
    rw [mI, hμ'', integral_wd hb₀m]
    simp only [hIdef]
    rw [← integral_indicator hSm]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only [mInt]
    by_cases hu : 0 < t u
    · have hne : ((t u : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
      rw [indicator_of_mem (show u ∈ {u | 0 < t u} from hu), ite_eq_left hu, ← mul_assoc,
        norm_mul_unitW]
      simp only [hb₀def, ite_eq_left hu]
      rw [mul_right_comm, ← cpow_add _ _ hne, add_sub_cancel]
    · rw [indicator_of_notMem (show u ∉ {u | 0 < t u} from hu), ite_eq_right hu, mul_zero]
  have hIa : AnalyticOnNhd ℂ Mel {w | w₀ < w.re} := by
    have hopen : IsOpen {w : ℂ | w₀ < w.re} := isOpen_lt continuous_const Complex.continuous_re
    refine DifferentiableOn.analyticOnNhd (fun w hw => ?_) hopen
    have hd := differentiableAt_mI (μ := μ'') htm (measurable_unitW hb₀m) htb (norm_unitW_le b₀)
      (w₀ := w - w₀) (by simp; exact hw)
    have hd2 : DifferentiableAt ℂ ((mI μ'' (unitW b₀) t) ∘ fun z => z - (w₀ : ℂ)) w :=
      hd.comp w (differentiableAt_id.sub_const _)
    refine (hd2.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [hopen.mem_nhds hw] with z hz using hImI z hz
  -- `I = F(· - k)` wherever `F(· - k)` is holomorphic
  set Fk : ℂ → ℂ := fun w => F (w - k) with hFk
  have hFkaN : ∀ w : ℂ, w.im ≠ 0 → AnalyticAt ℂ Fk w := fun w hw => by
    have : AnalyticAt ℂ F (w - k) := hFa _ fun m _ h => by
      have := congrArg Complex.im h
      simp at this
      exact hw this
    exact this.comp_of_eq (analyticAt_id.sub analyticAt_const) rfl
  have hopenk : IsOpen {w : ℂ | (k : ℝ) < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hside : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      Set.EqOn Mel Fk {w | w₀ < w.re ∧ 0 < σ * w.im} := by
    intro σ hσ
    have hconv : Convex ℝ {w : ℂ | w₀ < w.re ∧ 0 < σ * w.im} := by
      rcases hσ with rfl | rfl
      · convert (convex_halfSpace_re_gt w₀).inter (convex_halfSpace_im_gt 0) using 1
        ext w; simp
      · convert (convex_halfSpace_re_gt w₀).inter (convex_halfSpace_im_lt 0) using 1
        ext w; simp
    have hFka : AnalyticOnNhd ℂ Fk {w | w₀ < w.re ∧ 0 < σ * w.im} := fun w hw =>
      hFkaN w fun h => by have := hw.2; rw [h, mul_zero] at this; exact lt_irrefl _ this
    set w₁ : ℂ := (((k : ℝ) + 1 : ℝ) : ℂ) + (σ : ℂ) * Complex.I with hw₁
    have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hw₁m : w₁ ∈ {w : ℂ | w₀ < w.re ∧ 0 < σ * w.im} := by
      refine ⟨?_, ?_⟩
      · simp [hw₁]; linarith
      · simp [hw₁, hσ2]
    refine (hIa.mono fun w hw => hw.1).eqOn_of_preconnected_of_eventuallyEq hFka
      hconv.isPreconnected hw₁m ?_
    filter_upwards [hopenk.mem_nhds (show (k : ℝ) < w₁.re by simp [hw₁])] with z hz
    exact hIF z hz.le
  have hIeq : ∀ z : ℂ, w₀ < z.re → AnalyticAt ℂ Fk z → Mel z = Fk z := by
    intro z hz hFz
    rcases lt_trichotomy z.im 0 with hneg | hzero | hpos
    · exact hside (-1) (Or.inr rfl) ⟨hz, by linarith⟩
    · set Up := {w : ℂ | w₀ < w.re ∧ 0 < (1 : ℝ) * w.im} with hUp
      have hcl : z ∈ closure Up := by
        rw [Metric.mem_closure_iff]
        intro ε hε
        refine ⟨z + ((ε / 2 : ℝ) : ℂ) * Complex.I, ⟨by simp; exact hz, by simp [hzero]; linarith⟩, ?_⟩
        rw [dist_eq_norm]
        simp only [sub_add_cancel_left, norm_neg, norm_mul, Complex.norm_real, Complex.norm_I,
          mul_one, Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ ε / 2)]
        linarith
      have := mem_closure_iff_nhdsWithin_neBot.1 hcl
      have h1 : Tendsto Mel (𝓝[Up] z) (𝓝 (Mel z)) :=
        (hIa z hz).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto Mel (𝓝[Up] z) (𝓝 (Fk z)) := by
        refine (hFz.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with w hw
        exact (hside 1 (Or.inl rfl) hw).symm
      exact tendsto_nhds_unique h1 h2
    · exact hside 1 (Or.inl rfl) ⟨hz, by linarith⟩
  -- the continuation
  set Ic : ℂ → ℂ := fun w => if w₀ < w.re then Mel w else Fk w with hIcdef
  have hFkm : ∀ w, MeromorphicAt Fk w := fun w => by
    have := (hFm (w - k) (mem_univ _)).comp_analyticAt (x := w) (g := fun z => z - (k : ℂ))
      (analyticAt_id.sub analyticAt_const)
    exact this
  have hIcF : ∀ w, Ic =ᶠ[𝓝[≠] w] Fk := fun w => by
    filter_upwards [(hFkm w).eventually_analyticAt] with z hz
    simp only [hIcdef]
    split_ifs with h
    · exact hIeq z h hz
    · rfl
  have hIcm : MeromorphicOn Ic univ := fun w _ => (hFkm w).congr (hIcF w).symm
  have hopen0 : IsOpen {w : ℂ | w₀ < w.re} := isOpen_lt continuous_const Complex.continuous_re
  refine ⟨Ic, 1, one_pos, fun w hw => ite_eq_left hw, fun w hw => ?_, hIcm,
    hIcm.mono_set (subset_univ _), ?_⟩
  · refine (hIa w hw).congr ?_
    filter_upwards [hopen0.mem_nhds hw] with z hz
    exact (ite_eq_left hz).symm
  · obtain ⟨Jo, A, G, hG, hA, hA0, hev⟩ := hFp (-(k : ℂ))
    refine ⟨Jo, A, fun w => G (w - k), hG.comp_of_eq (analyticAt_id.sub analyticAt_const)
      (by simp), hA, hA0, ?_⟩
    have h1 : ∀ᶠ w in 𝓝 (0 : ℂ), F (w - k) = (∑ j ∈ Finset.range Jo,
        A (j + 1) / (w - k - -(k : ℂ)) ^ (j + 1)) + G (w - k) :=
      ((continuous_id.sub continuous_const).tendsto' (0 : ℂ) (-(k : ℂ)) (by simp)).eventually hev
    have h2 : ∀ᶠ w in 𝓝 (0 : ℂ), w.re < w₀ :=
      Complex.continuous_re.continuousAt.eventually (gt_mem_nhds (by simpa using hw₀))
    filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2] with w e1 e2
    simp only [hIcdef, ite_eq_right (not_lt.2 e2.le), hFk]
    rw [e1]
    simp only [sub_neg_eq_add, sub_add_cancel]

end SemialgMoments.ThmCMero

end
