module

public import SemialgMoments.New.CurveContour

/-!
# Cauchy transforms along analytic arcs with integrable densities and abstract jumps

A generalisation of `ArcData.cau_adm` (`New/CurveContour.lean`):

* the density `ρ` is only holomorphic at the *interior* points of `[a, b]` and interval
  integrable on `[a, b]` (it may e.g. have a logarithmic singularity at an end point);
* the jumps `2πi ρ/φ'` lie, at non-critical interior points whose value is outside an exceptional
  set `E`, in an *abstract* system of germs `A` (instead of `AlgZ p twoPiI`).

`ArcDataG.cau_adm`: at every point off the exceptional set `excSetG φ a b E` (end values,
critical values, `E`), the Cauchy transform `cau φ ρ a b` has an admissible germ modulo `A`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Metric intervalIntegral

namespace SemialgMoments.ArithVar.Leray

open SemialgMoments.OneVar SemialgMoments.Monodromy

/-- Arc data with jumps in an abstract system of germs `A`, outside an exceptional set `E`. -/
structure ArcDataG (A : ℂ → (ℂ → ℂ) → Prop) (E : Set ℂ) (φ ρ : ℂ → ℂ) (a b : ℝ) : Prop where
  le : a ≤ b
  analytic_φ : ∀ x ∈ Set.Icc a b, AnalyticAt ℂ φ (x : ℂ)
  analytic_ρ : ∀ x ∈ Set.Ioo a b, AnalyticAt ℂ ρ (x : ℂ)
  int_ρ : IntervalIntegrable (fun x : ℝ => ρ (x : ℂ)) MeasureTheory.volume a b
  jump : ∀ x ∈ Set.Ioo a b, deriv φ (x : ℂ) ≠ 0 → φ (x : ℂ) ∉ E →
    ∃ g : ℂ → ℂ, A (φ (x : ℂ)) g ∧ ∀ᶠ y in nhds (x : ℂ), twoPiI * (ρ y / deriv φ y) = g (φ y)

/-- The exceptional set: end values, critical values, and `E`. -/
def excSetG (φ : ℂ → ℂ) (a b : ℝ) (E : Set ℂ) : Set ℂ :=
  {φ (a : ℂ), φ (b : ℂ)} ∪ (fun x : ℝ => φ (x : ℂ)) '' {x | x ∈ Set.Icc a b ∧ deriv φ (x : ℂ) = 0}
    ∪ E

/-- A Cauchy-type integral with an integrable density is holomorphic off the image of the path. -/
theorem analyticAt_cauchyType_L1' {a b : ℝ} (hab : a ≤ b) {k D : ℝ → ℂ}
    (hk : ContinuousOn k (Icc a b)) (hD : IntervalIntegrable D volume a b) {s₁ : ℂ}
    (hne : ∀ x ∈ Icc a b, k x ≠ s₁) :
    AnalyticAt ℂ (fun s => ∫ x in a..b, D x / (s - k x)) s₁ := by
  obtain ⟨xm, hxm, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab)
    (f := fun x => ‖s₁ - k x‖) ((continuousOn_const.sub hk).norm)
  set η := ‖s₁ - k xm‖ with hη
  have hη0 : 0 < η := norm_pos_iff.2 (sub_ne_zero.2 (hne xm hxm).symm)
  have hfun : (fun s => ∫ x in a..b, D x / (s - k x))
      = fun s => ∫ x, (s - k x)⁻¹ * D x ∂(volume.restrict (Ioc a b)) := by
    funext s
    rw [integral_of_le hab]
    exact integral_congr_ae (Eventually.of_forall fun x => div_eq_inv_mul _ _)
  rw [hfun]
  have hDi : IntegrableOn D (Ioc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hD
  have hdiff : DifferentiableOn ℂ
      (fun s => ∫ x, (s - k x)⁻¹ * D x ∂(volume.restrict (Ioc a b))) (ball s₁ (η / 2)) := by
    intro s hs
    refine (differentiableAt_transform (η := η / 2)
      ((hk.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      hDi (by positivity) ?_).differentiableWithinAt
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun x hx => ?_)
    have h1 : η ≤ ‖s₁ - k x‖ := hmin (Ioc_subset_Icc_self hx)
    have h2 := norm_sub_norm_le (s₁ - k x) (s - k x)
    rw [sub_sub_sub_cancel_right] at h2
    rw [mem_ball, dist_eq_norm] at hs
    rw [← norm_neg (s₁ - s), neg_sub] at h2
    linarith
  exact hdiff.analyticAt (ball_mem_nhds _ (by positivity))

/-- Local injectivity at a non-critical point. -/
theorem locInj_of_deriv_ne {φ : ℂ → ℂ} {x : ℝ} (hφ : AnalyticAt ℂ φ (x : ℂ))
    (hd : deriv φ (x : ℂ) ≠ 0) :
    ∃ δ > 0, ∀ y : ℝ, |y - x| < δ → φ (y : ℂ) = φ (x : ℂ) → y = x := by
  obtain ⟨ξ, -, -, -, hleft⟩ := exists_analytic_inverse hφ hd
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hleft
  refine ⟨r, hr, fun y hy h => ?_⟩
  have hym : (y : ℂ) ∈ ball (x : ℂ) r := by
    rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hy
  have e := hball y hym
  rw [h, hball x (mem_ball_self hr)] at e
  exact_mod_cast e.symm

variable {A : ℂ → (ℂ → ℂ) → Prop} {E : Set ℂ} {φ ρ : ℂ → ℂ} {a b : ℝ}

namespace ArcDataG

variable (H : ArcDataG A E φ ρ a b)
include H

theorem continuousOn_φ {c d : ℝ} (hc : a ≤ c) (hd : d ≤ b) :
    ContinuousOn (fun x : ℝ => φ (x : ℂ)) (Icc c d) := fun x hx =>
  ((H.analytic_φ x ⟨hc.trans hx.1, hx.2.trans hd⟩).continuousAt.comp
    Complex.continuous_ofReal.continuousAt).continuousWithinAt

theorem intervalIntegrable_ρ {c d : ℝ} (hc : a ≤ c) (hcd : c ≤ d) (hd : d ≤ b) :
    IntervalIntegrable (fun x : ℝ => ρ (x : ℂ)) volume c d :=
  H.int_ρ.mono_set (by
    rw [Set.uIcc_of_le hcd, Set.uIcc_of_le H.le]
    exact Icc_subset_Icc hc hd)

theorem isClosed_arc {c d : ℝ} (hc : a ≤ c) (hd : d ≤ b) : IsClosed (arc φ c d) :=
  (isCompact_Icc.image_of_continuousOn (H.continuousOn_φ hc hd)).isClosed

/-- **The arc is a null set.** -/
theorem volume_arc : MeasureTheory.volume (arc φ a b) = 0 := by
  have himg : arc φ a b = φ '' ((fun x : ℝ => (x : ℂ)) '' Icc a b) := by
    rw [arc, image_image]
  rw [himg]
  refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact ((H.analytic_φ x hx).differentiableAt.restrictScalars ℝ).differentiableWithinAt
  · have hne : LinearMap.ker Complex.imLm ≠ ⊤ := by
      intro h
      have : Complex.I ∈ LinearMap.ker Complex.imLm := h ▸ Submodule.mem_top
      simp at this
    refine measure_mono_null ?_ (Measure.addHaar_submodule volume _ hne)
    rintro _ ⟨x, -, rfl⟩
    simp

theorem frequently_notMem_arc (s : ℂ) : ∃ᶠ s' in nhds s, s' ∉ arc φ a b := by
  intro h
  have h' : arc φ a b ∈ 𝓝 s := by
    filter_upwards [h] with z hz using not_not.1 hz
  exact (Measure.measure_pos_of_mem_nhds volume h').ne' H.volume_arc

/-- Additivity of the Cauchy transform off the arc. -/
theorem cau_add {c m d : ℝ} (hc : a ≤ c) (hcm : c ≤ m) (hmd : m ≤ d) (hd : d ≤ b) {z : ℂ}
    (hz : z ∉ arc φ c d) : cau φ ρ c m z + cau φ ρ m d z = cau φ ρ c d z := by
  have hint : ∀ c' d' : ℝ, c ≤ c' → c' ≤ d' → d' ≤ d →
      IntervalIntegrable (fun x : ℝ => ρ (x : ℂ) / (z - φ (x : ℂ))) volume c' d' := by
    intro c' d' h1 h2 h3
    have hcont : ContinuousOn (fun x : ℝ => (z - φ (x : ℂ))⁻¹) (Set.uIcc c' d') := by
      rw [uIcc_of_le h2]
      refine (continuousOn_const.sub (H.continuousOn_φ (hc.trans h1) (h3.trans hd))).inv₀
        fun x hx h => ?_
      exact hz ⟨x, ⟨h1.trans hx.1, hx.2.trans h3⟩, (sub_eq_zero.1 h).symm⟩
    have := (H.intervalIntegrable_ρ (hc.trans h1) h2 (h3.trans hd)).mul_continuousOn hcont
    simpa only [div_eq_mul_inv] using this
  exact integral_add_adjacent_intervals (hint c m le_rfl hcm hmd) (hint m d hcm hmd le_rfl)

/-- Off the arc the Cauchy transform is holomorphic. -/
theorem adm_of_forall_ne (hzero : ∀ s : ℂ, A s fun _ => 0) {c d : ℝ} (hc : a ≤ c) (hcd : c ≤ d)
    (hd : d ≤ b) {s₀ : ℂ} (hne : ∀ x ∈ Icc c d, φ (x : ℂ) ≠ s₀) :
    Adm A (arc φ c d) (cau φ ρ c d) s₀ (cau φ ρ c d) :=
  ⟨analyticAt_cauchyType_L1' hcd (H.continuousOn_φ hc hd) (H.intervalIntegrable_ρ hc hcd hd) hne,
    Eventually.of_forall fun _ _ => ⟨fun _ => 0, hzero _, Eventually.of_forall fun z => by simp⟩⟩

theorem adm_add
    (hadd : ∀ {s : ℂ} {g g' : ℂ → ℂ}, A s g → A s g' → A s fun z => g z + g' z)
    {c m d : ℝ} (hc : a ≤ c) (hcm : c ≤ m) (hmd : m ≤ d) (hd : d ≤ b) {s₀ : ℂ}
    {f₁ f₂ : ℂ → ℂ} (h1 : Adm A (arc φ c m) (cau φ ρ c m) s₀ f₁)
    (h2 : Adm A (arc φ m d) (cau φ ρ m d) s₀ f₂) :
    Adm A (arc φ c d) (cau φ ρ c d) s₀ fun z => f₁ z + f₂ z := by
  refine ⟨h1.1.add h2.1, ?_⟩
  filter_upwards [h1.2, h2.2] with s' e1 e2 hC
  have hC1 : s' ∉ arc φ c m := fun h => hC (image_mono (Icc_subset_Icc_right hmd) h)
  have hC2 : s' ∉ arc φ m d := fun h => hC (image_mono (Icc_subset_Icc_left hcm) h)
  obtain ⟨g1, hg1, hJ1⟩ := e1 hC1
  obtain ⟨g2, hg2, hJ2⟩ := e2 hC2
  refine ⟨fun z => g1 z + g2 z, hadd hg1 hg2, ?_⟩
  have hopen : ∀ᶠ z in 𝓝 s', z ∉ arc φ c d :=
    (H.isClosed_arc hc hd).isOpen_compl.mem_nhds hC
  filter_upwards [hJ1, hJ2, hopen] with z a1 a2 a3
  rw [← H.cau_add hc hcm hmd hd a3, a1, a2]
  ring

/-- The local structure at a simple interior crossing point whose value is off `E`. -/
theorem adm_cross
    (hcongr : ∀ {s : ℂ} {g g' : ℂ → ℂ}, A s g → g =ᶠ[nhds s] g' → A s g')
    (hzero : ∀ s : ℂ, A s fun _ => 0)
    (hspread : ∀ {s : ℂ} {g : ℂ → ℂ}, A s g → ∀ᶠ s' in nhds s, A s' g)
    {x : ℝ} (hx : x ∈ Ioo a b) (hdx : deriv φ (x : ℂ) ≠ 0) (hE : φ (x : ℂ) ∉ E) :
    ∃ δ > 0, (∀ y : ℝ, |y - x| < δ → φ (y : ℂ) = φ (x : ℂ) → y = x) ∧
      ∀ c d : ℝ, x - δ < c → c < x → x < d → d < x + δ →
        ∃ f, Adm A (arc φ c d) (cau φ ρ c d) (φ (x : ℂ)) f := by
  have hxI : x ∈ Icc a b := Ioo_subset_Icc_self hx
  obtain ⟨δ, hδ, ξ, hξ, hξ0, hright, hinj, hcr⟩ :=
    crossing (H.analytic_φ x hxI) (H.analytic_ρ x hx) hdx
  refine ⟨δ, hδ, hinj, fun c d h1 h2 h3 h4 => ?_⟩
  obtain ⟨Jt, hJt, hev⟩ := hcr c d h1 h2 h3 h4
  refine ⟨Jt, hJt, ?_⟩
  have hξc : Tendsto ξ (𝓝 (φ (x : ℂ))) (𝓝 (x : ℂ)) := by
    have := hξ.continuousAt
    rwa [ContinuousAt, hξ0] at this
  have hcomp : ∀ {f : ℂ → ℂ}, AnalyticAt ℂ f (x : ℂ) →
      AnalyticAt ℂ (fun s => f (ξ s)) (φ (x : ℂ)) :=
    fun {f} hf => AnalyticAt.comp (g := f) (f := ξ) (by rw [hξ0]; exact hf) hξ
  have hh : AnalyticAt ℂ (fun s => ρ (ξ s) / deriv φ (ξ s)) (φ (x : ℂ)) :=
    (hcomp (H.analytic_ρ x hx)).div (hcomp (H.analytic_φ x hxI).deriv) (by rw [hξ0]; exact hdx)
  -- the jump germ is in the system near `φ x`
  obtain ⟨g, hgA, hgeq⟩ := H.jump x hx hdx hE
  have hgev : g =ᶠ[𝓝 (φ (x : ℂ))] fun s => twoPiI * (ρ (ξ s) / deriv φ (ξ s)) := by
    filter_upwards [hξc.eventually hgeq, hright] with s e1 e2
    rw [e1, e2]
  have hjA : ∀ᶠ s' in 𝓝 (φ (x : ℂ)), A s' fun s => twoPiI * (ρ (ξ s) / deriv φ (ξ s)) :=
    hspread (hcongr hgA hgev)
  have hall := eventually_eventually_nhds.2
    ((hev.and hh.eventually_analyticAt).and hξ.eventually_analyticAt)
  filter_upwards [hall, hjA] with s' hs' hAs' hC
  obtain ⟨⟨⟨e1, e2, e3⟩, -⟩, hξs'⟩ := hs'.self_of_nhds
  have him : (ξ s').im ≠ 0 := fun h => by
    obtain ⟨y, hy, rfl⟩ := e3 h
    exact hC ⟨y, Ioo_subset_Icc_self hy, rfl⟩
  have hcont : ContinuousAt (fun s => (ξ s).im) s' :=
    Complex.continuous_im.continuousAt.comp hξs'.continuousAt
  rcases lt_or_gt_of_ne him with hneg | hpos
  · refine ⟨fun s => twoPiI * (ρ (ξ s) / deriv φ (ξ s)), hAs', ?_⟩
    filter_upwards [hs', hcont.eventually_lt continuousAt_const hneg] with s h hlt
    exact h.1.1.2.1 hlt
  · refine ⟨fun _ => 0, hzero _, ?_⟩
    filter_upwards [hs', continuousAt_const.eventually_lt hcont hpos] with s h hlt
    rw [add_zero]
    exact h.1.1.1 hlt

/-- The preimages of a non-critical value are finite in number. -/
theorem finite_preimage {s₀ : ℂ}
    (hcrit : ∀ x ∈ Icc a b, φ (x : ℂ) = s₀ → deriv φ (x : ℂ) ≠ 0) :
    {x : ℝ | x ∈ Icc a b ∧ φ (x : ℂ) = s₀}.Finite := by
  by_contra hinf
  obtain ⟨x, hx, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf isCompact_Icc
    (fun y hy => hy.1)
  rw [accPt_iff_frequently] at hacc
  have hφx : φ (x : ℂ) = s₀ := by
    by_contra hne
    have hc : ContinuousAt (fun y : ℝ => φ (y : ℂ)) x :=
      (H.analytic_φ x hx).continuousAt.comp Complex.continuous_ofReal.continuousAt
    exact hacc ((hc.eventually_ne hne).mono fun y hy h => hy h.2.2)
  obtain ⟨δ, hδ, hinj⟩ := locInj_of_deriv_ne (H.analytic_φ x hx) (hcrit x hx hφx)
  refine hacc ?_
  have hnear : ∀ᶠ y in 𝓝 x, |y - x| < δ := by
    have : Tendsto (fun y : ℝ => |y - x|) (𝓝 x) (𝓝 0) := by
      have h : Continuous fun y : ℝ => |y - x| := by fun_prop
      simpa using h.tendsto x
    exact this.eventually (gt_mem_nhds hδ)
  filter_upwards [hnear] with y hy h
  exact h.1 (hinj y hy (h.2.2.trans hφx.symm))

/-- **Local structure of the Cauchy transform at a non-exceptional point.** -/
theorem cau_adm
    (hcongr : ∀ {s : ℂ} {g g' : ℂ → ℂ}, A s g → g =ᶠ[nhds s] g' → A s g')
    (hzero : ∀ s : ℂ, A s fun _ => 0)
    (hadd : ∀ {s : ℂ} {g g' : ℂ → ℂ}, A s g → A s g' → A s fun z => g z + g' z)
    (hspread : ∀ {s : ℂ} {g : ℂ → ℂ}, A s g → ∀ᶠ s' in nhds s, A s' g)
    {s₀ : ℂ} (hs₀ : s₀ ∉ excSetG φ a b E) :
    ∃ f, Adm A (arc φ a b) (cau φ ρ a b) s₀ f := by
  have hsa : φ (a : ℂ) ≠ s₀ := fun h => hs₀ (Or.inl (Or.inl (Or.inl h.symm)))
  have hsb : φ (b : ℂ) ≠ s₀ := fun h => hs₀ (Or.inl (Or.inl (Or.inr h.symm)))
  have hsE : s₀ ∉ E := fun h => hs₀ (Or.inr h)
  have hcrit : ∀ x ∈ Icc a b, φ (x : ℂ) = s₀ → deriv φ (x : ℂ) ≠ 0 := fun x hx h h' =>
    hs₀ (Or.inl (Or.inr ⟨x, ⟨hx, h'⟩, h⟩))
  have hfin := H.finite_preimage hcrit
  have key : ∀ n : ℕ, ∀ c d : ℝ, a ≤ c → c ≤ d → d ≤ b → φ (c : ℂ) ≠ s₀ → φ (d : ℂ) ≠ s₀ →
      ({x : ℝ | x ∈ Icc a b ∧ φ (x : ℂ) = s₀} ∩ Icc c d).ncard = n →
      ∃ f, Adm A (arc φ c d) (cau φ ρ c d) s₀ f := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro c d hc hcd hd hφc hφd hn
    by_cases hemp : ∀ x ∈ Icc c d, φ (x : ℂ) ≠ s₀
    · exact ⟨_, H.adm_of_forall_ne hzero hc hcd hd hemp⟩
    push Not at hemp
    obtain ⟨x, hx, hφx⟩ := hemp
    have hxab : x ∈ Icc a b := ⟨hc.trans hx.1, hx.2.trans hd⟩
    have hxab' : x ∈ Ioo a b :=
      ⟨lt_of_le_of_ne hxab.1 fun h => hsa (h ▸ hφx),
        lt_of_le_of_ne hxab.2 fun h => hsb (h ▸ hφx)⟩
    have hcx : c < x := lt_of_le_of_ne hx.1 fun h => hφc (h ▸ hφx)
    have hxd : x < d := lt_of_le_of_ne hx.2 fun h => hφd (h ▸ hφx)
    obtain ⟨δ, hδ, hinj, hcr⟩ := H.adm_cross hcongr hzero hspread hxab'
      (hcrit x hxab hφx) (hφx ▸ hsE)
    rw [hφx] at hinj hcr
    set c' := max c (x - δ / 2) with hc'
    set d' := min d (x + δ / 2) with hd'
    have h1 : c ≤ c' := le_max_left _ _
    have h2 : c' < x := max_lt hcx (by linarith)
    have h3 : x < d' := lt_min hxd (by linarith)
    have h4 : d' ≤ d := min_le_left _ _
    have h5 : x - δ < c' := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have h6 : d' < x + δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hφc' : φ (c' : ℂ) ≠ s₀ := fun h => h2.ne (hinj c' (abs_lt.2 ⟨by linarith, by linarith⟩) h)
    have hφd' : φ (d' : ℂ) ≠ s₀ := fun h => h3.ne' (hinj d' (abs_lt.2 ⟨by linarith, by linarith⟩) h)
    have hfin' : ({x : ℝ | x ∈ Icc a b ∧ φ (x : ℂ) = s₀} ∩ Icc c d).Finite :=
      hfin.subset inter_subset_left
    have hxmem : x ∈ {x : ℝ | x ∈ Icc a b ∧ φ (x : ℂ) = s₀} ∩ Icc c d := ⟨⟨hxab, hφx⟩, hx⟩
    obtain ⟨f₁, hf₁⟩ := ih _ (by
      rw [← hn]
      refine Set.ncard_lt_ncard ⟨inter_subset_inter_right _ (Icc_subset_Icc_right
        (h2.le.trans hx.2)), fun h => ?_⟩ hfin'
      exact absurd (h hxmem).2.2 (not_le.2 h2)) c c' hc h1 (h2.le.trans (hxd.le.trans hd))
        hφc hφc' rfl
    obtain ⟨f₃, hf₃⟩ := ih _ (by
      rw [← hn]
      refine Set.ncard_lt_ncard ⟨inter_subset_inter_right _ (Icc_subset_Icc_left
        (hx.1.trans h3.le)), fun h => ?_⟩ hfin'
      exact absurd (h hxmem).2.1 (not_le.2 h3)) d' d (hc.trans (hcx.le.trans h3.le)) h4 hd
        hφd' hφd rfl
    obtain ⟨f₂, hf₂⟩ := hcr c' d' h5 h2 h3 h6
    have h12 := H.adm_add hadd (hc.trans h1) (h2.le.trans h3.le) h4 hd hf₂ hf₃
    exact ⟨_, H.adm_add hadd hc h1 ((h2.trans h3).le.trans h4) hd hf₁ h12⟩
  exact key _ a b le_rfl H.le le_rfl hsa hsb rfl

end ArcDataG

end SemialgMoments.ArithVar.Leray
