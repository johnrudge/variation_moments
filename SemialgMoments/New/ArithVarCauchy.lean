module

public import SemialgMoments.New.ArithVarDefs
public import SemialgMoments.New.CurveContourCross
public import SemialgMoments.Monodromy.Continuation

/-!
# Arithmetic variation: a prescribed change around an endpoint (Lemma 5.1, analytic part)

For `Pc` holomorphic near the real segment `[a, b]`, the Cauchy transform
`cauJ Pc a b t = -∫_a^b Pc(u)/(u - t) du` is holomorphic off `[a, b]`
(`analyticAt_cauJ`), and its analytic continuation along the positive circuit `circA a r` about
the left endpoint `a` (based at `a - r`, crossing the segment at `a + r`) ends with the germ
`cauJ Pc a b + 2πi · Pc` (`exists_cauJ_continuation`).

The proof uses the crossing lemma `SemialgMoments.OneVar.crossing` at the point `a + r`.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments.ArithVar

open Complex Filter Topology Set MeasureTheory intervalIntegral

/-- `J(t) = -∫_a^b Pc(u)/(u - t) du`. -/
def cauJ (Pc : ℂ → ℂ) (a b : ℝ) (t : ℂ) : ℂ := -∫ u in a..b, Pc (u : ℂ) / ((u : ℂ) - t)

theorem cauJ_eq (Pc : ℂ → ℂ) (a b : ℝ) (t : ℂ) :
    cauJ Pc a b t = ∫ u in a..b, Pc (u : ℂ) / (t - (u : ℂ)) := by
  rw [cauJ, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun u _ => ?_
  show -(Pc (u : ℂ) / ((u : ℂ) - t)) = Pc (u : ℂ) / (t - (u : ℂ))
  rw [← div_neg, neg_sub]

theorem cauJ_eq_pathK (Pc : ℂ → ℂ) (a b : ℝ) (t : ℂ) :
    cauJ Pc a b t = OneVar.pathK id Pc (fun x : ℝ => (x : ℂ)) a b t := by
  rw [cauJ_eq]; rfl

theorem analyticAt_cauJ {Pc : ℂ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hP : ContinuousOn (fun u : ℝ => Pc (u : ℂ)) (Set.Icc a b)) {t : ℂ}
    (ht : ∀ u ∈ Set.Icc a b, (u : ℂ) ≠ t) : AnalyticAt ℂ (cauJ Pc a b) t := by
  have h : cauJ Pc a b = fun s => ∫ u in a..b, Pc (u : ℂ) / (s - (u : ℂ)) :=
    funext fun s => cauJ_eq Pc a b s
  rw [h]
  exact OneVar.analyticAt_cauchyType hab Complex.continuous_ofReal.continuousOn hP ht

/-- Additivity of `cauJ` in the interval, off the real axis. -/
theorem cau_split {Pc : ℂ → ℂ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hP : ContinuousOn (fun u : ℝ => Pc (u : ℂ)) (Set.Icc a c)) {z : ℂ} (hz : z.im ≠ 0) :
    cauJ Pc a c z = cauJ Pc a b z + cauJ Pc b c z := by
  have hI : ∀ {x y : ℝ}, x ≤ y → Icc x y ⊆ Icc a c →
      IntervalIntegrable (fun u : ℝ => Pc (u : ℂ) / (z - (u : ℂ))) volume x y := by
    intro x y hxy hsub
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hxy]
    refine (hP.mono hsub).div (continuousOn_const.sub Complex.continuous_ofReal.continuousOn)
      fun u _ h => hz ?_
    have : z = (u : ℂ) := sub_eq_zero.1 h
    rw [this]; simp
  simp only [cauJ_eq]
  exact (integral_add_adjacent_intervals (hI hab (Icc_subset_Icc le_rfl hbc))
    (hI hbc (Icc_subset_Icc hab le_rfl))).symm

/-! ### The circuit -/

theorem continuous_circA (a r : ℝ) : Continuous (circA a r) := by
  unfold circA; fun_prop

@[simp] theorem circA_zero (a r : ℝ) : circA a r 0 = a - r := by
  simp [circA]

@[simp] theorem circA_one (a r : ℝ) : circA a r 1 = a - r := by
  simp [circA]

theorem cau_circA_eq (a r : ℝ) (s : unitInterval) :
    circA a r s = (a : ℂ) - r * exp (((2 * Real.pi * (s : ℝ) : ℝ) : ℂ) * I) := by
  rw [circA]; congr 3; push_cast; ring

theorem cau_circA_im (a r : ℝ) (s : unitInterval) :
    (circA a r s).im = -(r * Real.sin (2 * Real.pi * (s : ℝ))) := by
  rw [cau_circA_eq, Complex.sub_im, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  simp

theorem cau_circA_norm (a r : ℝ) (hr : 0 ≤ r) (s : unitInterval) : ‖circA a r s - a‖ = r := by
  rw [cau_circA_eq, sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_exp_ofReal_mul_I,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr, mul_one]

theorem cau_circA_half (a r : ℝ) :
    circA a r ⟨1 / 2, by norm_num, by norm_num⟩ = ((a + r : ℝ) : ℂ) := by
  rw [cau_circA_eq]
  have : (2 * Real.pi * (1 / 2 : ℝ) : ℝ) = Real.pi := by ring
  simp only [this, Complex.exp_pi_mul_I]
  push_cast; ring

theorem cau_im_neg {a r : ℝ} (hr : 0 < r) {s : unitInterval} (h0 : 0 < (s : ℝ))
    (h1 : (s : ℝ) < 1 / 2) : (circA a r s).im < 0 := by
  rw [cau_circA_im]
  have : 0 < Real.sin (2 * Real.pi * (s : ℝ)) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  nlinarith

theorem cau_im_pos {a r : ℝ} (hr : 0 < r) {s : unitInterval} (h0 : 1 / 2 < (s : ℝ))
    (h1 : (s : ℝ) < 1) : 0 < (circA a r s).im := by
  rw [cau_circA_im]
  have : 0 < Real.sin (2 * Real.pi * (s : ℝ) - Real.pi) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  rw [Real.sin_sub_pi] at this
  nlinarith

/-- Off the crossing time `1/2`, the circuit does not meet `[a, b]`. -/
theorem cau_circA_notMem {a b r : ℝ} (hr : 0 < r) {s : unitInterval} (hs : (s : ℝ) ≠ 1 / 2) :
    ∀ u ∈ Set.Icc a b, (u : ℂ) ≠ circA a r s := by
  intro u hu h
  have him : (circA a r s).im = 0 := by rw [← h]; simp
  rcases lt_or_gt_of_ne hs with h1 | h1
  · rcases eq_or_lt_of_le s.2.1 with h0 | h0
    · have : s = 0 := Subtype.ext h0.symm
      rw [this, circA_zero] at h
      have : u = a - r := by exact_mod_cast h
      linarith [hu.1]
    · exact (cau_im_neg hr h0 h1).ne him
  · rcases eq_or_lt_of_le s.2.2 with h0 | h0
    · have : s = 1 := Subtype.ext h0
      rw [this, circA_one] at h
      have : u = a - r := by exact_mod_cast h
      linarith [hu.1]
    · exact (cau_im_pos hr h1 h0).ne' him

/-! ### The local structure at the crossing point -/

theorem cau_local {Pc : ℂ → ℂ} {a b r : ℝ} (hr0 : 0 < r) (hrb : r < b - a)
    (hP : AnalyticAt ℂ Pc ((a + r : ℝ) : ℂ))
    (hc : ContinuousOn (fun u : ℝ => Pc (u : ℂ)) (Set.Icc a b)) :
    ∃ Jtot : ℂ → ℂ, AnalyticAt ℂ Jtot ((a + r : ℝ) : ℂ) ∧
      ∀ᶠ z in 𝓝 (((a + r : ℝ) : ℂ)), (0 < z.im → cauJ Pc a b z = Jtot z) ∧
        (z.im < 0 → cauJ Pc a b z = Jtot z + 2 * Real.pi * I * Pc z) := by
  obtain ⟨δ, hδ, ξ, -, -, hright, -, hcr⟩ := OneVar.crossing (φ := id) (ρ := Pc) (x₀ := a + r)
    analyticAt_id hP (by simp)
  have ha1 : a ≤ max a (a + r - δ / 2) := le_max_left _ _
  have ha2 : max a (a + r - δ / 2) < a + r := max_lt (by linarith) (by linarith)
  have ha3 : a + r - δ < max a (a + r - δ / 2) := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hb1 : min b (a + r + δ / 2) ≤ b := min_le_left _ _
  have hb2 : a + r < min b (a + r + δ / 2) := lt_min (by linarith) (by linarith)
  have hb3 : min b (a + r + δ / 2) < a + r + δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  set a' := max a (a + r - δ / 2)
  set b' := min b (a + r + δ / 2)
  obtain ⟨Jt, hJt, hev⟩ := hcr a' b' ha3 ha2 hb2 hb3
  simp only [id] at hJt hev hright
  refine ⟨fun z => cauJ Pc a a' z + Jt z + cauJ Pc b' b z, ?_, ?_⟩
  · refine ((analyticAt_cauJ ha1 (hc.mono (Icc_subset_Icc le_rfl (by linarith))) ?_).add hJt).add
      (analyticAt_cauJ hb1 (hc.mono (Icc_subset_Icc (by linarith) le_rfl)) ?_)
    · intro u hu h
      have : u = a + r := by exact_mod_cast h
      linarith [hu.2]
    · intro u hu h
      have : u = a + r := by exact_mod_cast h
      linarith [hu.1]
  · filter_upwards [hev, hright] with z hz hzξ
    rw [hzξ] at hz
    have hsplit : z.im ≠ 0 → cauJ Pc a b z
        = cauJ Pc a a' z + OneVar.pathK id Pc (fun x : ℝ => (x : ℂ)) a' b' z + cauJ Pc b' b z := by
      intro him
      rw [cau_split (b := b') (by linarith) hb1 hc him,
        cau_split (b := a') ha1 (by linarith) (hc.mono (Icc_subset_Icc le_rfl hb1)) him,
        cauJ_eq_pathK Pc a' b']
    refine ⟨fun him => ?_, fun him => ?_⟩
    · rw [hsplit him.ne', hz.1 him]
    · rw [hsplit him.ne, hz.2.1 him]
      simp only [deriv_id, div_one]
      ring

/-! ### The continuation -/

/-- The time `1/2` of the unit interval. -/
def cauHalf : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- **Lemma 5.1 (analytic part).**  The Cauchy transform of a holomorphic density on `[a, b]`
changes by `2πi · Pc` after one positive circuit about the left endpoint `a`. -/
theorem exists_cauJ_continuation {Pc : ℂ → ℂ} {a b r : ℝ} (hab : a < b) (hr0 : 0 < r)
    (hrb : r < b - a)
    (hseg : ∀ u ∈ Set.Icc a b, AnalyticAt ℂ Pc (u : ℂ))
    (hcirc : ∀ z : ℂ, ‖z - a‖ = r → AnalyticAt ℂ Pc z) :
    ∃ F : unitInterval → ℂ → ℂ, Monodromy.IsContinuation (circA a r) F ∧
      F 0 = cauJ Pc a b ∧ F 1 = fun t => cauJ Pc a b t + 2 * Real.pi * I * Pc t := by
  have hc : ContinuousOn (fun u : ℝ => Pc (u : ℂ)) (Set.Icc a b) := fun u hu =>
    ((hseg u hu).continuousAt.comp Complex.continuous_ofReal.continuousAt).continuousWithinAt
  obtain ⟨Jtot, hJ, hev⟩ := cau_local hr0 hrb (hseg (a + r) ⟨by linarith, by linarith⟩) hc
  let G : ℂ → ℂ := fun t => Jtot t + 2 * Real.pi * I * Pc t
  let F : unitInterval → ℂ → ℂ := fun s =>
    if (s : ℝ) < 1 / 2 then cauJ Pc a b
    else if (s : ℝ) = 1 / 2 then G
    else fun t => cauJ Pc a b t + 2 * Real.pi * I * Pc t
  have hFlt : ∀ s : unitInterval, (s : ℝ) < 1 / 2 → F s = cauJ Pc a b := fun s hs => ite_eq_left hs
  have hFgt : ∀ s : unitInterval, 1 / 2 < (s : ℝ) →
      F s = fun t => cauJ Pc a b t + 2 * Real.pi * I * Pc t := fun s hs => by
    simp only [F]; rw [ite_eq_right (not_lt.2 hs.le), ite_eq_right hs.ne']
  have hFeq : ∀ s : unitInterval, (s : ℝ) = 1 / 2 → F s = G := fun s hs => by
    simp only [F]; rw [ite_eq_right (by rw [hs]; exact lt_irrefl _), ite_eq_left hs]
  have hcont : Continuous fun s : unitInterval => (s : ℝ) := continuous_subtype_val
  have hJan : ∀ s : unitInterval, (s : ℝ) ≠ 1 / 2 → AnalyticAt ℂ (cauJ Pc a b) (circA a r s) :=
    fun s hs => analyticAt_cauJ hab.le hc (cau_circA_notMem hr0 hs)
  have hPan : ∀ s : unitInterval, AnalyticAt ℂ Pc (circA a r s) := fun s =>
    hcirc _ (cau_circA_norm a r hr0.le s)
  have hhalf : ∀ s : unitInterval, (s : ℝ) = 1 / 2 → circA a r s = ((a + r : ℝ) : ℂ) := by
    intro s hs
    have : s = ⟨1 / 2, by norm_num, by norm_num⟩ := Subtype.ext hs
    rw [this, cau_circA_half]
  refine ⟨F, ⟨fun s => ?_, fun t => ?_⟩, hFlt 0 (by norm_num), hFgt 1 (by norm_num)⟩
  · rcases lt_trichotomy (s : ℝ) (1 / 2) with h | h | h
    · rw [hFlt s h]; exact hJan s h.ne
    · rw [hFeq s h, hhalf s h]
      exact hJ.add (analyticAt_const.mul (hseg (a + r) ⟨by linarith, by linarith⟩))
    · rw [hFgt s h]
      exact (hJan s h.ne').add (analyticAt_const.mul (hPan s))
  · rcases lt_trichotomy (t : ℝ) (1 / 2) with h | h | h
    · filter_upwards [hcont.continuousAt.eventually (gt_mem_nhds h)] with s hs
      rw [hFlt s hs, hFlt t h]
    · rw [hFeq t h]
      have hopen := eventually_eventually_nhds.2 hev
      rw [← hhalf t h] at hopen
      have h0 : ∀ᶠ s : unitInterval in 𝓝 t, 0 < (s : ℝ) :=
        hcont.continuousAt.eventually (lt_mem_nhds (show (0 : ℝ) < (t : ℝ) by rw [h]; norm_num))
      have h1 : ∀ᶠ s : unitInterval in 𝓝 t, (s : ℝ) < 1 :=
        hcont.continuousAt.eventually (gt_mem_nhds (show (t : ℝ) < 1 by rw [h]; norm_num))
      filter_upwards [(continuous_circA a r).continuousAt.eventually hopen, h0, h1]
        with s hs hs0 hs1
      rcases lt_trichotomy (s : ℝ) (1 / 2) with h' | h' | h'
      · rw [hFlt s h']
        have him : ∀ᶠ z in 𝓝 (circA a r s), z.im < 0 :=
          Complex.continuous_im.continuousAt.eventually (gt_mem_nhds (cau_im_neg hr0 hs0 h'))
        filter_upwards [hs, him] with z hz hzi
        exact hz.2 hzi
      · rw [hFeq s h']
      · rw [hFgt s h']
        have him : ∀ᶠ z in 𝓝 (circA a r s), 0 < z.im :=
          Complex.continuous_im.continuousAt.eventually (lt_mem_nhds (cau_im_pos hr0 h' hs1))
        filter_upwards [hs, him] with z hz hzi
        simp only [G]
        rw [hz.1 hzi]
    · filter_upwards [hcont.continuousAt.eventually (lt_mem_nhds h)] with s hs
      rw [hFgt s hs, hFgt t h]

end SemialgMoments.ArithVar
