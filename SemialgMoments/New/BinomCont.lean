module

public import SemialgMoments.New.BinomSmoothing

/-!
# Two continuations of the germ near `0`, above and below the positive axis

Let `(f, g)` be a nice pair whose Cauchy transform agrees near `∞` with a function `H` which is
holomorphic off the real axis. On a small cone `Sig b ρ = {b|s| < Re s, |s| < ρ}` around the positive
axis there are two continuations `e` with thimble currents (cones bent by `mob (iq)`, `q` a small
rational number of either sign); one equals `H` above the axis, the other one below (`side_cont`).
-/

open MeasureTheory Metric Set Filter Topology Problem26 Problem26.LayerA Problem26.Thimble
open OAI.NumberTheory.Transcendence

@[expose] public section
noncomputable section

namespace SemialgMoments

/-- A truncated convex cone around the positive real axis. -/
def Sig (b ρ : ℝ) : Set ℂ := {s | b * ‖s‖ < s.re ∧ ‖s‖ < ρ}

theorem isOpen_Sig (b ρ : ℝ) : IsOpen (Sig b ρ) := by
  have h1 : IsOpen {s : ℂ | b * ‖s‖ < s.re} := isOpen_lt (by fun_prop) (by fun_prop)
  have h2 : IsOpen {s : ℂ | ‖s‖ < ρ} := isOpen_lt (by fun_prop) (by fun_prop)
  exact h1.inter h2

theorem convex_cone_re {b : ℝ} (hb : 0 ≤ b) : Convex ℝ {s : ℂ | b * ‖s‖ < s.re} := by
  intro x hx y hy u v hu hv huv
  have hx : b * ‖x‖ < x.re := hx
  have hy : b * ‖y‖ < y.re := hy
  change b * ‖u • x + v • y‖ < (u • x + v • y).re
  have h1 : ‖u • x + v • y‖ ≤ u * ‖x‖ + v * ‖y‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hu, Real.norm_of_nonneg hv]
  have h2 : (u • x + v • y).re = u * x.re + v * y.re := by simp
  rw [h2]
  refine (mul_le_mul_of_nonneg_left h1 hb).trans_lt ?_
  rcases hu.eq_or_lt with h | h
  · subst h
    have : v = 1 := by linarith
    subst this; linarith
  · nlinarith

theorem convex_Sig {b : ℝ} (hb : 0 ≤ b) (ρ : ℝ) : Convex ℝ (Sig b ρ) := by
  have : Sig b ρ = {s : ℂ | b * ‖s‖ < s.re} ∩ ball 0 ρ := by
    ext s; simp [Sig]
  rw [this]; exact (convex_cone_re hb).inter (convex_ball _ _)

theorem ne_zero_of_mem_Sig {b ρ : ℝ} {s : ℂ} (h : s ∈ Sig b ρ) : s ≠ 0 := by
  rintro rfl; simpa using h.1

theorem mob_I_re (q : ℝ) (s : ℂ) :
    (mob (Complex.I * q) s).re = s.re / Complex.normSq (1 - Complex.I * q * s) := by
  rw [mob, Complex.div_re, ← add_div]
  congr 1
  simp; ring

theorem bend_im (q : ℝ) (v : ℂ) : (v / (1 + Complex.I * q * v)).im =
    (v.im - q * Complex.normSq v) / Complex.normSq (1 + Complex.I * q * v) := by
  rw [Complex.div_im, ← sub_div]
  congr 1
  simp [Complex.normSq_apply]; ring

/-- A condition for lying in the cone bent by `mob (iq)`. -/
theorem mem_reg_bend {α q : ℝ} (h0 : 0 ≤ α) (hπ : α ≤ Real.pi) (hc : 0 ≤ Real.cos α) {s : ℂ}
    (h : Real.cos α * (‖s‖ * ‖1 - Complex.I * q * s‖) < s.re) :
    s ∈ reg 0 1 (Complex.I * q) (-α) α := by
  have hs : 0 < s.re := lt_of_le_of_lt (by positivity) h
  have hne : 1 - Complex.I * q * s ≠ 0 := by
    intro h0
    have h1 := congrArg Complex.im h0
    have h2 := congrArg Complex.re h0
    simp at h1 h2
    rcases h1 with h1 | h1
    · rw [h1] at h2; simp at h2
    · exact hs.ne' h1
  have hn : 0 < ‖1 - Complex.I * q * s‖ := norm_pos_iff.2 hne
  change mob _ (1 * (s - 0)) ∈ openCone _ _
  rw [one_mul, sub_zero, mem_openCone_symm h0 hπ, mob_I_re, mob, norm_div,
    Complex.normSq_eq_norm_sq, lt_div_iff₀ (by positivity)]
  calc _ = Real.cos α * (‖s‖ * ‖1 - Complex.I * q * s‖) := by field_simp
    _ < _ := h

/-- Choice of the bending parameter and of the opening, for both signs. -/
theorem exists_bend {E : Set ℂ} (hE : E.Finite) (T : ℝ) :
    ∃ (q : ℚ) (k : ℕ), 0 < q ∧ 2 ≤ k ∧ (q : ℝ) * T ≤ 1 / 2 ∧
      ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ s ∈ cReg 0 1 (Complex.I * (σ * q : ℝ)) (-ang k) (ang k), s ∉ E := by
  set E' := E ∪ (starRingEnd ℂ) '' E with hE'
  have hE'f : E'.Finite := hE.union (hE.image _)
  have e1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, (∀ e ∈ E', e ≠ 0 →
      (mob (Complex.I * ε) e).re < ‖mob (Complex.I * ε) e‖) ∧ ε * T < 1 / 2 := by
    refine Filter.Eventually.and ?_ ?_
    · rw [Filter.eventually_all_finite hE'f]
      intro e _
      by_cases h : e = 0
      · simp [h]
      · simpa [h] using eventually_mob_off_ray h
    · have : ContinuousAt (fun ε : ℝ => ε * T) 0 := by fun_prop
      exact (this.eventually_lt continuousAt_const (by simp)).filter_mono nhdsWithin_le_nhds
  obtain ⟨δ, hδ, hδs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 e1
  obtain ⟨q, hq0, hqδ⟩ := exists_rat_btwn (show (0 : ℝ) < δ from hδ)
  obtain ⟨hqE, hqR⟩ := hδs ⟨hq0, hqδ⟩
  have e2 : ∀ᶠ k : ℕ in atTop, (∀ e ∈ E', e ≠ 0 →
      (mob (Complex.I * (q : ℝ)) e).re < Real.cos (ang k) * ‖mob (Complex.I * (q : ℝ)) e‖) ∧
      2 ≤ k := by
    refine Filter.Eventually.and ?_ (eventually_ge_atTop 2)
    rw [Filter.eventually_all_finite hE'f]
    intro e he
    by_cases h : e = 0
    · simp [h]
    · have h1 := tendsto_cos_ang.mul_const ‖mob (Complex.I * (q : ℝ)) e‖
      rw [one_mul] at h1
      simpa [h] using h1.eventually_const_lt (hqE e he h)
  obtain ⟨k, hkE, hk⟩ := e2.exists
  refine ⟨q, k, by exact_mod_cast hq0, hk, hqR.le, fun σ hσ s hs hsE => ?_⟩
  have hk0 := ang_pos k
  have hkπ : ang k ≤ Real.pi := by linarith [ang_le hk, Real.pi_pos]
  have hs' : mob (Complex.I * (σ * q : ℝ)) (1 * (s - 0)) ∈ closedCone (-ang k) (ang k) := hs
  rw [mem_closedCone_symm hk0.le hkπ, sub_zero, one_mul] at hs'
  have hs0 : s ≠ 0 := by rintro rfl; exact hs'.1 (by simp [mob])
  rcases hσ with rfl | rfl
  · rw [one_mul] at hs'
    exact absurd hs'.2 (not_le.2 (hkE s (Or.inl hsE) hs0))
  · have h1 := hkE (starRingEnd ℂ s) (Or.inr ⟨s, hsE, rfl⟩) (by simpa using hs0)
    have h2 : mob (Complex.I * (q : ℝ)) (starRingEnd ℂ s) =
        starRingEnd ℂ (mob (Complex.I * ((-1 * q : ℝ) : ℂ)) s) := by
      simp [mob, sub_eq_add_neg]
    rw [h2, Complex.norm_conj, Complex.conj_re] at h1
    exact absurd hs'.2 (not_le.2 h1)

variable {N : ℕ} {f g : (Fin N → ℝ) → ℂ} {R : ℝ}

/-- The continuation on `Sig` through the cone bent by `iq`: it equals `H` where `q · Im s < 0`. -/
theorem side_cont (hn : Nice f g R) {H : ℂ → ℂ} (hH : ∀ s : ℂ, s.im ≠ 0 → DifferentiableAt ℂ H s)
    {R₂ : ℝ} (hfar : ∀ s, R₂ < ‖s‖ → Phi volume f g s = H s) {q : ℝ} (hq : q ≠ 0)
    (hqR : |q| * (max (max R R₂) 0 + 1) ≤ 1 / 2) {k : ℕ} (hk : 2 ≤ k)
    (hth : HasThimble (fun X => ∫ x, X (f x) * g x) 0 1 (Complex.I * q) (-ang k) (ang k))
    {ρ : ℝ} (hρ : 0 < ρ) (hbρ : Real.cos (ang k) * (1 + |q| * ρ) ≤ Real.cos (ang (k + 1))) :
    ∃ (M : ℕ) (F G : (Fin M → ℝ) → ℂ) (e : ℂ → ℂ), Geo.SA ∅ F ∧ Geo.SA ∅ G ∧
      (∀ K, IsCompact K → K ⊆ Sig (Real.cos (ang (k + 1))) ρ → IntegrableOn G (F ⁻¹' K)) ∧
      DifferentiableOn ℂ e (Sig (Real.cos (ang (k + 1))) ρ) ∧
      (∀ φ : ℂ → ℂ, Continuous φ → HasCompactSupport φ →
        tsupport φ ⊆ Sig (Real.cos (ang (k + 1))) ρ →
        (∫ s, φ s * Phi volume f g s) + (Real.pi : ℂ) * ∫ u, φ (F u) * G u = ∫ s, φ s * e s) ∧
      ∀ s ∈ Sig (Real.cos (ang (k + 1))) ρ, q * s.im < 0 → e s = H s := by
  set b := Real.cos (ang (k + 1)) with hb
  set a := Real.cos (ang k) with ha
  set c : ℂ := Complex.I * q with hc
  have hk0 := ang_pos k
  have hkπ : ang k ≤ Real.pi := by linarith [ang_le hk, Real.pi_pos]
  have ha0 : 0 < a := cos_ang_pos hk
  have hab : a < b := cos_ang_lt_succ hk
  have hb0 : 0 < b := ha0.trans hab
  have hq0 : 0 < |q| := abs_pos.2 hq
  have hcn : ‖c‖ = |q| := by simp [hc]
  obtain ⟨M, F, G, R₁, e, hF, hG, hloc, he, hefar, hid⟩ := thimble_data hn hkπ hth
  have hVo : IsOpen (reg 0 1 c (-ang k) (ang k)) := isOpen_reg 0 1 c hkπ
  have hSV : Sig b ρ ⊆ reg 0 1 c (-ang k) (ang k) := by
    intro s hs
    refine mem_reg_bend hk0.le hkπ ha0.le ?_
    have h1 : ‖1 - c * s‖ ≤ 1 + |q| * ρ := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one, norm_mul, hcn]
      gcongr; exact hs.2.le
    calc a * (‖s‖ * ‖1 - c * s‖) ≤ a * (‖s‖ * (1 + |q| * ρ)) := by gcongr
      _ = (a * (1 + |q| * ρ)) * ‖s‖ := by ring
      _ ≤ b * ‖s‖ := by gcongr
      _ < _ := hs.1
  refine ⟨M, F, G, e, hF, hG, fun K hK h => hloc K hK (h.trans hSV), he.mono hSV,
    fun φ h1 h2 h3 => hid φ h1 h2 (h3.trans hSV), ?_⟩
  -- the half cone
  let T₀ : Set ℂ := {v | a * ‖v‖ < v.re ∧ q * v.im < 0}
  let β : ℂ → ℂ := fun v => v / (1 + c * v)
  have hT₀c : Convex ℝ T₀ := by
    refine (convex_cone_re ha0.le).inter ?_
    intro x hx y hy u v hu hv huv
    have hx : q * x.im < 0 := hx
    have hy : q * y.im < 0 := hy
    change q * (u • x + v • y).im < 0
    have : q * (u • x + v • y).im = u * (q * x.im) + v * (q * y.im) := by simp; ring
    rw [this]
    rcases hu.eq_or_lt with h | h
    · subst h
      have : v = 1 := by linarith
      subst this; linarith
    · nlinarith
  have hne : ∀ v : ℂ, 0 < v.re → 1 + c * v ≠ 0 := by
    intro v hv h0
    have h2 := congrArg Complex.im h0
    simp [hc] at h2
    rcases h2 with h2 | h2
    · exact hq h2
    · exact hv.ne' h2
  have hT₀re : ∀ v ∈ T₀, 0 < v.re := fun v hv => lt_of_le_of_lt (by positivity) hv.1
  have hβc : ContinuousOn β T₀ :=
    continuousOn_id.div (by fun_prop) fun v hv => hne v (hT₀re v hv)
  set D := β '' T₀ with hD
  have hDp : IsPreconnected D := hT₀c.isPreconnected.image _ hβc
  have hDV : D ⊆ reg 0 1 c (-ang k) (ang k) := by
    rintro _ ⟨v, hv, rfl⟩
    change mob c (1 * (β v - 0)) ∈ openCone _ _
    rw [one_mul, sub_zero, mob_of_div (hne v (hT₀re v hv)), mem_openCone_symm hk0.le hkπ]
    exact hv.1
  have hDim : ∀ s ∈ D, q * s.im < 0 := by
    rintro _ ⟨v, hv, rfl⟩
    have h1 : 0 < Complex.normSq (1 + c * v) := Complex.normSq_pos.2 (hne v (hT₀re v hv))
    simp only [β]
    rw [hc, bend_im, mul_div_assoc']
    refine div_neg_of_neg_of_pos ?_ h1
    have h2 := hv.2
    have h3 := Complex.normSq_nonneg v
    nlinarith [mul_nonneg (sq_nonneg q) h3]
  have hHd : ∀ {W : Set ℂ}, (∀ s ∈ W, q * s.im < 0) → AnalyticOnNhd ℂ H W := by
    intro W hW s hs
    have hU : IsOpen {s : ℂ | s.im ≠ 0} := isOpen_ne.preimage Complex.continuous_im
    refine (show DifferentiableOn ℂ H {s : ℂ | s.im ≠ 0} from fun z hz =>
      (hH z hz).differentiableWithinAt).analyticOnNhd hU s ?_
    intro h0; have := hW s hs; rw [h0, mul_zero] at this; exact lt_irrefl _ this
  -- the direction
  set θ := ang (k + 2) with hθ
  have hθ0 : 0 < θ := ang_pos _
  have hθπ : θ < Real.pi := by
    have := ang_le (k := k + 2) (by omega)
    have := Real.pi_pos
    linarith
  let σ : ℝ := SignType.sign q
  have hσ : σ = 1 ∧ 0 < q ∨ σ = -1 ∧ q < 0 := by
    rcases lt_or_gt_of_ne hq with h | h
    · right; exact ⟨by simp [σ, h], h⟩
    · left; exact ⟨by simp [σ, h], h⟩
  let z : ℂ := ⟨Real.cos θ, -σ * Real.sin θ⟩
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> norm_num
  have hz1 : ‖z‖ = 1 := by
    have h1 : ‖z‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_mk]
      nlinarith [Real.sin_sq_add_cos_sq θ]
    have := norm_nonneg z
    nlinarith
  have hzb : b < z.re := cos_ang_lt_succ (k := k + 1) (by omega)
  have hzim : q * z.im < 0 := by
    have hs := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
    change q * (-σ * Real.sin θ) < 0
    rcases hσ with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] <;> nlinarith [mul_pos hs (abs_pos.2 hq)]
  have hzT : ∀ t : ℝ, 0 < t → (t : ℂ) * z ∈ T₀ := by
    intro t ht
    refine ⟨?_, ?_⟩
    · rw [norm_mul, hz1, Complex.norm_real, Real.norm_of_nonneg ht.le, Complex.re_ofReal_mul]
      nlinarith
    · rw [Complex.im_ofReal_mul]; nlinarith
  -- the far point
  have heD : EqOn e H D := by
    set T := 7 / |q| with hT
    have hT0 : 0 < T := by positivity
    have hv := hzT T hT0
    have hne' := hne _ (hT₀re _ hv)
    have h1 : ‖1 + c * ((T : ℂ) * z)‖ ≤ 8 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_one, norm_mul c, hcn, norm_mul, hz1, Complex.norm_real, Real.norm_of_nonneg hT0.le, hT]
      field_simp; norm_num
    have h2 : 7 / 8 / |q| ≤ ‖β (T * z)‖ := by
      simp only [β]
      rw [norm_div, norm_mul, hz1, Complex.norm_real, Real.norm_of_nonneg hT0.le, mul_one,
        le_div_iff₀ (norm_pos_iff.2 hne')]
      calc 7 / 8 / |q| * ‖1 + c * ((T : ℂ) * z)‖ ≤ 7 / 8 / |q| * 8 := by gcongr
        _ = T := by rw [hT]; ring
    have h3 : max (max R R₂) 0 + 1 ≤ 1 / 2 / |q| := by
      rw [le_div_iff₀ hq0]; linarith
    have h4 : 1 / 2 / |q| < 7 / 8 / |q| :=
      div_lt_div_of_pos_right (by norm_num) hq0
    have h5 := le_max_left (max R R₂) 0
    have h6 := le_max_left R R₂
    have h7 := le_max_right R R₂
    have hmem : β (T * z) ∈ farPart 0 1 c (-ang k) (ang k) R R₁ := by
      refine ⟨hDV ⟨_, hv, rfl⟩, by linarith, Or.inr ?_⟩
      rw [one_mul, sub_zero, norm_mul, hcn]
      calc (3 : ℝ) / 4 < 7 / 8 := by norm_num
        _ = |q| * (7 / 8 / |q|) := by field_simp
        _ ≤ _ := by gcongr
    have hopen : IsOpen (farPart 0 1 c (-ang k) (ang k) R R₁) :=
      hVo.inter ((isOpen_lt continuous_const continuous_norm).inter
        ((isOpen_lt continuous_const continuous_norm).union (isOpen_lt continuous_const
          ((continuous_const.mul (continuous_const.mul (continuous_id.sub continuous_const))).norm))))
    refine ((he.analyticOnNhd hVo).mono hDV).eqOn_of_preconnected_of_eventuallyEq (hHd hDim) hDp
      ⟨_, hv, rfl⟩ ?_
    filter_upwards [hopen.mem_nhds hmem, (isOpen_lt continuous_const continuous_norm).mem_nhds
      (show R₂ < ‖β (T * z)‖ by linarith)] with s hs1 hs2
    rw [hefar hs1, hfar s hs2]
  -- the near point
  obtain ⟨η, hη0, hη⟩ : ∃ η : ℝ, 0 < η ∧ β (η * z) ∈ Sig b ρ := by
    have hw : ContinuousAt (fun η : ℝ => z / (1 + c * (η * z))) 0 :=
      continuousAt_const.div (by fun_prop) (by simp)
    have e1 : ∀ᶠ η : ℝ in 𝓝 0, b * ‖z / (1 + c * (η * z))‖ < (z / (1 + c * (η * z))).re := by
      refine (continuousAt_const.mul hw.norm).eventually_lt
        (Complex.continuous_re.continuousAt.comp hw) ?_
      simpa [hz1] using hzb
    have e2 : ∀ᶠ η : ℝ in 𝓝 0, η * ‖z / (1 + c * (η * z))‖ < ρ := by
      refine (continuousAt_id.mul hw.norm).eventually_lt continuousAt_const ?_
      simpa using hρ
    obtain ⟨η, ⟨h1, h2⟩, h3⟩ := (((e1.and e2).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    have h3 : 0 < η := h3
    have h4 : β (η * z) = η * (z / (1 + c * (η * z))) := by simp only [β]; ring
    refine ⟨η, h3, ?_, ?_⟩
    · rw [h4, norm_mul, Complex.norm_real, Real.norm_of_nonneg h3.le, Complex.re_ofReal_mul]
      nlinarith
    · rw [h4, norm_mul, Complex.norm_real, Real.norm_of_nonneg h3.le]; exact h2
  set W := Sig b ρ ∩ {s : ℂ | q * s.im < 0} with hW
  have hWo : IsOpen W := (isOpen_Sig b ρ).inter (isOpen_lt (by fun_prop) continuous_const)
  have hWc : Convex ℝ W := by
    refine (convex_Sig hb0.le ρ).inter ?_
    intro x hx y hy u v hu hv huv
    have hx : q * x.im < 0 := hx
    have hy : q * y.im < 0 := hy
    change q * (u • x + v • y).im < 0
    have : q * (u • x + v • y).im = u * (q * x.im) + v * (q * y.im) := by simp; ring
    rw [this]
    rcases hu.eq_or_lt with h | h
    · subst h
      have : v = 1 := by linarith
      subst this; linarith
    · nlinarith
  have hmemD : β (η * z) ∈ D := ⟨_, hzT η hη0, rfl⟩
  have hnear : e =ᶠ[𝓝 (β (η * z))] H := by
    have hDo : D ∈ 𝓝 (β (η * z)) := by
      have o1 : IsOpen {v : ℂ | a * ‖v‖ < v.re} := isOpen_lt (by fun_prop) (by fun_prop)
      have o2 : IsOpen {v : ℂ | q * v.im < 0} := isOpen_lt (by fun_prop) continuous_const
      have hT₀o : IsOpen T₀ := o1.inter o2
      have hne' := hne _ (hT₀re _ (hzT η hη0))
      -- `D` contains the preimage of `T₀` under `mob c`
      have h0 : 1 - c * β (η * z) ≠ 0 := by
        have h4 : 1 - c * β (η * z) = (1 + c * (η * z))⁻¹ := by
          apply eq_inv_of_mul_eq_one_left
          have : c * β (η * z) * (1 + c * (η * z)) = c * (η * z) := by
            simp only [β]; rw [mul_assoc, div_mul_cancel₀ _ hne']
          linear_combination -this
        rw [h4]; exact inv_ne_zero hne'
      have h1 := continuousAt_mob h0
      have h2 : mob c (β (η * z)) = η * z := mob_of_div hne'
      filter_upwards [h1.eventually (h2 ▸ hT₀o.mem_nhds (hzT η hη0)),
        (show ContinuousAt (fun t => 1 - c * t) (β (η * z)) by fun_prop).eventually_ne h0] with s hs hs'
      exact ⟨_, hs, mob_div_one_add hs'⟩
    filter_upwards [hDo] with s hs using heD hs
  have hfin : EqOn e H W :=
    ((he.analyticOnNhd hVo).mono (inter_subset_left.trans hSV)).eqOn_of_preconnected_of_eventuallyEq
      (hHd fun s hs => hs.2) hWc.isPreconnected ⟨hη, hDim _ hmemD⟩ hnear
  exact fun s hs h => hfin ⟨hs, h⟩

end SemialgMoments

end
