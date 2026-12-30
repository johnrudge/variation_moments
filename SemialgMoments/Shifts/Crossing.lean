module

public import SemialgMoments.Shifts.SlitCross

/-!
# Crossing a slit: the main lemma

See `Shifts/SlitCross.lean`. `crossing`: if every loop "segment from `t₁` to a point `y` near `s`,
a loop around `s` inside the disc `B(s, r)`, segment back" fixes `f/g`, then near every point
`x ≠ s` of the slit from `s` there are holomorphic `u_f, u_g`, `u_g ≢ 0`, with
`u_f Φ_g = Φ_f u_g` off the slits.
-/

@[expose] public section
noncomputable section

open Set Metric Complex Filter Topology unitInterval
open SemialgMoments.Monodromy SemialgMoments.ThmE.Analytic

namespace SemialgMoments.Shifts

variable {T : Set ℂ} {t₁ : ℂ}

theorem norm_sub_re (ζ : ℂ) : ‖ζ - (ζ.re : ℂ)‖ = |ζ.im| := by
  have : ζ - (ζ.re : ℂ) = (ζ.im : ℂ) * Complex.I := by apply Complex.ext <;> simp
  rw [this, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

theorem norm_lt_of_box {ζ : ℂ} {a b : ℝ} (h1 : |ζ.re| < a) (h2 : |ζ.im| < b) : ‖ζ‖ < a + b :=
  lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im ζ) (by linarith)

/-- **Crossing a slit.** -/
theorem crossing (hT : T.Finite) (hg : Generic T t₁) {f g : ℂ → ℂ} (hf : Cont T t₁ f)
    (hgc : Cont T t₁ g) (hg0 : ¬ g =ᶠ[𝓝 t₁] 0) {Φf Φg : ℂ → ℂ}
    (hΦf : AnalyticOnNhd ℂ Φf (Dom T t₁)) (hΦg : AnalyticOnNhd ℂ Φg (Dom T t₁))
    (hΦf0 : Φf =ᶠ[𝓝 t₁] f) (hΦg0 : Φg =ᶠ[𝓝 t₁] g) {s : ℂ} (hs : s ∈ T) {r : ℝ} (hr : 0 < r)
    (hlasso : ∀ y ∈ Dom T t₁ ∩ ball s r, ∀ lp : Path y y, (∀ t, lp t ∈ ball s r ∧ lp t ≠ s) →
      LoopFix t₁ f g ((seg t₁ y).trans (lp.trans (seg t₁ y).symm)))
    {x : ℂ} (hx : x ∈ ray t₁ s) (hxs : x ≠ s) :
    ∃ ρ > 0, ∃ uf ug : ℂ → ℂ, (∀ z ∈ ball x ρ, z ∉ T) ∧ AnalyticOnNhd ℂ uf (ball x ρ) ∧
      AnalyticOnNhd ℂ ug (ball x ρ) ∧
      (∀ z ∈ ball x ρ, z ∈ Dom T t₁ → uf z * Φg z = Φf z * ug z) ∧ ¬ ug =ᶠ[𝓝 x] 0 := by
  set w := x - s with hwdef
  have hw : w ≠ 0 := sub_ne_zero.2 hxs
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw
  have coordP : ∀ ζ : ℂ, (s + ζ * w - s) / w = ζ := fun ζ => by field_simp; ring
  have Pcoord : ∀ z : ℂ, s + (z - s) / w * w = z := fun z => by field_simp; ring
  -- the other obstacles
  set C : Set ℂ := (T \ {s}) ∪ ⋃ s' ∈ T \ {s}, ray t₁ s' with hCdef
  have hC : IsClosed C :=
    (hT.sdiff.isClosed).union ((hT.sdiff).isClosed_biUnion fun s' _ => isClosed_ray t₁ s')
  set K₀ : Set ℂ := (fun τ : ℝ => s + τ * w) '' Icc 0 3
  have hK₀ : IsCompact K₀ := isCompact_Icc.image (by fun_prop)
  have hK₀C : K₀ ⊆ Cᶜ := by
    rintro _ ⟨τ, hτ, rfl⟩ hmem
    have hray := coord_mem_ray hg hs hx hxs hτ.1
    rcases hmem with ⟨hT', hne⟩ | hmem
    · exact hne (ray_inter hg hs hT' hray)
    · obtain ⟨s', ⟨hs', hne⟩, h'⟩ := mem_iUnion₂.1 hmem
      exact Set.disjoint_left.1 (ray_disjoint hg hs hs' (Ne.symm hne)) hray h'
  obtain ⟨δ₀, hδ₀, hthick⟩ := hK₀.exists_thickening_subset_open hC.isOpen_compl hK₀C
  have avoid : ∀ (ζ : ℂ) (τ : ℝ), τ ∈ Icc (0 : ℝ) 3 → ‖ζ - τ‖ * ‖w‖ < δ₀ → s + ζ * w ∉ C := by
    intro ζ τ hτ hd
    apply hthick
    rw [Metric.mem_thickening_iff]
    refine ⟨s + τ * w, ⟨τ, hτ, rfl⟩, ?_⟩
    rw [dist_eq, show s + ζ * w - (s + τ * w) = (ζ - τ) * w by ring, norm_mul]
    exact hd
  -- Dom membership from the coordinates
  have mem_dom : ∀ ζ : ℂ, s + ζ * w ∉ C → ¬ (ζ.im = 0 ∧ 0 ≤ ζ.re) → s + ζ * w ∈ Dom T t₁ := by
    intro ζ hC' hray
    rw [Dom, mem_compl_iff, mem_iUnion₂]
    rintro ⟨s', hs', hmem⟩
    by_cases h : s' = s
    · subst h
      rw [ray_iff_coord hg hs hx hxs, coordP] at hmem
      exact hray hmem
    · exact hC' (Or.inr (mem_iUnion₂.2 ⟨s', ⟨hs', h⟩, hmem⟩))
  have not_T : ∀ ζ : ℂ, s + ζ * w ∉ C → ζ ≠ 0 → s + ζ * w ∉ T := by
    intro ζ hC' hζ hmem
    by_cases h : s + ζ * w = s
    · exact hζ (by simpa [hw] using h)
    · exact hC' (Or.inl ⟨hmem, h⟩)
  -- the size of the construction
  set κ : ℝ := min (1 / 2) (min (δ₀ / (4 * ‖w‖)) (r / (4 * ‖w‖))) with hκdef
  have hκ : 0 < κ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hκ1 : κ ≤ 1 / 2 := min_le_left _ _
  have hκδ : 2 * κ * ‖w‖ < δ₀ := by
    have : κ ≤ δ₀ / (4 * ‖w‖) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  have hκr : 2 * κ * ‖w‖ < r := by
    have : κ ≤ r / (4 * ‖w‖) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  -- small coordinates
  have small : ∀ ζ : ℂ, ‖ζ‖ < 2 * κ → s + ζ * w ∉ C ∧ s + ζ * w ∈ ball s r := by
    intro ζ hζ
    refine ⟨avoid ζ 0 ⟨le_rfl, by norm_num⟩ ?_, ?_⟩
    · simp only [ofReal_zero, sub_zero]; nlinarith
    · rw [mem_ball, dist_eq, show s + ζ * w - s = ζ * w by ring, norm_mul]; nlinarith
  -- the rectangle and its halves
  set B : Set ℂ := {ζ : ℂ | κ / 4 < ζ.re ∧ ζ.re < 3 ∧ -(κ / 2) < ζ.im ∧ ζ.im < κ / 2}
  set Bp : Set ℂ := {ζ : ℂ | κ / 4 < ζ.re ∧ ζ.re < 3 ∧ 0 < ζ.im ∧ ζ.im < κ / 2}
  set Bn : Set ℂ := {ζ : ℂ | κ / 4 < ζ.re ∧ ζ.re < 3 ∧ -(κ / 2) < ζ.im ∧ ζ.im < 0}
  set Rect : Set ℂ := {z | (z - s) / w ∈ B}
  set Np : Set ℂ := {z | (z - s) / w ∈ Bp}
  set Nn : Set ℂ := {z | (z - s) / w ∈ Bn}
  have hRc : Convex ℝ Rect := convex_coord (convex_box _ _ _ _)
  have hRo : IsOpen Rect := isOpen_coord (isOpen_box _ _ _ _)
  have hNpc : Convex ℝ Np := convex_coord (convex_box _ _ _ _)
  have hNnc : Convex ℝ Nn := convex_coord (convex_box _ _ _ _)
  have hNpR : Np ⊆ Rect := fun z hz => ⟨hz.1, hz.2.1, by linarith [hz.2.2.1], hz.2.2.2⟩
  have hNnR : Nn ⊆ Rect := fun z hz => ⟨hz.1, hz.2.1, hz.2.2.1, by linarith [hz.2.2.2]⟩
  have rect_C : ∀ z ∈ Rect, z ∉ C := by
    intro z hz
    rw [← Pcoord z]
    obtain ⟨h1, h2, h3, h4⟩ := hz
    refine avoid _ ((z - s) / w).re ⟨by linarith, h2.le⟩ ?_
    rw [norm_sub_re]
    have : |((z - s) / w).im| < κ / 2 := abs_lt.2 ⟨h3, h4⟩
    nlinarith
  have rect_T : ∀ z ∈ Rect, z ∉ T := by
    intro z hz
    have := not_T ((z - s) / w) (by rw [Pcoord]; exact rect_C z hz) (fun h => by
      have := hz.1; rw [h, zero_re] at this; linarith)
    rwa [Pcoord] at this
  have half_dom : ∀ z, z ∈ Np ∨ z ∈ Nn → z ∈ Dom T t₁ := by
    intro z hz
    have hzR : z ∈ Rect := hz.elim (fun h => hNpR h) (fun h => hNnR h)
    rw [← Pcoord z]
    refine mem_dom _ (by rw [Pcoord]; exact rect_C z hzR) ?_
    rintro ⟨him, -⟩
    rcases hz with h | h
    · have : 0 < ((z - s) / w).im := h.2.2.1
      linarith
    · have : ((z - s) / w).im < 0 := h.2.2.2
      linarith
  have dom_half : ∀ z ∈ Rect, z ∈ Dom T t₁ → z ∈ Np ∨ z ∈ Nn := by
    intro z hz hD
    have hnot : ¬ (((z - s) / w).im = 0 ∧ 0 ≤ ((z - s) / w).re) := by
      intro h
      apply hD
      exact mem_iUnion₂.2 ⟨s, hs, (ray_iff_coord hg hs hx hxs z).2 h⟩
    rcases lt_trichotomy ((z - s) / w).im 0 with h | h | h
    · exact Or.inr ⟨hz.1, hz.2.1, hz.2.2.1, h⟩
    · exact absurd ⟨h, by linarith [hz.1]⟩ hnot
    · exact Or.inl ⟨hz.1, hz.2.1, h, hz.2.2.2⟩
  -- the points
  set yp : ℂ := s + (⟨κ, κ / 4⟩ : ℂ) * w
  set yn : ℂ := s + (⟨κ, -(κ / 4)⟩ : ℂ) * w
  set q₁ : ℂ := s + (⟨-κ, -(κ / 4)⟩ : ℂ) * w
  set q₂ : ℂ := s + (⟨-κ, κ / 4⟩ : ℂ) * w
  have hypN : yp ∈ Np := by
    show (yp - s) / w ∈ Bp
    rw [coordP]; refine ⟨by simp; linarith, by simp; linarith, by simp; positivity, by simp; linarith⟩
  have hynN : yn ∈ Nn := by
    show (yn - s) / w ∈ Bn
    rw [coordP]; refine ⟨by simp; linarith, by simp; linarith, by simp; linarith, by simp; positivity⟩
  have hypD : yp ∈ Dom T t₁ := half_dom yp (Or.inl hypN)
  have hynD : yn ∈ Dom T t₁ := half_dom yn (Or.inr hynN)
  have hypR : yp ∈ Rect := hNpR hypN
  have hynR : yn ∈ Rect := hNnR hynN
  -- boxes for the segments
  have box_small : ∀ ζ : ℂ, |ζ.re| < 3 / 2 * κ → |ζ.im| < κ / 2 → ‖ζ‖ < 2 * κ := by
    intro ζ h1 h2
    have := norm_lt_of_box h1 h2
    linarith
  -- the crossing segment lies in the rectangle, in the disc, and avoids `s`
  set C₀ : Set ℂ := {ζ : ℂ | κ / 2 < ζ.re ∧ ζ.re < 3 / 2 * κ ∧ -(κ / 2) < ζ.im ∧ ζ.im < κ / 2}
  have hC₀ : Convex ℝ C₀ := convex_box _ _ _ _
  have cross_seg : ∀ t, (seg yp yn t - s) / w ∈ C₀ :=
    seg_coord hC₀ (by refine ⟨by simp; linarith, by simp; linarith, by simp; linarith,
      by simp; linarith⟩) (by refine ⟨by simp; linarith, by simp; linarith, by simp; linarith,
      by simp; linarith⟩) hw
  have cross_R : ∀ t, seg yp yn t ∈ Rect := by
    intro t
    obtain ⟨h1, h2, h3, h4⟩ := cross_seg t
    exact ⟨by linarith, by linarith, h3, h4⟩
  have cross_ball : ∀ t, seg yp yn t ∈ ball s r ∧ seg yp yn t ≠ s := by
    intro t
    obtain ⟨h1, h2, h3, h4⟩ := cross_seg t
    have hn : ‖(seg yp yn t - s) / w‖ < 2 * κ :=
      box_small _ (abs_lt.2 ⟨by linarith, h2⟩) (abs_lt.2 ⟨h3, h4⟩)
    refine ⟨?_, fun h => ?_⟩
    · have := (small _ hn).2; rwa [Pcoord] at this
    · rw [h, sub_self, zero_div, zero_re] at h1; linarith
  -- the return path around `s`
  set C₁ : Set ℂ := {ζ : ℂ | -(3 / 2 * κ) < ζ.re ∧ ζ.re < 3 / 2 * κ ∧ -(κ / 2) < ζ.im ∧
    ζ.im < -(κ / 8)}
  set C₂ : Set ℂ := {ζ : ℂ | -(3 / 2 * κ) < ζ.re ∧ ζ.re < -(κ / 2) ∧ -(κ / 2) < ζ.im ∧
    ζ.im < κ / 2}
  set C₃ : Set ℂ := {ζ : ℂ | -(3 / 2 * κ) < ζ.re ∧ ζ.re < 3 / 2 * κ ∧ κ / 8 < ζ.im ∧
    ζ.im < κ / 2}
  have ret_ok : ∀ ζ : ℂ, ζ ∈ C₁ ∨ ζ ∈ C₂ ∨ ζ ∈ C₃ →
      s + ζ * w ∈ Dom T t₁ ∧ s + ζ * w ∈ ball s r ∧ s + ζ * w ≠ s := by
    intro ζ hζ
    have hbd : |ζ.re| < 3 / 2 * κ ∧ |ζ.im| < κ / 2 := by
      rcases hζ with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;>
        exact ⟨abs_lt.2 ⟨by linarith, by linarith⟩, abs_lt.2 ⟨by linarith, by linarith⟩⟩
    have hn := box_small ζ hbd.1 hbd.2
    obtain ⟨hCn, hB⟩ := small ζ hn
    have hnr : ¬ (ζ.im = 0 ∧ 0 ≤ ζ.re) := by
      rintro ⟨h1, h2⟩
      rcases hζ with ⟨-, -, -, h4⟩ | ⟨-, h4, -, -⟩ | ⟨-, -, h3, -⟩ <;> linarith
    refine ⟨mem_dom ζ hCn hnr, hB, fun h => ?_⟩
    have : ζ = 0 := by simpa [hw] using h
    exact hnr ⟨by rw [this, zero_im], by rw [this, zero_re]⟩
  have seg₁ : ∀ t, (seg yn q₁ t - s) / w ∈ C₁ :=
    seg_coord (convex_box _ _ _ _) (by refine ⟨by simp; linarith, by simp; linarith,
      by simp; linarith, by simp; linarith⟩) (by refine ⟨by simp; linarith, by simp; linarith,
      by simp; linarith, by simp; linarith⟩) hw
  have seg₂ : ∀ t, (seg q₁ q₂ t - s) / w ∈ C₂ :=
    seg_coord (convex_box _ _ _ _) (by refine ⟨by simp; linarith, by simp; linarith,
      by simp; linarith, by simp; linarith⟩) (by refine ⟨by simp; linarith, by simp; linarith,
      by simp; linarith, by simp; linarith⟩) hw
  have seg₃ : ∀ t, (seg q₂ yp t - s) / w ∈ C₃ :=
    seg_coord (convex_box _ _ _ _) (by refine ⟨by simp; linarith, by simp; linarith,
      by simp; linarith, by simp; linarith⟩) (by refine ⟨by simp; linarith, by simp; linarith,
      by simp; linarith, by simp; linarith⟩) hw
  set ρp : Path yn yp := (seg yn q₁).trans ((seg q₁ q₂).trans (seg q₂ yp))
  have ret_all : ∀ t, ρp t ∈ Dom T t₁ ∩ (ball s r ∩ {z | z ≠ s}) := by
    have key : ∀ (a b : ℂ) (p : Path a b), (∀ t, (p t - s) / w ∈ C₁ ∨ (p t - s) / w ∈ C₂ ∨
        (p t - s) / w ∈ C₃) → ∀ t, p t ∈ Dom T t₁ ∩ (ball s r ∩ {z | z ≠ s}) := by
      intro a b p hp t
      have := ret_ok _ (hp t)
      rw [Pcoord] at this
      exact ⟨this.1, this.2.1, this.2.2⟩
    refine trans_mem (key _ _ _ fun t => Or.inl (seg₁ t))
      (trans_mem (key _ _ _ fun t => Or.inr (Or.inl (seg₂ t)))
        (key _ _ _ fun t => Or.inr (Or.inr (seg₃ t))))
  set lp : Path yp yp := (seg yp yn).trans ρp
  have hlpball : ∀ t, lp t ∈ ball s r ∧ lp t ≠ s := by
    have : ∀ t, lp t ∈ ball s r ∩ {z | z ≠ s} :=
      trans_mem (fun t => cross_ball t) (fun t => (ret_all t).2)
    exact fun t => this t
  -- the segment from the base point
  have hδD : ∀ t, seg t₁ yp t ∈ Dom T t₁ := star_seg_mem (starConvex_dom hg) hypD
  have hδT : ∀ t, seg t₁ yp t ∉ T := fun t => not_mem_of_mem_dom (hδD t)
  have hypball : yp ∈ ball s r := by
    have := ret_ok (⟨κ, κ / 4⟩ : ℂ) (Or.inr (Or.inr ⟨by simp; linarith, by simp; linarith,
      by simp; linarith, by simp; linarith⟩))
    exact this.2.1
  -- continuation into the rectangle
  have extend : ∀ {h Φ : ℂ → ℂ}, Cont T t₁ h → AnalyticOnNhd ℂ Φ (Dom T t₁) →
      Φ =ᶠ[𝓝 t₁] h → ∃ u : ℂ → ℂ, AnalyticOnNhd ℂ u Rect ∧ u =ᶠ[𝓝 yp] Φ ∧
        EqOn u Φ Np ∧ Cont T yn u := by
    intro h Φ hh hΦ hΦ0
    have hc : IsContinuation (seg t₁ yp) (fun _ => Φ) :=
      isContinuation_const fun t => hΦ _ (hδD t)
    have hcont : Cont T yp Φ := cont_path hh (seg t₁ yp) hδT hc hΦ0
    obtain ⟨u, hu, huy, -⟩ := exists_global hRc hRo hypR
      (fun x' π hπ => hcont.2 x' π fun t => rect_T _ (hπ t))
    refine ⟨u, hu, huy, ?_, ?_⟩
    · exact (hu.mono hNpR).eqOn_of_preconnected_of_eventuallyEq
        (hΦ.mono fun z hz => half_dom z (Or.inl hz)) hNpc.isPreconnected hypN huy
    · have hcu : IsContinuation (seg yp yn) (fun _ => u) :=
        isContinuation_const fun t => hu _ (cross_R t)
      exact cont_path hcont (seg yp yn) (fun t => rect_T _ (cross_R t)) hcu huy
  obtain ⟨uf, huf, hufy, hufN, hcf⟩ := extend hf hΦf hΦf0
  obtain ⟨ug, hug, hugy, hugN, hcg⟩ := extend hgc hΦg hΦg0
  have hρT : ∀ t, ρp t ∉ T := fun t => not_mem_of_mem_dom (ret_all t).1
  -- the identity at `yn`
  have at_yn : uf * Φg =ᶠ[𝓝 yn] Φf * ug := by
    obtain ⟨Ψf, hΨf, hΨf0⟩ := hcf.2 yp ρp hρT
    obtain ⟨Ψg, hΨg, hΨg0⟩ := hcg.2 yp ρp hρT
    have hc1f := cont_path hcf ρp hρT hΨf hΨf0
    have hc1g := cont_path hcg ρp hρT hΨg hΨg0
    have hsT : ∀ t, (seg t₁ yp).symm t ∉ T := fun t => hδT _
    obtain ⟨Ψ'f, hΨ'f, hΨ'f0⟩ := hc1f.2 t₁ (seg t₁ yp).symm hsT
    obtain ⟨Ψ'g, hΨ'g, hΨ'g0⟩ := hc1g.2 t₁ (seg t₁ yp).symm hsT
    -- the continuation along the whole loop
    have hcu : ∀ {u : ℂ → ℂ}, AnalyticOnNhd ℂ u Rect →
        IsContinuation (seg yp yn) (fun _ => u) := fun hu =>
      isContinuation_const fun t => hu _ (cross_R t)
    have hcΦ : ∀ {Φ : ℂ → ℂ}, AnalyticOnNhd ℂ Φ (Dom T t₁) →
        IsContinuation (seg t₁ yp) (fun _ => Φ) := fun hΦ =>
      isContinuation_const fun t => hΦ _ (hδD t)
    have loopf := (hcΦ hΦf).trans' (((hcu huf).trans' hΨf hΨf0.symm).trans' hΨ'f
      (by rw [transFam_one]; exact hΨ'f0.symm)) (by
        rw [transFam_zero, transFam_zero]; exact hufy.symm)
    have loopg := (hcΦ hΦg).trans' (((hcu hug).trans' hΨg hΨg0.symm).trans' hΨ'g
      (by rw [transFam_one]; exact hΨ'g0.symm)) (by
        rw [transFam_zero, transFam_zero]; exact hugy.symm)
    have hfix := hlasso yp ⟨hypD, hypball⟩ lp hlpball _ _ loopf loopg
      (by rw [transFam_zero]; exact hΦf0) (by rw [transFam_zero]; exact hΦg0)
    rw [transFam_one, transFam_one, transFam_one, transFam_one] at hfix
    -- back to `yp`
    have hsD : ∀ t, (seg t₁ yp).symm t ∈ Dom T t₁ := fun t => hδD _
    have hb1 := cross_transport (seg t₁ yp).symm.continuous hΨ'f hΨ'g
      (isContinuation_const (f := Φf) fun t => hΦf _ (hsD t))
      (isContinuation_const (f := Φg) fun t => hΦg _ (hsD t)) (t₀ := 1) (by
        simp only [Path.target]
        filter_upwards [hfix, hΦf0, hΦg0] with z h1 h2 h3
        simp only [Pi.mul_apply] at h1 ⊢
        rw [h2, h3]; exact h1) 0
    simp only [Path.source] at hb1
    have hb2 : Ψf 1 * Φg =ᶠ[𝓝 yp] Φf * Ψg 1 := by
      filter_upwards [hb1, hΨ'f0, hΨ'g0] with z h1 h2 h3
      simp only [Pi.mul_apply] at h1 ⊢
      rw [← h2, ← h3]; exact h1
    -- back to `yn`
    have hb3 := cross_transport ρp.continuous hΨf hΨg
      (isContinuation_const (f := Φf) fun t => hΦf _ (ret_all t).1)
      (isContinuation_const (f := Φg) fun t => hΦg _ (ret_all t).1) (t₀ := 1) (by
        simp only [Path.target]; exact hb2) 0
    simp only [Path.source] at hb3
    filter_upwards [hb3, hΨf0, hΨg0] with z h1 h2 h3
    simp only [Pi.mul_apply] at h1 ⊢
    rw [← h2, ← h3]; exact h1
  -- the identity on the lower half
  have hNn_eq : EqOn (fun z => uf z * Φg z) (fun z => Φf z * ug z) Nn := by
    have hD : ∀ z ∈ Nn, z ∈ Dom T t₁ := fun z hz => half_dom z (Or.inr hz)
    exact ((huf.mono hNnR).mul (hΦg.mono hD)).eqOn_of_preconnected_of_eventuallyEq
      ((hΦf.mono hD).mul (hug.mono hNnR)) hNnc.isPreconnected hynN at_yn
  -- the conclusion
  have hxR : ∀ z ∈ ball x (κ * ‖w‖ / 4), z ∈ Rect := by
    intro z hz
    rw [mem_ball, dist_eq] at hz
    have h1 : ‖(z - s) / w - 1‖ < κ / 4 := by
      rw [show (z - s) / w - 1 = (z - x) / w by field_simp; ring, norm_div,
        div_lt_iff₀ hwn]
      linarith
    have hre := abs_lt.1 (lt_of_le_of_lt (abs_re_le_norm _) h1)
    have him := abs_lt.1 (lt_of_le_of_lt (abs_im_le_norm _) h1)
    simp only [sub_re, one_re, sub_im, one_im, sub_zero] at hre him
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  refine ⟨κ * ‖w‖ / 4, by positivity, uf, ug, fun z hz => rect_T z (hxR z hz),
    huf.mono hxR, hug.mono hxR, fun z hz hD => ?_, ?_⟩
  · rcases dom_half z (hxR z hz) hD with h | h
    · rw [hufN h, hugN h]
    · exact hNn_eq h
  · intro h0
    have hx' : x ∈ Rect := hxR x (mem_ball_self (by positivity))
    have hz := hug.eqOn_zero_of_preconnected_of_eventuallyEq_zero hRc.isPreconnected hx' h0
    have hΦ0 : Φg =ᶠ[𝓝 yp] 0 := by
      have hNpo : IsOpen Np := isOpen_coord (isOpen_box _ _ _ _)
      filter_upwards [hugy, hNpo.mem_nhds hypN] with z h1 h2
      rw [← h1]; exact hz (hNpR h2)
    have := hΦg.eqOn_zero_of_preconnected_of_eventuallyEq_zero (isPreconnected_dom hg) hypD hΦ0
    apply hg0
    filter_upwards [hΦg0, (isOpen_dom hT).mem_nhds (mem_dom_self hg)] with z h1 h2
    rw [← h1]; exact this h2

end SemialgMoments.Shifts

end
