module

public import SemialgMoments.Families.G1Fibre

/-!
# Continuity of a straightened fibre piece

`piece_continuousAt`: the fibre piece `r ↦ ∫_{D(r)} F(G(r,y')) / ∂_jφ(G(r,y')) dy'` is continuous
at `r₀` if `F` and `∂_jφ` are continuous on the region, `|F| ≤ C` and `∂_jφ ≥ c > 0` where
`φ ∈ [r₁,r₂]`, `r₀ ∈ (r₁,r₂)`, and the fibre over `r₀` of the frontier of `Θ(R)` is null.

`fibre_piece_eq`: the fibre integral of `K` over `Σ(R)` is such a piece, with
`F = |det DΣ| · K∘Σ`.
-/

@[expose] public section
noncomputable section

open Set Filter Topology MeasureTheory

namespace SemialgMoments.Growth1Gen

variable {M : ℕ}

section

variable {j : Fin (M + 1)} {φ : (Fin (M + 1) → ℝ) → ℝ} {lo hi : Fin (M + 1) → ℝ}

/-- The integrand of a piece. -/
def pint (j : Fin (M + 1)) (φ : (Fin (M + 1) → ℝ) → ℝ) (lo hi : Fin (M + 1) → ℝ)
    (F : (Fin (M + 1) → ℝ) → ℂ) (w : Fin (M + 1) → ℝ) : ℂ :=
  F (straightInv j φ lo hi w) / ((fderiv ℝ φ (straightInv j φ lo hi w) (Pi.single j 1) : ℝ) : ℂ)

/-- The coordinates other than `j` stay in their intervals. -/
def sbox (j : Fin (M + 1)) (lo hi : Fin (M + 1) → ℝ) : Set (Fin M → ℝ) :=
  univ.pi fun k => Ioo (lo (j.succAbove k)) (hi (j.succAbove k))

theorem sdom_sub_sbox (hφ : ContDiffOn ℝ 1 φ (region lo hi))
    (hpos : ∀ y ∈ region lo hi, 0 < fderiv ℝ φ y (Pi.single j 1)) (r : ℝ) :
    sdom j φ lo hi r ⊆ sbox j lo hi := by
  intro y' hy' k _
  obtain ⟨h1, h2, -⟩ := (straight_props hφ hpos).2.2 _ hy'
  have := congrFun h2 k.succ
  simp only [straight, Fin.cons_succ] at this
  rw [← this]
  exact h1 _ (mem_univ _)

theorem phi_straightInv (hφ : ContDiffOn ℝ 1 φ (region lo hi))
    (hpos : ∀ y ∈ region lo hi, 0 < fderiv ℝ φ y (Pi.single j 1)) {b : Fin (M + 1) → ℝ}
    (hb : b ∈ straight j φ '' region lo hi) : φ (straightInv j φ lo hi b) = b 0 := by
  have := congrFun ((straight_props hφ hpos).2.2 _ hb).2.1 0
  rwa [straight_zero] at this

/-- **Continuity of a piece.** -/
theorem piece_continuousAt (hφ : ContDiffOn ℝ 1 φ (region lo hi))
    (hpos : ∀ y ∈ region lo hi, 0 < fderiv ℝ φ y (Pi.single j 1))
    {F : (Fin (M + 1) → ℝ) → ℂ} (hF : ContinuousOn F (region lo hi))
    (hφ' : ContinuousOn (fun y => fderiv ℝ φ y (Pi.single j 1)) (region lo hi))
    {r₁ r₂ C c : ℝ} (hC0 : 0 ≤ C) (hc : 0 < c)
    (hbd : ∀ y ∈ region lo hi, φ y ∈ Icc r₁ r₂ → ‖F y‖ ≤ C ∧ c ≤ fderiv ℝ φ y (Pi.single j 1))
    {r₀ : ℝ} (hr₀ : r₀ ∈ Ioo r₁ r₂)
    (hfr : volume {y' : Fin M → ℝ | Fin.cons r₀ y' ∈ frontier (straight j φ '' region lo hi)} = 0) :
    ContinuousAt (fun r => ∫ y' in sdom j φ lo hi r, pint j φ lo hi F (Fin.cons r y')) r₀ := by
  obtain ⟨_, hopen, hG⟩ := straight_props hφ hpos
  set U := straight j φ '' region lo hi
  have hsdom : ∀ r, sdom j φ lo hi r = {y' | Fin.cons r y' ∈ U} := fun r => rfl
  have hmeas : ∀ r, MeasurableSet (sdom j φ lo hi r) := fun r =>
    (isOpen_sdom hφ hpos r).measurableSet
  simp_rw [← integral_indicator (hmeas _)]
  -- continuity of the integrand on `U`
  have hcont : ContinuousOn (pint j φ lo hi F) U := by
    intro b hb
    obtain ⟨h1, -, Lg, hLg, -⟩ := hG b hb
    have hGc : ContinuousAt (straightInv j φ lo hi) b := hLg.continuousAt
    refine ContinuousAt.continuousWithinAt ?_
    have hR : region lo hi ∈ 𝓝 (straightInv j φ lo hi b) := (isOpen_region lo hi).mem_nhds h1
    refine ContinuousAt.div ?_ ?_ ?_
    · exact ((hF.continuousAt hR).comp hGc)
    · exact Complex.continuous_ofReal.continuousAt.comp ((hφ'.continuousAt hR).comp hGc)
    · exact Complex.ofReal_ne_zero.2 (hpos _ h1).ne'
  have hbox : volume (sbox j lo hi) < ⊤ := by
    rw [sbox, Real.volume_pi_Ioo]
    exact ENNReal.prod_lt_top fun _ _ => ENNReal.ofReal_lt_top
  have hI : Ioo r₁ r₂ ∈ 𝓝 r₀ := Ioo_mem_nhds hr₀.1 hr₀.2
  refine continuousAt_of_dominated (bound := (sbox j lo hi).indicator fun _ => C / c) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun r => ?_
    refine (aestronglyMeasurable_indicator_iff (hmeas r)).2 ?_
    exact (hcont.comp (f := fun y' : Fin M → ℝ => (Fin.cons r y' : Fin (M + 1) → ℝ))
      (Continuous.continuousOn (s := sdom j φ lo hi r)
        (continuous_const.finCons continuous_id))
      (fun y' hy' => hy')).aestronglyMeasurable (hmeas r)
  · filter_upwards [hI] with r hr
    refine Eventually.of_forall fun y' => ?_
    by_cases hy' : y' ∈ sdom j φ lo hi r
    · rw [indicator_of_mem hy', indicator_of_mem (sdom_sub_sbox hφ hpos r hy')]
      obtain ⟨h1, -, -⟩ := hG _ hy'
      have hφr : φ (straightInv j φ lo hi (Fin.cons r y')) = r := by
        rw [phi_straightInv hφ hpos hy', Fin.cons_zero]
      obtain ⟨hC, hcφ⟩ := hbd _ h1 (by rw [hφr]; exact ⟨hr.1.le, hr.2.le⟩)
      rw [pint, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (hc.trans_le hcφ)]
      exact div_le_div₀ ((norm_nonneg _).trans hC) hC hc hcφ
    · rw [indicator_of_notMem hy', norm_zero]
      exact indicator_nonneg (fun _ _ => div_nonneg hC0 hc.le) y'
  · exact (integrableOn_const (C := C / c) hbox.ne).integrable_indicator
      (MeasurableSet.univ_pi fun _ => measurableSet_Ioo)
  · rw [ae_iff]
    refine measure_mono_null (fun y' hy' => ?_) hfr
    simp only [mem_ofPred_eq] at hy' ⊢
    by_contra hfront
    apply hy'
    by_cases hin : Fin.cons r₀ y' ∈ U
    · -- inside: the integrand is continuous
      have hev : ∀ᶠ r in 𝓝 r₀, (Fin.cons r y' : Fin (M + 1) → ℝ) ∈ U :=
        (continuous_id.finCons continuous_const).continuousAt.preimage_mem_nhds
          (hopen.mem_nhds hin)
      have hc' : ContinuousAt (fun r => pint j φ lo hi F (Fin.cons r y')) r₀ :=
        ContinuousAt.comp (g := pint j φ lo hi F)
          (f := fun r => (Fin.cons r y' : Fin (M + 1) → ℝ)) (x := r₀)
          (hcont.continuousAt (hopen.mem_nhds hin))
          (continuous_id.finCons continuous_const).continuousAt
      show Tendsto _ _ _
      dsimp only
      rw [indicator_of_mem (show y' ∈ sdom j φ lo hi r₀ from hin)]
      refine hc'.tendsto.congr' ?_
      filter_upwards [hev] with r hr
      rw [indicator_of_mem (show y' ∈ sdom j φ lo hi r from hr)]
    · -- outside the closure: the integrand vanishes nearby
      have hncl : Fin.cons r₀ y' ∉ closure U := fun h => hfront ⟨h, by
        rw [hopen.interior_eq]; exact hin⟩
      have hev : ∀ᶠ r in 𝓝 r₀, (Fin.cons r y' : Fin (M + 1) → ℝ) ∉ U := by
        have := (continuous_id.finCons continuous_const).continuousAt.preimage_mem_nhds
          (isClosed_closure.isOpen_compl.mem_nhds hncl)
        filter_upwards [this] with r hr
        exact fun h => hr (subset_closure h)
      show Tendsto _ _ _
      dsimp only
      rw [indicator_of_notMem (show y' ∉ sdom j φ lo hi r₀ from hin)]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with r hr
      rw [indicator_of_notMem (show y' ∉ sdom j φ lo hi r from hr)]

/-- **The fibre integral over a chart is a piece.** -/
theorem fibre_piece_eq (hφ : ContDiffOn ℝ 1 φ (region lo hi))
    (hpos : ∀ y ∈ region lo hi, 0 < fderiv ℝ φ y (Pi.single j 1))
    {Sg : (Fin (M + 1) → ℝ) → (Fin (M + 1) → ℝ)} {W : Set ℝ}
    (hSi : InjOn Sg (region lo hi))
    (hSd : ∀ y ∈ region lo hi, DifferentiableAt ℝ Sg y) (hW : IsOpen W)
    (hSφ : ∀ y ∈ region lo hi, (Sg y 0 ∈ W ∨ φ y ∈ W) → Sg y 0 = φ y)
    {r : ℝ} (hr : r ∈ W) (K : (Fin (M + 1) → ℝ) → ℂ) :
    ∫ x in {x | Fin.cons r x ∈ Sg '' region lo hi}, K (Fin.cons r x) =
      ∫ y' in sdom j φ lo hi r,
        pint j φ lo hi (fun y => ((|(fderiv ℝ Sg y).det| : ℝ) : ℂ) * K (Sg y)) (Fin.cons r y') := by
  rw [fibre_cov hφ hpos hSi hSd hW hSφ hr]
  refine setIntegral_congr_fun (isOpen_sdom hφ hpos r).measurableSet fun y' hy' => ?_
  obtain ⟨h1, -, -⟩ := (straight_props hφ hpos).2.2 _ hy'
  have hφr : φ (straightInv j φ lo hi (Fin.cons r y')) = r := by
    rw [phi_straightInv hφ hpos hy', Fin.cons_zero]
  have h0 : Sg (straightInv j φ lo hi (Fin.cons r y')) 0 = r :=
    (hSφ _ h1 (Or.inr (by rw [hφr]; exact hr))).trans hφr
  have hS : Fin.cons r (smap j φ lo hi Sg r y') = Sg (straightInv j φ lo hi (Fin.cons r y')) := by
    rw [smap]
    nth_rewrite 2 [← Fin.cons_self_tail (Sg (straightInv j φ lo hi (Fin.cons r y')))]
    rw [h0]
  simp only [pint, hS]
  push_cast
  ring

end

end SemialgMoments.Growth1Gen

end
