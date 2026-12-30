module

public import SemialgMoments.R.ThimbleE1
public import SemialgMoments.R.ThmZMeas
public import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Local integrability of a semialgebraic family near `r = 0⁺`: one chart

Chart-level part of Lemma growth (3). After rectilinearisation, on one chart the cut-off parameter
is `T = y^a u` with `a ≥ 0` and the transported density is `H = y^b v`. The lemma `chart_loc`
says that if every interval `(0, m)` contains a subinterval on which `H` restricted to
`{α < T < β}` is integrable, then there is `κ > 0` such that `H` restricted to `{δ ≤ T < κ}` is
integrable for every `δ > 0`.

The key step is `bad_chart`. Suppose `a_i = 0`, `b_i ≤ -1` and some `a_j > 0`. Then the slab
`{α < T < β}` meets the face `y_i = 0` along a set of positive measure in the other coordinates,
so `H` is not integrable over any such slab with `β` small. Here the measure of
`{s : α < T(…, s, …) < β}` is bounded below by a Lipschitz estimate and the intermediate value
theorem; no coarea formula is needed.
-/

open MeasureTheory Set Filter Topology
open OAI.NumberTheory.Transcendence Geo
open_orig OAI.NumberTheory.Transcendence.Rect Problem26.ThmZ

@[expose] public section
noncomputable section

open_orig Problem26.TameMassProof Problem26
namespace SemialgMoments.R.MassLoc

/-! ## Elementary bounds -/

lemma rpow_ge_min {y l c : ℝ} (hl : 0 < l) (hy : l ≤ y) (hy1 : y ≤ 1) :
    min 1 (l ^ c) ≤ y ^ c := by
  rcases le_or_gt 0 c with hc | hc
  · exact (min_le_right _ _).trans (Real.rpow_le_rpow hl.le hy hc)
  · exact (min_le_left _ _).trans
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (hl.trans_le hy) hy1 hc.le)

lemma rpow_le_max {y l c : ℝ} (hl : 0 < l) (hy : l ≤ y) (hy1 : y ≤ 1) :
    y ^ c ≤ max 1 (l ^ c) := by
  rcases le_or_gt 0 c with hc | hc
  · exact (Real.rpow_le_one (hl.le.trans hy) hy1 hc).trans (le_max_left _ _)
  · exact (Real.rpow_le_rpow_of_nonpos hl hy hc.le).trans (le_max_right _ _)

variable {N : ℕ}

/-- Exponents with the coordinates in `S` removed. -/
def cut (c : Fin N → ℝ) (S : Set (Fin N)) : Fin N → ℝ := fun k => by
  classical exact if k ∈ S then 0 else c k

lemma mono_le_cut (c : Fin N → ℝ) (S : Set (Fin N)) {l : ℝ} (hl : 0 < l) {y : BoxSpace N}
    (hy : y ∈ box) (hS : ∀ k ∈ S, l ≤ y k) :
    mono c y ≤ (∏ k, max 1 (l ^ c k)) * mono (cut c S) y := by
  classical
  unfold mono
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun k _ => Real.rpow_nonneg (box_pos hy k).le _) fun k _ => ?_
  have hyk := (mem_box.mp hy) k
  by_cases hk : k ∈ S
  · simp only [cut, hk, ite_true, Real.rpow_zero, mul_one]
    exact rpow_le_max hl (hS k hk) hyk.2.le
  · simp only [cut, hk, ite_false]
    exact le_mul_of_one_le_left (Real.rpow_nonneg hyk.1.le _) (le_max_left _ _)

lemma mono_ge_cut (c : Fin N → ℝ) (S : Set (Fin N)) {l : ℝ} (hl : 0 < l) {y : BoxSpace N}
    (hy : y ∈ box) (hS : ∀ k ∈ S, l ≤ y k) :
    (∏ k, min 1 (l ^ c k)) * mono (cut c S) y ≤ mono c y := by
  classical
  unfold mono
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun k _ => mul_nonneg (le_min zero_le_one
    (Real.rpow_nonneg hl.le _)) (Real.rpow_nonneg (box_pos hy k).le _)) fun k _ => ?_
  have hyk := (mem_box.mp hy) k
  by_cases hk : k ∈ S
  · simp only [cut, hk, ite_true, Real.rpow_zero, mul_one]
    exact rpow_ge_min hl (hS k hk) hyk.2.le
  · simp only [cut, hk, ite_false]
    exact mul_le_of_le_one_left (Real.rpow_nonneg hyk.1.le _) (min_le_left _ _)

/-- `laur a y ≤ y k` when `a ≥ 0` and `a k ≥ 1`. -/
lemma laur_le_coord {a : Fin N → ℤ} (ha : 0 ≤ a) {k : Fin N} (hk : 1 ≤ a k) {y : BoxSpace N}
    (hy : y ∈ box) : laur a y ≤ y k := by
  rw [laur_eq_mono]
  unfold mono
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  have hyk := (mem_box.mp hy) k
  have h1 : y k ^ (a k : ℝ) ≤ y k := by
    calc y k ^ (a k : ℝ) ≤ y k ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hyk.1 hyk.2.le (by exact_mod_cast hk)
      _ = y k := Real.rpow_one _
  have h2 : ∏ i ∈ Finset.univ.erase k, y i ^ (a i : ℝ) ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ => Real.rpow_nonneg (box_pos hy i).le _) fun i _ =>
      Real.rpow_le_one (box_pos hy i).le ((mem_box.mp hy) i).2.le (by exact_mod_cast ha i)
  calc y k ^ (a k : ℝ) * ∏ i ∈ Finset.univ.erase k, y i ^ (a i : ℝ)
      ≤ y k * 1 := mul_le_mul h1 h2 (Finset.prod_nonneg fun i _ =>
        Real.rpow_nonneg (box_pos hy i).le _) hyk.1.le
    _ = y k := mul_one _

lemma laur_zero_of_coord {a : Fin N → ℤ} {j : Fin N} (hj : a j ≠ 0) {y : BoxSpace N}
    (hy : y j = 0) : laur a y = 0 := by
  unfold laur
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hy]; exact zero_zpow _ hj)

/-! ## Inserting a coordinate -/

variable {M : ℕ}

/-- `s ↦ (y' with s inserted at j)` is 1-Lipschitz. -/
lemma lipschitz_insertNth (j : Fin (M + 1)) (y' : Fin M → ℝ) :
    LipschitzWith 1 (fun s : ℝ => (Fin.insertNth j s y' : Fin (M + 1) → ℝ)) := by
  refine LipschitzWith.of_dist_le_mul fun s t => ?_
  rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
  intro k
  rcases Fin.eq_self_or_eq_succAbove j k with rfl | ⟨k, rfl⟩ <;> simp

lemma insertNth_mem_box {j : Fin (M + 1)} {y' : Fin M → ℝ} (hy' : ∀ k, y' k ∈ Ioo (0:ℝ) 1)
    {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) : (Fin.insertNth j s y' : BoxSpace (M + 1)) ∈ box := by
  rw [mem_box]
  intro k
  rcases Fin.eq_self_or_eq_succAbove j k with rfl | ⟨k, rfl⟩
  · simpa using hs
  · simpa using hy' k

lemma insertNth_mem_tile {j : Fin (M + 1)} {y' : Fin M → ℝ} (hy' : ∀ k, y' k ∈ Ioo (0:ℝ) 1)
    {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : (Fin.insertNth j s y' : BoxSpace (M + 1)) ∈ tile := by
  rw [mem_tile]
  intro k
  rcases Fin.eq_self_or_eq_succAbove j k with rfl | ⟨k, rfl⟩
  · simpa using hs
  · simpa using Ioo_subset_Icc_self (hy' k)

lemma subBox_coords {i' : Fin M} {y' : Fin M → ℝ} (hy' : y' ∈ subBox i') :
    ∀ k, y' k ∈ Ioo (0:ℝ) 1 := fun k => (mem_box.mp (subBox_sub i' hy')) k

lemma insertNth_mem_subBox {j : Fin (M + 1)} {i' : Fin M} {y' : Fin M → ℝ}
    (hy' : y' ∈ subBox i') {s : ℝ} (hs : s ∈ Ioo (1/2 : ℝ) 1) :
    (Fin.insertNth j s y' : BoxSpace (M + 1)) ∈ subBox (j.succAbove i') := by
  intro k _
  rcases Fin.eq_self_or_eq_succAbove j k with rfl | ⟨k, rfl⟩
  · have : k ≠ k.succAbove i' := (Fin.succAbove_ne k i').symm
    simpa [this] using hs
  · have h := hy' k (mem_univ _)
    by_cases hk : k = i'
    · subst hk; simpa using h
    · have : j.succAbove k ≠ j.succAbove i' := fun e => hk (Fin.succAbove_right_injective e)
      simp only [hk, ite_false] at h
      simpa [this] using h

/-! ## The bad chart -/

/-- **The bad case cannot occur.** Let `f` be continuous and Lipschitz on the closed cube,
vanishing on the face `y_j = 0`, with `f ≤ y_j U` and `f ≥ m` on the sub-box of `i = j.succAbove i'`.
If `H ≥ c₀ y_i^{b}` where the other coordinates are bounded below, and `H` restricted to
`{α < f < β}` has finite integral for some `0 < α < β < m`, then `b > -1`. -/
lemma bad_chart {f H : BoxSpace (M + 1) → ℝ} {j : Fin (M + 1)} {i' : Fin M} {L : NNReal}
    (hfc : ContinuousOn f tile) (hL : LipschitzOnWith L f tile)
    (hf0 : ∀ y ∈ tile, y j = 0 → f y = 0)
    {U m α β c₀ bi : ℝ} (hU : 0 < U) (hfU : ∀ y ∈ box, f y ≤ y j * U)
    (hfm : ∀ y ∈ subBox (j.succAbove i'), m ≤ f y) (hc₀ : 0 < c₀)
    (hH : ∀ y ∈ box, (∀ k, k ≠ j.succAbove i' → min (1/2) (α / U) ≤ y k) →
      c₀ * y (j.succAbove i') ^ bi ≤ H y)
    (hα : 0 < α) (hαβ : α < β) (hβm : β < m)
    (hint : ∫⁻ y in box, ENNReal.ofReal (if α < f y ∧ f y < β then H y else 0) ≠ ⊤) :
    -1 < bi := by
  classical
  set i := j.succAbove i' with hi
  have hij : i ≠ j := Fin.succAbove_ne j i'
  set l := min (1/2 : ℝ) (α / U) with hl
  have hl0 : 0 < l := lt_min (by norm_num) (div_pos hα hU)
  let ins : ℝ → (Fin M → ℝ) → BoxSpace (M + 1) := fun s y' => Fin.insertNth j s y'
  let pr : BoxSpace (M + 1) → (Fin M → ℝ) := fun y k => y (j.succAbove k)
  have hpr : Measurable pr := measurable_pi_iff.2 fun k => measurable_pi_apply _
  -- the set where the lower bound is used
  let A : Set (BoxSpace (M + 1)) := (box ∩ f ⁻¹' Ioo α β) ∩ ({y | y j < 3/4} ∩ pr ⁻¹' subBox i')
  have hAm : MeasurableSet A := by
    refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
    · exact ((hfc.mono box_tile).isOpen_inter_preimage open_box isOpen_Ioo).measurableSet
    · exact measurableSet_lt (measurable_pi_apply j) measurable_const
    · exact hpr (measurableSet_subBox i')
  let Φ : BoxSpace (M + 1) → ENNReal := A.indicator fun y => ENNReal.ofReal (c₀ * y i ^ bi)
  have hΦm : Measurable Φ :=
    (show Measurable fun y : BoxSpace (M + 1) => ENNReal.ofReal (c₀ * y i ^ bi) by fun_prop).indicator
      hAm
  -- `Φ` is below the integrand
  have hle : ∀ y, Φ y ≤ (box : Set (BoxSpace (M + 1))).indicator
      (fun y => ENNReal.ofReal (if α < f y ∧ f y < β then H y else 0)) y := by
    intro y
    by_cases hy : y ∈ A
    · obtain ⟨⟨hyb, hyf⟩, hyj, hyp⟩ := hy
      simp only [Φ, indicator_of_mem (show y ∈ A from ⟨⟨hyb, hyf⟩, hyj, hyp⟩),
        indicator_of_mem hyb, hyf.1, hyf.2, and_self, ite_true]
      refine ENNReal.ofReal_le_ofReal (hH y hyb fun k hk => ?_)
      rcases Fin.eq_self_or_eq_succAbove j k with hkj | ⟨k, rfl⟩
      · rw [hkj]
        have h1 : α < y j * U := hyf.1.trans_le (hfU y hyb)
        have h2 : α / U < y j := by rw [div_lt_iff₀ hU]; exact h1
        exact (min_le_right _ _).trans h2.le
      · have hk' : k ≠ i' := fun e => hk (by rw [e])
        have h := hyp k (mem_univ _)
        simp only [hk', ite_false, mem_Ioo] at h
        exact (min_le_left _ _).trans h.1.le
    · simp only [Φ, indicator_of_notMem hy]
      exact zero_le
  have hfin : ∫⁻ y, Φ y < ⊤ := by
    refine (lintegral_mono hle).trans_lt ?_
    rw [lintegral_indicator open_box.measurableSet]
    exact lt_top_iff_ne_top.mpr hint
  -- Fubini in the coordinate `j`
  have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (M + 1) => ℝ) j).symm
  have hfub : ∫⁻ y, Φ y = ∫⁻ y', ∫⁻ s, Φ (ins s y') := by
    rw [← hmp.lintegral_comp hΦm, Measure.volume_eq_prod ℝ (Fin M → ℝ),
      lintegral_prod_symm (fun z => Φ ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) j).symm z))
        ((hΦm.comp hmp.measurable).aemeasurable)]
    rfl
  -- the inner integral
  have hinner : ∀ y' ∈ subBox i', ENNReal.ofReal (c₀ * y' i' ^ bi) * ENNReal.ofReal (β - α) ≤
      L * ∫⁻ s, Φ (ins s y') := by
    intro y' hy'
    have hco := subBox_coords hy'
    let g : ℝ → ℝ := fun s => f (ins s y')
    have hmaps : MapsTo (fun s => ins s y') (Icc 0 1) tile := fun s hs =>
      insertNth_mem_tile hco hs
    have hgc : ContinuousOn g (Icc 0 1) :=
      hfc.comp (lipschitz_insertNth j y').continuous.continuousOn hmaps
    have hgL : LipschitzOnWith (L * 1) g (Icc 0 1) :=
      hL.comp (lipschitz_insertNth j y').lipschitzOnWith hmaps
    let E : Set ℝ := Ioo 0 (3/4) ∩ g ⁻¹' Ioo α β
    have hEsub : E ⊆ Icc 0 1 := fun s hs => ⟨hs.1.1.le, by linarith [hs.1.2]⟩
    have hEm : MeasurableSet E :=
      ((hgc.mono fun s hs => ⟨hs.1.le, by linarith [hs.2]⟩).isOpen_inter_preimage isOpen_Ioo
        isOpen_Ioo).measurableSet
    -- `Ioo α β ⊆ g '' E`
    have hg0 : g 0 = 0 := hf0 _ (hmaps ⟨le_rfl, zero_le_one⟩) (by simp [ins])
    have hg34 : m ≤ g (3/4) := hfm _ (insertNth_mem_subBox hy' ⟨by norm_num, by norm_num⟩)
    have himg : Ioo α β ⊆ g '' E := by
      intro c hc
      obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 3/4 by norm_num)
        (hgc.mono fun s hs => ⟨hs.1, by linarith [hs.2]⟩)
        (show c ∈ Icc (g 0) (g (3/4)) from ⟨by rw [hg0]; linarith [hc.1],
          by linarith [hc.2]⟩)
      refine ⟨s, ⟨⟨?_, ?_⟩, by rw [mem_preimage, hgs]; exact hc⟩, hgs⟩
      · rcases eq_or_lt_of_le hs.1 with h | h
        · rw [← h, hg0] at hgs; linarith [hc.1]
        · exact h
      · rcases eq_or_lt_of_le hs.2 with h | h
        · rw [h] at hgs; linarith [hc.2]
        · exact h
    have hvol : ENNReal.ofReal (β - α) ≤ L * volume E := by
      calc ENNReal.ofReal (β - α) = volume (Ioo α β) := (Real.volume_Ioo).symm
        _ ≤ volume (g '' E) := measure_mono himg
        _ = μH[1] (g '' E) := by rw [hausdorffMeasure_real]
        _ ≤ ((L * 1 : NNReal) : ENNReal) ^ (1 : ℝ) * μH[1] E :=
          (hgL.mono hEsub).hausdorffMeasure_image_le zero_le_one
        _ = L * volume E := by
          rw [hausdorffMeasure_real, ENNReal.rpow_one, mul_one]
    -- `Φ (ins s y')` is the indicator of `E`
    have hΦE : ∀ s, E.indicator (fun _ => ENNReal.ofReal (c₀ * y' i' ^ bi)) s ≤ Φ (ins s y') := by
      intro s
      by_cases hs : s ∈ E
      · have hmem : ins s y' ∈ A := by
          refine ⟨⟨insertNth_mem_box hco ⟨hs.1.1, by linarith [hs.1.2]⟩, hs.2⟩, ?_, ?_⟩
          · simp only [mem_ofPred_eq, ins, Fin.insertNth_apply_same]; exact hs.1.2
          · simpa [pr, ins] using hy'
        simp only [indicator_of_mem hs, Φ, indicator_of_mem hmem]
        simp [ins, hi]
      · simp only [indicator_of_notMem hs]; exact zero_le
    calc ENNReal.ofReal (c₀ * y' i' ^ bi) * ENNReal.ofReal (β - α)
        ≤ ENNReal.ofReal (c₀ * y' i' ^ bi) * (L * volume E) := mul_le_mul_right hvol _
      _ = L * (ENNReal.ofReal (c₀ * y' i' ^ bi) * volume E) := by ring
      _ = L * ∫⁻ s, E.indicator (fun _ => ENNReal.ofReal (c₀ * y' i' ^ bi)) s := by
          rw [lintegral_indicator_const hEm]
      _ ≤ L * ∫⁻ s, Φ (ins s y') := mul_le_mul_right (lintegral_mono hΦE) _
  -- the integral over the sub-box is finite
  have hsub : ∫⁻ y' in subBox i', ENNReal.ofReal (c₀ * y' i' ^ bi) * ENNReal.ofReal (β - α) < ⊤ := by
    calc ∫⁻ y' in subBox i', ENNReal.ofReal (c₀ * y' i' ^ bi) * ENNReal.ofReal (β - α)
        ≤ ∫⁻ y' in subBox i', L * ∫⁻ s, Φ (ins s y') := setLIntegral_mono'
          (measurableSet_subBox i') hinner
      _ ≤ ∫⁻ y', L * ∫⁻ s, Φ (ins s y') := setLIntegral_le_lintegral _ _
      _ = L * ∫⁻ y, Φ y := by
          rw [hfub, lintegral_const_mul']
          exact ENNReal.coe_ne_top
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.coe_lt_top hfin
  -- conclude with the one-dimensional criterion
  have hconst : 0 < c₀ * (β - α) := mul_pos hc₀ (by linarith)
  let c' : Fin M → ℝ := fun k => if k = i' then bi else 0
  have hmono : ∀ y', mono c' y' = y' i' ^ bi := by
    intro y'
    unfold mono
    rw [Finset.prod_eq_single i' (fun k _ hk => by simp [c', hk]) (by simp)]
    simp [c']
  have hint' : IntegrableOn (fun y' => mono c' y' * (fun _ => (1:ℝ)) y') (subBox i') := by
    refine ⟨((measurable_mono c').mul measurable_const).aestronglyMeasurable, ?_⟩
    have hnn : ∀ᵐ y' ∂(volume.restrict (subBox i')), 0 ≤ mono c' y' * 1 := by
      filter_upwards [ae_restrict_mem (measurableSet_subBox i')] with y' hy'
      rw [mul_one]; exact (mono_pos c' (subBox_sub i' hy')).le
    rw [hasFiniteIntegral_iff_ofReal hnn]
    have : ∀ y' ∈ subBox i', ENNReal.ofReal (mono c' y' * 1) =
        ENNReal.ofReal (c₀ * (β - α))⁻¹ *
          (ENNReal.ofReal (c₀ * y' i' ^ bi) * ENNReal.ofReal (β - α)) := by
      intro y' hy'
      have hp : 0 ≤ y' i' ^ bi := Real.rpow_nonneg (subBox_coords hy' i').1.le _
      rw [← ENNReal.ofReal_mul (mul_nonneg hc₀.le hp), ← ENNReal.ofReal_mul (inv_nonneg.2 hconst.le),
        mul_one, hmono]
      congr 1
      have : β - α ≠ 0 := by linarith
      field_simp
    rw [setLIntegral_congr_fun (measurableSet_subBox i') this, lintegral_const_mul' _ _
      ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hsub
  have := neg_one_lt_of_integrableOn_sub (K := fun _ => (1:ℝ)) one_pos
    (fun _ _ => by simp) i' hint'
  simpa [c'] using this

/-! ## One chart -/

variable {N : ℕ}

lemma mono_cut_ne (c : Fin N → ℝ) (i : Fin N) (y : BoxSpace N) :
    mono (cut c {k | k ≠ i}) y = y i ^ c i := by
  classical
  unfold mono
  rw [Finset.prod_eq_single i (fun k _ hk => by simp [cut, hk]) (by simp)]
  simp [cut]

lemma convex_tile : Convex ℝ (tile : Set (BoxSpace N)) :=
  convex_pi fun _ _ => convex_Icc (0:ℝ) 1

/-- **One chart.** `T = y^a u` is the cut-off parameter and `H = y^b v` the density. If every
interval `(0, m)` contains a slab of finite mass, then all slabs `[δ, κ)` have finite mass for some
`κ > 0`. -/
lemma chart_loc {T H : BoxSpace N → ℝ} {ρ : ℝ} (hT : Ready T) (hH : Ready H)
    (hT0 : ∀ y ∈ box, 0 ≤ T y) (hTb : ∀ y ∈ box, T y ≤ ρ) (hH0 : ∀ y ∈ box, 0 ≤ H y)
    (hTm : Measurable T) (hHm : Measurable H)
    (hgen : ∀ m : ℝ, 0 < m → ∃ α β : ℝ, 0 < α ∧ α < β ∧ β < m ∧
      IntegrableOn (fun y => if α < T y ∧ T y < β then H y else 0) box) :
    ∃ κ > 0, ∀ δ : ℝ, 0 < δ →
      IntegrableOn (fun y => if δ ≤ T y ∧ T y < κ then H y else 0) box := by
  classical
  rcases hH with hH0' | ⟨b, v, hv, hvn, hHv⟩
  · refine ⟨1, one_pos, fun δ _ => ?_⟩
    exact (integrableOn_zero (μ := volume) (s := (box : Set (BoxSpace N)))).congr_fun
      (fun y hy => by simp [hH0' y hy]) open_box.measurableSet
  rcases hT with hT0' | ⟨a, u, hu, hun, hTu⟩
  · refine ⟨1, one_pos, fun δ hδ => ?_⟩
    exact (integrableOn_zero (μ := volume) (s := (box : Set (BoxSpace N)))).congr_fun
      (fun y hy => by
        have : ¬ (δ ≤ T y ∧ T y < 1) := fun h => by linarith [h.1, hT0' y hy]
        simp [this]) open_box.measurableSet
  have ha : 0 ≤ a := by
    by_contra hd
    exact ((show Order a T from ⟨u, hu, hun, hTu⟩).pole hd).unbdd ρ fun y hy => by
      rw [abs_of_nonneg (hT0 y hy)]; exact hTb y hy
  obtain ⟨κu, hκu, hlu⟩ := hu.lower hun
  obtain ⟨κv, hκv, hlv⟩ := hv.lower hvn
  obtain ⟨Cu, hCu⟩ := hu.bdd
  obtain ⟨Cv, hCv⟩ := hv.bdd
  have upos : ∀ y ∈ box, κu ≤ u y := by
    intro y hy
    have h1 := hT0 y hy
    rw [hTu y hy] at h1
    have hu0 : 0 ≤ u y := nonneg_of_mul_nonneg_right (by linarith) (laur_pos a hy)
    have := hlu y (box_tile hy)
    rwa [abs_of_nonneg hu0] at this
  have vpos : ∀ y ∈ box, κv ≤ v y := by
    intro y hy
    have h1 := hH0 y hy
    rw [hHv y hy] at h1
    have hv0 : 0 ≤ v y := nonneg_of_mul_nonneg_right (by linarith) (laur_pos b hy)
    have := hlv y (box_tile hy)
    rwa [abs_of_nonneg hv0] at this
  set U := max Cu 1 with hUdef
  have hU : 0 < U := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hfU : ∀ y ∈ box, ∀ k, 1 ≤ a k → laur a y * u y ≤ y k * U := by
    intro y hy k hk
    have hu' : u y ≤ U := (le_abs_self _).trans ((hCu y (box_tile hy)).trans (le_max_left _ _))
    exact mul_le_mul (laur_le_coord ha hk hy) hu' (hκu.le.trans (upos y hy)) (box_pos hy k).le
  by_cases hA : ∀ k, a k = 0
  · refine ⟨κu, hκu, fun δ hδ => ?_⟩
    refine (integrableOn_zero (μ := volume) (s := (box : Set (BoxSpace N)))).congr_fun
      (fun y hy => ?_) open_box.measurableSet
    have h1 : laur a y = 1 := by simp [laur, hA]
    have : ¬ (δ ≤ T y ∧ T y < κu) := fun h => by
      rw [hTu y hy, h1, one_mul] at h
      linarith [upos y hy, h.2]
    simp [this]
  push Not at hA
  obtain ⟨j, hj⟩ := hA
  have hj1 : 1 ≤ a j := by have h0 : (0:ℤ) ≤ a j := ha j; omega
  -- exponents `b_i > -1` where `a_i = 0`
  have hb : ∀ i, a i = 0 → -1 < (b i : ℝ) := by
    intro i hai
    have hij : i ≠ j := fun e => hj (e ▸ hai)
    cases N with
    | zero => exact i.elim0
    | succ M =>
    obtain ⟨i', hi'⟩ := Fin.exists_succAbove_eq hij
    subst hi'
    set m := (∏ k, (1/2 : ℝ) ^ a k) * κu with hm_def
    have hm : 0 < m := mul_pos (Finset.prod_pos fun k _ => zpow_pos (by norm_num) _) hκu
    obtain ⟨α, β, hα, hαβ, hβm, hint⟩ := hgen m hm
    have hfG : Gate (fun y => laur a y * u y) := (laur_gate ha).mul hu
    obtain ⟨L, hL⟩ := hfG.smooth.exists_lipschitzOnWith (by simp) convex_tile compact_tile
    set l := min (1/2 : ℝ) (α / U) with hl
    have hl0 : 0 < l := lt_min (by norm_num) (div_pos hα hU)
    set c₀ := κv * ∏ k, min 1 (l ^ (b k : ℝ)) with hc₀_def
    have hc₀ : 0 < c₀ := mul_pos hκv (Finset.prod_pos fun k _ =>
      lt_min one_pos (Real.rpow_pos_of_pos hl0 _))
    refine bad_chart (f := fun y => laur a y * u y) (H := H) (L := L) (U := U) (m := m)
      (c₀ := c₀) hfG.cont hL (fun y _ hy => by
        simp only [laur_zero_of_coord hj hy, zero_mul]) hU
      (fun y hy => hfU y hy j hj1)
      (fun y hy => mul_le_mul (laur_lower ha hai hy) (upos y (subBox_sub _ hy)) hκu.le
        (laur_pos a (subBox_sub _ hy)).le) hc₀ ?_ hα hαβ hβm ?_
    · intro y hy hk
      rw [hHv y hy, laur_eq_mono]
      have h1 := mono_ge_cut (fun k => (b k : ℝ)) {k | k ≠ j.succAbove i'} hl0 hy hk
      rw [mono_cut_ne] at h1
      have h2 := vpos y hy
      calc c₀ * y (j.succAbove i') ^ (b (j.succAbove i') : ℝ)
          = κv * ((∏ k, min 1 (l ^ (b k : ℝ))) * y (j.succAbove i') ^ (b (j.succAbove i') : ℝ)) :=
            by rw [hc₀_def]; ring
        _ ≤ v y * mono (fun k => (b k : ℝ)) y :=
            mul_le_mul h2 h1 (mul_nonneg (Finset.prod_nonneg fun k _ =>
              le_min zero_le_one (Real.rpow_nonneg hl0.le _))
              (Real.rpow_nonneg (box_pos hy _).le _)) (hκv.le.trans h2)
        _ = mono (fun k => (b k : ℝ)) y * v y := mul_comm _ _
    · have hint' : IntegrableOn (fun y => if α < laur a y * u y ∧ laur a y * u y < β then H y
          else 0) box :=
        hint.congr_fun (fun y hy => by simp only [hTu y hy]) open_box.measurableSet
      exact (Integrable.lintegral_lt_top hint').ne
  -- integrability on every slab
  refine ⟨1, one_pos, fun δ hδ => ?_⟩
  set l := δ / U with hl
  have hl0 : 0 < l := div_pos hδ hU
  set S : Set (Fin N) := {k | a k ≠ 0}
  set c := cut (fun k => (b k : ℝ)) S
  have hc : ∀ k, -1 < c k := by
    intro k
    by_cases hk : k ∈ S
    · simp [c, cut, hk]
    · have hk' : a k = 0 := by simpa [S] using hk
      simpa [c, cut, hk] using hb k hk'
  set C := max Cv 0 * ∏ k, max 1 (l ^ (b k : ℝ))
  have hC : 0 ≤ C := mul_nonneg (le_max_right _ _) (Finset.prod_nonneg fun k _ =>
    zero_le_one.trans (le_max_left _ _))
  refine Integrable.mono' ((integrableOn_mono hc).const_mul C) ?_ ?_
  · exact (hHm.ite ((measurableSet_le measurable_const hTm).inter
      (measurableSet_lt hTm measurable_const)) measurable_const).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem open_box.measurableSet] with y hy
    by_cases hc' : δ ≤ T y ∧ T y < 1
    · simp only [hc', and_self, ite_true]
      rw [Real.norm_eq_abs, abs_of_nonneg (hH0 y hy), hHv y hy, laur_eq_mono]
      have hS : ∀ k ∈ S, l ≤ y k := by
        intro k hk
        have hk1 : 1 ≤ a k := by have h0 : (0:ℤ) ≤ a k := ha k; have : a k ≠ 0 := hk; omega
        have h1 : δ ≤ y k * U := hc'.1.trans ((hTu y hy).le.trans (hfU y hy k hk1))
        rw [hl, div_le_iff₀ hU]; exact h1
      have h1 := mono_le_cut (fun k => (b k : ℝ)) S hl0 hy hS
      have h2 : v y ≤ max Cv 0 :=
        (le_abs_self _).trans ((hCv y (box_tile hy)).trans (le_max_left _ _))
      have hm0 : 0 ≤ mono (fun k => (b k : ℝ)) y := (mono_pos _ hy).le
      calc mono (fun k => (b k : ℝ)) y * v y ≤ mono (fun k => (b k : ℝ)) y * max Cv 0 :=
            mul_le_mul_of_nonneg_left h2 hm0
        _ ≤ ((∏ k, max 1 (l ^ (b k : ℝ))) * mono c y) * max Cv 0 :=
            mul_le_mul_of_nonneg_right h1 (le_max_right _ _)
        _ = C * mono c y := by ring
    · simp only [hc', ite_false, norm_zero]
      exact mul_nonneg hC (mono_pos c hy).le

end SemialgMoments.R.MassLoc

end
