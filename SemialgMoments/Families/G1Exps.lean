module

public import SemialgMoments.New.MassLoc

/-!
# The exponent claim of the mass bound

`exps_ok`: on a chart where the cut-off parameter is `T = y^a u` with `a ≥ 0` and the density is
`H = y^b v`, if every interval `(0,m)` contains a slab of finite mass, then `b_i ≥ 0` whenever
`a_i = 0` and some `a_j ≠ 0`. This is the claim inside `MassLoc.chart_loc`, extracted.
-/

open MeasureTheory Set Filter Topology
open OAI.NumberTheory.Transcendence Geo
open_orig OAI.NumberTheory.Transcendence.Rect Problem26.ThmZ

@[expose] public section
noncomputable section

open_orig Problem26.TameMassProof Problem26
namespace SemialgMoments.R.MassLoc

variable {N : ℕ}

/-- **The exponent claim.** -/
lemma exps_ok {T H : BoxSpace N → ℝ} {a b : Fin N → ℤ} {u v : BoxSpace N → ℝ}
    (hu : Gate u) (hun : ∀ x ∈ tile, u x ≠ 0) (hTu : ∀ x ∈ box, T x = laur a x * u x)
    (hv : Gate v) (hvn : ∀ x ∈ tile, v x ≠ 0) (hHv : ∀ x ∈ box, H x = laur b x * v x)
    (ha : 0 ≤ a) (hT0 : ∀ y ∈ box, 0 ≤ T y) (hH0 : ∀ y ∈ box, 0 ≤ H y)
    (hgen : ∀ m : ℝ, 0 < m → ∃ α β : ℝ, 0 < α ∧ α < β ∧ β < m ∧
      IntegrableOn (fun y => if α < T y ∧ T y < β then H y else 0) box)
    {j : Fin N} (hj : a j ≠ 0) : ∀ i, a i = 0 → 0 ≤ b i := by
  classical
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
  intro i hai
  have := hb i hai
  have h : (-1 : ℤ) < b i := by exact_mod_cast this
  omega

end SemialgMoments.R.MassLoc

end
