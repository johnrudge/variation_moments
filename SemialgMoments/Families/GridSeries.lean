module

public import SemialgMoments.Families.MonoSeries
public import SemialgMoments.Families.CubeGrid

/-!
# Uniform monomial expansions on a fine grid

A locally analytic weight on the closed cube has, on every cell of a fine enough grid (after
rescaling the cell to the unit cube), an absolutely convergent monomial expansion of radius
`R > 1`.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Finset Metric
open scoped NNReal ENNReal
open OAI.NumberTheory.Transcendence Rect

namespace SemialgMoments.Ana

variable {N : ℕ}

theorem norm_le_one_of_mem_box {x : BoxSpace N} (hx : x ∈ box) : ‖x‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
    rw [Real.norm_eq_abs, abs_of_pos ((mem_box.1 hx) i).1]; exact ((mem_box.1 hx) i).2.le

theorem corner_mem_tile {L : ℕ} (k : Fin N → Fin L) : (fun i => ((k i : ℕ) : ℝ) / L) ∈ tile := by
  refine mem_tile.2 fun i => ⟨by positivity, ?_⟩
  have hL : (0 : ℝ) < L := by have := Fin.pos (k i); exact_mod_cast this
  rw [div_le_one hL]; exact_mod_cast (k i).isLt.le

theorem aff_eq_corner_add {L : ℕ} (k : Fin N → Fin L) (x : BoxSpace N) :
    aff L k x = (fun i => ((k i : ℕ) : ℝ) / L) + (L : ℝ)⁻¹ • x := by
  funext i; simp only [aff, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- **Uniform grid expansions.** -/
theorem anaL_cells {w : BoxSpace N → ℂ} (hw : AnaL w) :
    ∃ L₀ : ℕ, 0 < L₀ ∧ ∀ L, L₀ ≤ L → ∀ k : Fin N → Fin L,
      ∃ a : (Fin N → ℕ) → ℂ, ∃ R : ℝ, 1 < R ∧ Summable (fun γ => ‖a γ‖ * R ^ (∑ i, γ i)) ∧
        ∀ x ∈ box, HasSum (fun γ => a γ * ∏ i, ((x i : ℝ) : ℂ) ^ γ i) (w (aff L k x)) := by
  -- local data at each point
  have loc : ∀ p ∈ (tile : Set (BoxSpace N)), ∃ g : BoxSpace N → ℂ,
      ∃ P : FormalMultilinearSeries ℝ (BoxSpace N) ℂ, ∃ r : ℝ≥0∞, ∃ ρ : ℝ,
        HasFPowerSeriesOnBall g P p r ∧ 0 < ρ ∧ ENNReal.ofReal ρ < r ∧
        ∀ x ∈ tile, dist x p < ρ → w x = g x := by
    intro p hp
    obtain ⟨g, hg, hev⟩ := hw p hp
    obtain ⟨P, r, hP⟩ := hg
    obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhdsWithin_iff.1 hev
    obtain ⟨r0, hr00, hr0r⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hP.r_pos
    have hr00' : (0 : ℝ) < r0 := by exact_mod_cast hr00
    refine ⟨g, P, r, min ε r0, hP, lt_min hε hr00', ?_, fun x hx hd => hεs ⟨?_, hx⟩⟩
    · exact lt_of_le_of_lt (by rw [ENNReal.ofReal_le_iff_le_toReal (by simp)]; simp) hr0r
    · exact mem_ball.2 (lt_of_lt_of_le hd (min_le_left _ _))
  choose! g P r ρ hP hρ0 hρr hwg using loc
  obtain ⟨T, hT⟩ := compact_tile.elim_nhds_subcover (fun p => ball p (ρ p / 4))
    (fun p hp => ball_mem_nhds p (by have := hρ0 p hp; positivity))
  have hTt : ∀ p ∈ T, p ∈ (tile : Set (BoxSpace N)) := by
    intro p hp; exact hT.1 p hp
  have hTne : T.Nonempty := by
    obtain ⟨p, hp⟩ := mem_iUnion₂.1 (hT.2 (box_tile half_box))
    exact ⟨p, hp.1⟩
  obtain ⟨p0, hp0, hmin⟩ := T.exists_min_image ρ hTne
  set ρs := ρ p0
  have hρs : 0 < ρs := hρ0 p0 (hTt p0 hp0)
  set r' : ℝ≥0 := ⟨ρs / 4, (div_pos hρs (by norm_num)).le⟩
  have hr' : (r' : ℝ) = ρs / 4 := rfl
  set s : ℝ := (r' : ℝ) / (N + 1)
  have hs0 : 0 < s := by
    have : (0 : ℝ) < r' := by rw [hr']; positivity
    positivity
  have hsr : s ≤ ρs / 4 := by
    rw [← hr']; exact div_le_self (by positivity) (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
  refine ⟨⌈2 / s⌉₊ + 1, Nat.succ_pos _, fun L hL k => ?_⟩
  have hLpos : (0 : ℝ) < L := by
    have : 0 < L := lt_of_lt_of_le (Nat.succ_pos _) hL; exact_mod_cast this
  have hLs : 2 / s < L := by
    have h1 := Nat.le_ceil (2 / s)
    have h2 : ((⌈2 / s⌉₊ + 1 : ℕ) : ℝ) ≤ L := by exact_mod_cast hL
    push_cast at h2; linarith
  have hsL : 2 < s * L := by rw [div_lt_iff₀ hs0] at hLs; linarith
  set c := fun i => ((k i : ℕ) : ℝ) / L
  have hc := corner_mem_tile k
  obtain ⟨p, hpT, hcp⟩ := mem_iUnion₂.1 (hT.2 hc)
  have hpt := hTt p hpT
  have hρp := hmin p hpT
  have hcp' : ‖c - p‖ < ρ p / 4 := by rw [← dist_eq_norm]; exact mem_ball.1 hcp
  -- re-expand at the corner
  have hnn : ((‖c - p‖₊ : ℝ≥0∞)) = ENNReal.ofReal ‖c - p‖ := by
    rw [ENNReal.ofReal, ← coe_nnnorm, Real.toNNReal_coe]
  have hy0 : (‖c - p‖₊ : ℝ≥0∞) < r p := by
    refine lt_of_le_of_lt ?_ (hρr p hpt)
    rw [hnn]
    exact ENNReal.ofReal_le_ofReal (by linarith [hρ0 p hpt])
  have hP' := (hP p hpt).changeOrigin hy0
  rw [add_sub_cancel] at hP'
  have hr'r : (r' : ℝ≥0∞) < r p - ‖c - p‖₊ := by
    refine lt_tsub_iff_right.2 (lt_of_le_of_lt ?_ (hρr p hpt))
    rw [show ((r' : ℝ≥0∞) + ‖c - p‖₊) = ENNReal.ofReal ((r' : ℝ) + ‖c - p‖) by
      rw [ENNReal.ofReal_add (by positivity) (norm_nonneg _), ENNReal.ofReal_coe_nnreal, hnn]]
    exact ENNReal.ofReal_le_ofReal (by rw [hr']; linarith)
  obtain ⟨a', ha', hexp⟩ := hasFPS_monomial hP' (by
    have : (0 : ℝ) < r' := by rw [hr']; positivity
    exact_mod_cast this) hr'r
  refine ⟨fun γ => a' γ * (((L : ℝ)⁻¹ ^ (∑ i, γ i) : ℝ) : ℂ), s * L, by linarith, ?_, ?_⟩
  · refine ha'.congr fun γ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_assoc, ← mul_pow,
      show (L : ℝ)⁻¹ * (s * L) = s by field_simp]
  · intro x hx
    have hxn := norm_le_one_of_mem_box hx
    have hy : ‖(L : ℝ)⁻¹ • x‖ < s := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have h1 : (L : ℝ)⁻¹ * ‖x‖ ≤ (L : ℝ)⁻¹ :=
        mul_le_of_le_one_right (inv_pos.2 hLpos).le hxn
      have h2 : (L : ℝ)⁻¹ < s := by
        rw [inv_lt_comm₀ hLpos hs0]
        have : s⁻¹ < 2 / s := by
          rw [inv_eq_one_div]; exact div_lt_div_of_pos_right (by norm_num) hs0
        linarith
      linarith
    have h1 := hexp _ hy
    have heq : w (aff L k x) = g p (c + (L : ℝ)⁻¹ • x) := by
      rw [aff_eq_corner_add]
      refine hwg p hpt _ ?_ ?_
      · rw [← aff_eq_corner_add]
        exact box_tile ((cell_subset (by exact_mod_cast hLpos) k)
          ((mem_box_iff_aff (by exact_mod_cast hLpos) k x).1 hx))
      · rw [dist_eq_norm]
        calc ‖c + (L : ℝ)⁻¹ • x - p‖ ≤ ‖(L : ℝ)⁻¹ • x‖ + ‖c - p‖ := by
              rw [show c + (L : ℝ)⁻¹ • x - p = (L : ℝ)⁻¹ • x + (c - p) by abel]
              exact norm_add_le _ _
          _ < ρ p := by linarith
    rw [heq]
    refine h1.congr_fun fun γ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    push_cast
    rw [mul_assoc]
    congr 1
    rw [Finset.prod_congr rfl fun i _ => mul_pow _ _ _, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, mul_comm]

end SemialgMoments.Ana
