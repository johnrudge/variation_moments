module

public import SemialgMoments.New.ArithVarTwoDefs

/-!
# Polygonal approximation of paths

Elementary facts about `polyPath`, and the approximation of a path in an open subset `U ⊆ ℂ` by a
polygonal path with Gaussian-rational interior vertices, homotopic rel end points inside `U`
(by the straight-line homotopy).
-/

@[expose] public section
noncomputable section

open Set Metric unitInterval

namespace SemialgMoments.ArithVar.Two

lemma clampI_of_le_zero {u : ℝ} (h : u ≤ 0) : clampI u = 0 := by
  unfold clampI; rw [min_eq_left (by linarith)]; exact max_eq_left h

lemma clampI_of_one_le {u : ℝ} (h : 1 ≤ u) : clampI u = 1 := by
  unfold clampI; rw [min_eq_right h]; exact max_eq_right zero_le_one

lemma clampI_of_mem {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : clampI u = u := by
  unfold clampI; rw [min_eq_left h1, max_eq_right h0]

lemma continuous_clampI : Continuous clampI :=
  continuous_const.max (continuous_id.min continuous_const)

/-- On the `i`-th segment `i ≤ N t ≤ i + 1` the polygonal path is affine. -/
theorem polyPath_eq_on_segment (N : ℕ) (v : ℕ → ℂ) {i : ℕ} (hi : i < N) {t : ℝ}
    (h0 : (i : ℝ) ≤ N * t) (h1 : (N : ℝ) * t ≤ i + 1) :
    polyPath N v t = v i + ((N * t - i : ℝ) : ℂ) * (v (i + 1) - v i) := by
  unfold polyPath
  rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_of_lt hi), Finset.sum_range_succ]
  have hA : ∑ j ∈ Finset.range i, (v (j + 1) - v j) * (clampI (N * t - j) : ℂ) =
      ∑ j ∈ Finset.range i, (v (j + 1) - v j) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : (j : ℝ) + 1 ≤ i := by exact_mod_cast Finset.mem_range.1 hj
    rw [clampI_of_one_le (by linarith), Complex.ofReal_one, mul_one]
  have hB : ∑ j ∈ Finset.Ico (i + 1) N, (v (j + 1) - v j) * (clampI (N * t - j) : ℂ) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj' : (i : ℝ) + 1 ≤ j := by exact_mod_cast (Finset.mem_Ico.1 hj).1
    rw [clampI_of_le_zero (by linarith), Complex.ofReal_zero, mul_zero]
  rw [hA, hB, Finset.sum_range_sub, clampI_of_mem (by linarith) (by linarith)]
  ring

theorem continuous_polyPath (N : ℕ) (v : ℕ → ℂ) : Continuous (polyPath N v) := by
  unfold polyPath
  exact continuous_const.add (continuous_finsetSum _ fun i _ => continuous_const.mul
    (Complex.continuous_ofReal.comp (continuous_clampI.comp
      ((continuous_const.mul continuous_id).sub continuous_const))))

theorem polyPath_zero (N : ℕ) (v : ℕ → ℂ) : polyPath N v 0 = v 0 := by
  unfold polyPath
  rw [Finset.sum_eq_zero, add_zero]
  intro i _
  rw [clampI_of_le_zero (by simp), Complex.ofReal_zero, mul_zero]

theorem polyPath_one (N : ℕ) (v : ℕ → ℂ) (hN : 0 < N) : polyPath N v 1 = v N := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  rw [polyPath_eq_on_segment (k + 1) v (Nat.lt_succ_self k) (by push_cast; linarith)
    (by push_cast; linarith)]
  push_cast; ring

/-- On the `i`-th segment the polygonal path lies on the segment `[v i, v (i + 1)]`. -/
theorem polyPath_mem (N : ℕ) (v : ℕ → ℂ) {i : ℕ} (hi : i < N) {t : ℝ}
    (h0 : (i : ℝ) ≤ N * t) (h1 : (N : ℝ) * t ≤ i + 1) :
    polyPath N v t ∈ segment ℝ (v i) (v (i + 1)) := by
  refine ⟨1 - (N * t - i), N * t - i, by linarith, by linarith, by ring, ?_⟩
  rw [polyPath_eq_on_segment N v hi h0 h1, Complex.real_smul, Complex.real_smul]
  push_cast; ring

/-- Every `t ∈ [0, 1]` lies on some segment `i ≤ N t ≤ i + 1`, `i < N`. -/
theorem exists_seg {N : ℕ} (hN : 0 < N) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ i < N, (i : ℝ) ≤ N * t ∧ (N : ℝ) * t ≤ i + 1 := by
  have hNt : 0 ≤ (N : ℝ) * t := by positivity
  by_cases h : (N : ℝ) * t < N
  · exact ⟨⌊(N : ℝ) * t⌋₊, (Nat.floor_lt hNt).2 h, Nat.floor_le hNt,
      (Nat.lt_floor_add_one _).le⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
    refine ⟨k, Nat.lt_succ_self k, ?_, ?_⟩
    · push_cast at h ⊢; nlinarith
    · push_cast; nlinarith

/-- Gaussian rationals are dense in `ℂ`. -/
theorem exists_gauss_near (z : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ a b : ℚ, dist ((a : ℂ) + (b : ℂ) * Complex.I) z < ε := by
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show z.re - ε / 2 < z.re + ε / 2 by linarith)
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show z.im - ε / 2 < z.im + ε / 2 by linarith)
  refine ⟨a, b, ?_⟩
  rw [Complex.dist_eq]
  refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
  have hre : ((a : ℂ) + (b : ℂ) * Complex.I - z).re = a - z.re := by simp
  have him : ((a : ℂ) + (b : ℂ) * Complex.I - z).im = b - z.im := by simp
  rw [hre, him]
  have h1 : |(a : ℝ) - z.re| < ε / 2 := abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
  have h2 : |(b : ℝ) - z.im| < ε / 2 := abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
  linarith

/-- **Polygonal approximation.**  A path in an open set `U ⊆ ℂ` is homotopic rel end points, inside
`U`, to a polygonal path with Gaussian-rational interior vertices. -/
theorem exists_poly_homotopy {U : Set ℂ} (hU : IsOpen U) {γ : unitInterval → ℂ}
    (hγ : Continuous γ) (hγU : ∀ t, γ t ∈ U) :
    ∃ (N : ℕ) (v : ℕ → ℂ), 0 < N ∧ v 0 = γ 0 ∧ v N = γ 1 ∧
      (∀ i, 0 < i → i < N → ∃ a b : ℚ, v i = (a : ℂ) + (b : ℂ) * Complex.I) ∧
      ∃ H : unitInterval × unitInterval → ℂ, Continuous H ∧ (∀ t, H (0, t) = γ t) ∧
        (∀ t, H (1, t) = polyPath N v t) ∧ (∀ s, H (s, 0) = γ 0) ∧ (∀ s, H (s, 1) = γ 1) ∧
        ∀ q, H q ∈ U := by
  obtain ⟨δ, hδ, hδU⟩ :=
    (isCompact_range hγ).exists_thickening_subset_open hU (range_subset_iff.2 hγU)
  have hε : 0 < δ / 2 := by positivity
  obtain ⟨η, hη, hηγ⟩ :=
    Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous hγ) (δ / 2) hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / η)
  have hN0 : (0 : ℝ) < N := lt_trans (by positivity) hN
  have hNpos : 0 < N := by exact_mod_cast hN0
  have hNη : 1 / (N : ℝ) < η := by
    rw [div_lt_iff₀ hN0]; rw [div_lt_iff₀ hη] at hN; linarith
  let pt : ℕ → I := fun i => Set.projIcc 0 1 zero_le_one ((i : ℝ) / N)
  have hpt : ∀ i ≤ N, (pt i : ℝ) = i / N := by
    intro i hi
    simp only [pt]
    rw [Set.projIcc_of_mem]
    refine ⟨by positivity, ?_⟩
    rw [div_le_one hN0]; exact_mod_cast hi
  have hg : ∀ i : ℕ, ∃ z : ℂ, (∃ a b : ℚ, z = (a : ℂ) + (b : ℂ) * Complex.I) ∧
      dist z (γ (pt i)) < δ / 2 := fun i => by
    obtain ⟨a, b, h⟩ := exists_gauss_near (γ (pt i)) hε
    exact ⟨_, ⟨a, b, rfl⟩, h⟩
  choose g hgq hgd using hg
  let v : ℕ → ℂ := fun i => if i = 0 then γ 0 else if i = N then γ 1 else g i
  have hv0 : v 0 = γ 0 := by simp [v]
  have hvN : v N = γ 1 := by simp [v, hNpos.ne']
  have hvd : ∀ i ≤ N, dist (v i) (γ (pt i)) < δ / 2 := by
    intro i hi
    by_cases h0 : i = 0
    · subst h0
      rw [hv0]; apply hηγ
      rw [Subtype.dist_eq, hpt 0 (Nat.zero_le _)]; simp [hη]
    · by_cases hN' : i = N
      · subst hN'
        rw [hvN]; apply hηγ
        rw [Subtype.dist_eq, hpt _ le_rfl, div_self hN0.ne']; simp [hη]
      · simp only [v, h0, hN', ite_false]; exact hgd i
  have hkey : ∀ t : I, dist (polyPath N v t) (γ t) < δ := by
    intro t
    obtain ⟨i, hiN, h0, h1⟩ := exists_seg hNpos t.2.1 t.2.2
    have hd : ∀ j, j ≤ N → (j : ℝ) ≤ N * t + 1 → (N : ℝ) * t ≤ j + 1 →
        dist (v j) (γ t) < δ := by
      intro j hj hj0 hj1
      have h1' : dist (γ (pt j)) (γ t) < δ / 2 := by
        apply hηγ
        rw [Subtype.dist_eq, hpt j hj, Real.dist_eq]
        refine lt_of_le_of_lt ?_ hNη
        have : (j : ℝ) / N - t = (j - N * t) / N := by field_simp
        rw [this, abs_div, abs_of_pos hN0]
        exact (div_le_div_iff_of_pos_right hN0).2 (abs_le.2 ⟨by linarith, by linarith⟩)
      calc dist (v j) (γ t) ≤ dist (v j) (γ (pt j)) + dist (γ (pt j)) (γ t) := dist_triangle _ _ _
        _ < δ / 2 + δ / 2 := add_lt_add (hvd j hj) h1'
        _ = δ := add_halves δ
    have hseg := polyPath_mem N v hiN h0 h1
    have hc := (convex_ball (γ t) δ).segment_subset
      (mem_ball.2 (hd i hiN.le (by linarith) (by linarith)))
      (mem_ball.2 (hd (i + 1) hiN (by push_cast; linarith) (by push_cast; linarith))) hseg
    exact mem_ball.1 hc
  refine ⟨N, v, hNpos, hv0, hvN, ?_, ?_⟩
  · intro i hi0 hiN
    obtain ⟨a, b, h⟩ := hgq i
    refine ⟨a, b, ?_⟩
    simp only [v, hi0.ne', hiN.ne, ite_false]
    exact h
  refine ⟨fun q => γ q.2 + ((q.1 : ℝ) : ℂ) * (polyPath N v q.2 - γ q.2), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hγ.comp continuous_snd).add
      ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul
        (((continuous_polyPath N v).comp (continuous_subtype_val.comp continuous_snd)).sub
          (hγ.comp continuous_snd)))
  · intro t; simp
  · intro t; simp
  · intro s; simp [polyPath_zero, hv0]
  · intro s; simp [polyPath_one N v hNpos, hvN]
  · intro q
    apply hδU
    rw [Metric.mem_thickening_iff]
    refine ⟨γ q.2, mem_range_self _, ?_⟩
    rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg q.1.2.1]
    calc (q.1 : ℝ) * ‖polyPath N v q.2 - γ q.2‖ ≤ 1 * ‖polyPath N v q.2 - γ q.2‖ :=
          mul_le_mul_of_nonneg_right q.1.2.2 (norm_nonneg _)
      _ < δ := by rw [one_mul, ← dist_eq_norm]; exact hkey q.2

end SemialgMoments.ArithVar.Two

