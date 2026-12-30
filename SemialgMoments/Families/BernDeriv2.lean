module

public import SemialgMoments.Families.BernDeriv

/-!
# Uniform convergence of the derivatives of the Bernstein approximation

**`Dj_tendsto`**: for `c` of class `C¹`, the partial derivatives `Dj n c j` of `bern (n+1) c`
converge uniformly on the cube to `∂_j c`.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric Polynomial

namespace SemialgMoments.Families.Bern

open SemialgMoments.ArithVar.VarN SemialgMoments.ArithVar.VarN.TrivChains

variable {N : ℕ}

theorem gp_succ_sub_castSucc {p : ℕ} (n : ℕ) (j : Fin (p + 1)) (ν : Fin (n + 1))
    (k' : Fin p → Fin (n + 2)) :
    gp (n + 1) (Fin.insertNth j ν.succ k') - gp (n + 1) (Fin.insertNth j ν.castSucc k') =
      Pi.single j (1 / ((n : ℝ) + 1)) := by
  rw [gp_insertNth, gp_insertNth]
  funext l
  rcases Fin.eq_self_or_eq_succAbove j l with rfl | ⟨l', rfl⟩
  · simp only [Pi.sub_apply, Fin.insertNth_apply_same, Pi.single_eq_same, Fin.val_succ,
      Fin.val_castSucc]
    push_cast; ring
  · simp [Fin.insertNth_apply_succAbove, Pi.single_apply, Fin.succAbove_ne]

/-- **The derivatives of the Bernstein approximation converge uniformly.** -/
theorem Dj_tendsto {p : ℕ} {c : Cub (p + 1) N} (hc : ContDiff ℝ 1 c) (j : Fin (p + 1)) {ε : ℝ}
    (hε : 0 < ε) : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ u ∈ Icc (0 : ℝ) 1, ∀ x' ∈ cube p,
      ‖Dj n c j u x' - fderiv ℝ c (Fin.insertNth j u x') (Pi.single j 1)‖ ≤ ε := by
  set g : (Fin (p + 1) → ℝ) → (Fin N → ℂ) := fun y => fderiv ℝ c y (Pi.single j 1) with hgdef
  have hDc : Continuous (fderiv ℝ c) := hc.continuous_fderiv one_ne_zero
  have hg : Continuous g := hDc.clm_apply continuous_const
  have hK : IsCompact (cube (p + 1)) := isCompact_Icc
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  set M := 2 * max M₀ 0 with hM
  have hM0 : 0 ≤ M := by positivity
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨δ₁, hδ₁, hδ₁c⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous hDc.continuousOn) (ε / 3) hε3
  obtain ⟨δ₂, hδ₂, hδ₂c⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous hg.continuousOn) (ε / 3) hε3
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (max (1 / δ₁) (3 * M * (4 + p) / (δ₂ ^ 2 * ε)))
  refine ⟨n₀ + 1, fun n hn u hu x' hx' => ?_⟩
  have hn1 : 0 < n := lt_of_lt_of_le (Nat.succ_pos _) hn
  have hnR : (n₀ : ℝ) < n := by exact_mod_cast Nat.lt_of_succ_le hn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  set y := (Fin.insertNth j u x' : Fin (p + 1) → ℝ) with hy
  have hyK : y ∈ cube (p + 1) := insertNth_mem_cube j hu hx'
  -- the weights
  set ι := Fin (n + 1) × (Fin p → Fin (n + 2))
  set w : ι → ℝ := fun i => bw n i.1 u * W (n + 1) i.2 x' with hw
  set P : ι → Fin (p + 1) → ℝ := fun i => gp (n + 1) (Fin.insertNth j i.1.castSucc i.2) with hP
  set v : ι → Fin N → ℂ := fun i => ((n : ℝ) + 1) •
    (c (gp (n + 1) (Fin.insertNth j i.1.succ i.2)) - c (P i)) with hv
  have hDj : Dj n c j u x' = ∑ i, w i • v i := by
    simp only [Dj, hw, hv, hP, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun k' _ => by
      congr 1; ring
  have hw0 : ∀ i, 0 ≤ w i := fun i => mul_nonneg (bw_nonneg n _ hu) (W_nonneg _ _ hx')
  have hw1 : ∑ i, w i = 1 := by
    simp only [hw]
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, sum_W, mul_one, sum_bw]
  have hPK : ∀ i, P i ∈ cube (p + 1) := fun i => gp_mem_cube (n + 1) (Nat.succ_pos _) _
  -- the mean value step
  have hmv : ∀ i, ‖v i - g (P i)‖ ≤ ε / 3 := fun i => by
    set y₀ := P i
    set y₁ := gp (n + 1) (Fin.insertNth j i.1.succ i.2)
    have h01 : y₁ - y₀ = Pi.single j (1 / ((n : ℝ) + 1)) := gp_succ_sub_castSucc n j i.1 i.2
    have hy₁K : y₁ ∈ cube (p + 1) := gp_mem_cube (n + 1) (Nat.succ_pos _) _
    have hnorm : ‖y₁ - y₀‖ = 1 / ((n : ℝ) + 1) := by
      rw [h01, Pi.norm_single, Real.norm_of_nonneg (by positivity)]
    have hsmall : 1 / ((n : ℝ) + 1) < δ₁ := by
      have h1 : 1 / δ₁ < n := (le_max_left _ _).trans_lt hn₀ |>.trans hnR
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hδ₁] at h1
      nlinarith
    have hbound : ∀ z ∈ segment ℝ y₀ y₁, ‖fderiv ℝ c z - fderiv ℝ c y₀‖ ≤ ε / 3 := fun z hz => by
      have hzK : z ∈ cube (p + 1) := (convex_Icc (0 : Fin (p + 1) → ℝ) 1).segment_subset
        (hPK i) hy₁K hz
      have hd : dist z y₀ < δ₁ := by
        rw [segment_eq_image'] at hz
        obtain ⟨t, ht, rfl⟩ := hz
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1, hnorm]
        nlinarith [ht.2, show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
      rw [← dist_eq_norm]; exact (hδ₁c _ hzK _ (hPK i) hd).le
    have hmvi := Convex.norm_image_sub_le_of_norm_fderiv_le'
      (fun z _ => (hc.differentiable one_ne_zero) z) hbound (convex_segment y₀ y₁)
      (left_mem_segment ℝ y₀ y₁) (right_mem_segment ℝ y₀ y₁)
    have hlin : fderiv ℝ c y₀ (y₁ - y₀) = (1 / ((n : ℝ) + 1)) • g y₀ := by
      rw [h01, show (Pi.single j (1 / ((n : ℝ) + 1)) : Fin (p + 1) → ℝ) =
        (1 / ((n : ℝ) + 1)) • Pi.single j 1 by
          funext l; by_cases h : l = j <;> simp [Pi.single_apply, h], map_smul]
    have heq : v i - g y₀ = ((n : ℝ) + 1) • (c y₁ - c y₀ - fderiv ℝ c y₀ (y₁ - y₀)) := by
      rw [hlin, smul_sub, smul_smul]
      simp only [hv]
      rw [show ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1)) = 1 by field_simp, one_smul]
    rw [heq, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc ((n : ℝ) + 1) * ‖c y₁ - c y₀ - fderiv ℝ c y₀ (y₁ - y₀)‖
        ≤ ((n : ℝ) + 1) * (ε / 3 * ‖y₁ - y₀‖) := by gcongr
      _ = ε / 3 := by rw [hnorm]; field_simp
  -- the variance
  have hsq : ∀ i : ι, ∑ l, (P i l - y l) ^ 2 =
      ((i.1 : ℝ) / ((n + 1 : ℕ) : ℝ) - u) ^ 2 + ∑ l', (gp (n + 1) i.2 l' - x' l') ^ 2 := fun i => by
    rw [Fin.sum_univ_succAbove _ j]
    simp only [hP, hy, gp_insertNth, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove,
      Fin.val_castSucc]
  have hV : ∑ i, w i * ∑ l, (P i l - y l) ^ 2 ≤ 4 / n + p / ((n + 1 : ℕ) : ℝ) := by
    simp only [hsq, hw, mul_add, Finset.sum_add_distrib]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    gcongr
    · calc ∑ ν : Fin (n + 1), ∑ k' : Fin p → Fin (n + 2),
            bw n ν u * W (n + 1) k' x' * ((ν : ℝ) / ((n + 1 : ℕ) : ℝ) - u) ^ 2
          = ∑ ν : Fin (n + 1), bw n ν u * ((ν : ℝ) / (n + 1) - u) ^ 2 := by
            refine Finset.sum_congr rfl fun ν _ => ?_
            have e : ∀ k' : Fin p → Fin (n + 2), bw n ν u * W (n + 1) k' x' *
                ((ν : ℝ) / ((n + 1 : ℕ) : ℝ) - u) ^ 2 =
                (bw n ν u * ((ν : ℝ) / (n + 1) - u) ^ 2) * W (n + 1) k' x' := fun k' => by
              push_cast; ring
            simp only [e, ← Finset.mul_sum, sum_W, mul_one]
        _ ≤ 4 / n := var_shift n hn1 hu
    · calc ∑ ν : Fin (n + 1), ∑ k' : Fin p → Fin (n + 2),
            bw n ν u * W (n + 1) k' x' * ∑ l', (gp (n + 1) k' l' - x' l') ^ 2
          = ∑ k' : Fin p → Fin (n + 2), W (n + 1) k' x' * ∑ l', (gp (n + 1) k' l' - x' l') ^ 2 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k' _ => ?_
            have e : ∀ ν : Fin (n + 1), bw n ν u * W (n + 1) k' x' *
                ∑ l', (gp (n + 1) k' l' - x' l') ^ 2 =
                (W (n + 1) k' x' * ∑ l', (gp (n + 1) k' l' - x' l') ^ 2) * bw n ν u := fun ν => by
              ring
            simp only [e, ← Finset.mul_sum, sum_bw, mul_one]
        _ ≤ p / ((n + 1 : ℕ) : ℝ) := var_W (n + 1) (Nat.succ_pos _) hx'
  have hVn : 4 / n + p / ((n + 1 : ℕ) : ℝ) ≤ (4 + p) / n := by
    rw [add_div]; gcongr
    · push_cast; linarith
  -- the concentration estimate
  have hconc := weights_close w P y g hw0 hw1 hε3.le hδ₂ (M := M)
    (fun i => (norm_sub_le _ _).trans (by
      have h1 := (hM₀ _ (hPK i)).trans (le_max_left M₀ 0)
      have h2 := (hM₀ _ hyK).trans (le_max_left M₀ 0)
      rw [hM]; linarith))
    (fun i hd => by rw [← dist_eq_norm]; exact (hδ₂c _ (hPK i) _ hyK hd).le)
  have htail : M * (∑ i, w i * ∑ l, (P i l - y l) ^ 2) / δ₂ ^ 2 ≤ ε / 3 := by
    have h1 : M * (∑ i, w i * ∑ l, (P i l - y l) ^ 2) ≤ M * ((4 + p) / n) :=
      mul_le_mul_of_nonneg_left (hV.trans hVn) hM0
    have h2 : 3 * M * (4 + p) / (δ₂ ^ 2 * ε) < n := (le_max_right _ _).trans_lt hn₀ |>.trans hnR
    rw [div_lt_iff₀ (by positivity)] at h2
    rw [div_le_iff₀ (by positivity)]
    refine h1.trans ?_
    rw [mul_div_assoc', div_le_iff₀ hn']
    nlinarith
  have hsplit : ∑ i, w i • v i - g y = ∑ i, w i • (v i - g (P i)) + (∑ i, w i • g (P i) - g y) := by
    simp only [smul_sub, Finset.sum_sub_distrib]; abel
  rw [hDj, hsplit]
  calc ‖∑ i, w i • (v i - g (P i)) + (∑ i, w i • g (P i) - g y)‖
      ≤ ‖∑ i, w i • (v i - g (P i))‖ + ‖∑ i, w i • g (P i) - g y‖ := norm_add_le _ _
    _ ≤ ε / 3 + (ε / 3 + ε / 3) := by
        gcongr
        · calc ‖∑ i, w i • (v i - g (P i))‖ ≤ ∑ i, w i * ‖v i - g (P i)‖ := by
                refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
                rw [norm_smul, Real.norm_of_nonneg (hw0 i)]
            _ ≤ ∑ i, w i * (ε / 3) :=
                Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hmv i) (hw0 i)
            _ = ε / 3 := by rw [← Finset.sum_mul, hw1, one_mul]
        · exact hconc.trans (by linarith)
    _ = ε := by ring

end SemialgMoments.Families.Bern
