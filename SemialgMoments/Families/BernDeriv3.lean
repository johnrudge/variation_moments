module

public import SemialgMoments.Families.BernDeriv2

/-!
# `C¹` convergence of the Bernstein approximation, also after a smooth map

* `fderiv_bern_single`: `∂_j bern (n+1) c = Dj n c j`.
* `partial_tendsto`: for `c` of class `C¹`, `∂_j bern n c → ∂_j c` uniformly on the cube.
* **`comp_partial_tendsto`**: for `π` of class `C¹`, `∂_j (π ∘ bern n c) → ∂_j (π ∘ c)` and
  `π ∘ bern n c → π ∘ c` uniformly on the cube.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric

namespace SemialgMoments.Families.Bern

open SemialgMoments.ArithVar.VarN SemialgMoments.ArithVar.VarN.TrivChains

variable {q N : ℕ}

theorem hasDerivAt_insertNth {p : ℕ} (j : Fin (p + 1)) (x' : Fin p → ℝ) (u : ℝ) :
    HasDerivAt (fun u : ℝ => (Fin.insertNth j u x' : Fin (p + 1) → ℝ)) (Pi.single j 1) u := by
  have e : (fun u : ℝ => (Fin.insertNth j u x' : Fin (p + 1) → ℝ)) =
      fun u => Fin.insertNth j 0 x' + u • Pi.single j 1 := by
    funext u l
    rcases Fin.eq_self_or_eq_succAbove j l with rfl | ⟨l', rfl⟩
    · simp
    · simp [Pi.single_apply, Fin.succAbove_ne]
  rw [e]
  simpa using ((hasDerivAt_id u).smul_const (Pi.single j (1 : ℝ) : Fin (p + 1) → ℝ)).const_add
    (Fin.insertNth j 0 x' : Fin (p + 1) → ℝ)

theorem fderiv_bern_single {p : ℕ} (n : ℕ) (c : Cub (p + 1) N) (j : Fin (p + 1))
    (x : Fin (p + 1) → ℝ) :
    fderiv ℝ (bern (n + 1) c) x (Pi.single j 1) = Dj n c j (x j) (j.removeNth x) := by
  have hL := hasDerivAt_insertNth j (j.removeNth x) (x j)
  have hx : (Fin.insertNth j (x j) (j.removeNth x) : Fin (p + 1) → ℝ) = x :=
    Fin.insertNth_self_removeNth j x
  have h1 : HasDerivAt (fun u => bern (n + 1) c (Fin.insertNth j u (j.removeNth x)))
      (fderiv ℝ (bern (n + 1) c) x (Pi.single j 1)) (x j) := by
    have hd := ((contDiff_bern (n + 1) c).differentiable (by simp) x).hasFDerivAt
    rw [← hx] at hd
    have := hd.comp_hasDerivAt (x j) hL
    rw [hx] at this
    exact this
  exact h1.unique (hasDerivAt_bern_line n c j (x j) (j.removeNth x))

/-- **The partial derivatives of the Bernstein approximation converge uniformly.** -/
theorem partial_tendsto {c : Cub q N} (hc : ContDiff ℝ 1 c) (j : Fin q) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ x ∈ cube q,
      ‖fderiv ℝ (bern n c) x (Pi.single j 1) - fderiv ℝ c x (Pi.single j 1)‖ ≤ ε := by
  cases q with
  | zero => exact j.elim0
  | succ p =>
    obtain ⟨n₀, hn₀⟩ := Dj_tendsto hc j hε
    refine ⟨n₀ + 1, fun n hn x hx => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hx' : j.removeNth x ∈ cube p :=
      ⟨fun l => hx.1 (j.succAbove l), fun l => hx.2 (j.succAbove l)⟩
    have := hn₀ m (by omega) (x j) ⟨hx.1 j, hx.2 j⟩ (j.removeNth x) hx'
    rw [Fin.insertNth_self_removeNth] at this
    rw [fderiv_bern_single]
    exact this

/-- **`C¹` convergence after a smooth map.** -/
theorem comp_partial_tendsto {c : Cub q N} (hc : ContDiff ℝ 1 c)
    {π : (Fin N → ℂ) → (Fin N → ℂ)} (hπ : ContDiff ℝ 1 π) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ x ∈ cube q, ‖π (bern n c x) - π (c x)‖ ≤ ε ∧
      ∀ j : Fin q, ‖fderiv ℝ (π ∘ bern n c) x (Pi.single j 1) -
        fderiv ℝ (π ∘ c) x (Pi.single j 1)‖ ≤ ε := by
  have hK : IsCompact (cube q) := isCompact_Icc
  set K₀ := c '' cube q
  have hK₀ : IsCompact K₀ := hK.image hc.continuous
  have hK₁ : IsCompact (cthickening 1 K₀) := hK₀.cthickening
  have hDπ : Continuous (fderiv ℝ π) := hπ.continuous_fderiv one_ne_zero
  obtain ⟨L₀, hL₀⟩ := hK₁.exists_bound_of_continuousOn hDπ.continuousOn
  set L := max L₀ 0
  have hDc : Continuous (fderiv ℝ c) := hc.continuous_fderiv one_ne_zero
  obtain ⟨B₀, hB₀⟩ := hK.exists_bound_of_continuousOn hDc.continuousOn
  set B := max B₀ 0
  have hε2 : 0 < ε / 2 := half_pos hε
  -- uniform continuity of `π` and of `Dπ` on `K₁`
  obtain ⟨δ₁, hδ₁, hδ₁c⟩ := Metric.uniformContinuousOn_iff.1
    (hK₁.uniformContinuousOn_of_continuous hπ.continuous.continuousOn) ε hε
  obtain ⟨δ₂, hδ₂, hδ₂c⟩ := Metric.uniformContinuousOn_iff.1
    (hK₁.uniformContinuousOn_of_continuous hDπ.continuousOn) (ε / (2 * (B + 2)))
    (by positivity)
  set η := min 1 (min (δ₁ / 2) (δ₂ / 2))
  have hη : 0 < η := lt_min one_pos (lt_min (half_pos hδ₁) (half_pos hδ₂))
  obtain ⟨n₁, -, hn₁⟩ := bern_tendsto hc.continuous.continuousOn hη
  set ζ := min 1 (ε / (2 * (L + 1)))
  have hζ : 0 < ζ := lt_min one_pos (by positivity)
  have hpart : ∀ j : Fin q, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ x ∈ cube q,
      ‖fderiv ℝ (bern n c) x (Pi.single j 1) - fderiv ℝ c x (Pi.single j 1)‖ ≤ ζ :=
    fun j => partial_tendsto hc j hζ
  choose n₂ hn₂ using hpart
  refine ⟨max n₁ (Finset.univ.sup n₂), fun n hn x hx => ?_⟩
  have hn1 : n₁ ≤ n := (le_max_left _ _).trans hn
  have hb := hn₁ n hn1 x hx
  have hcK : c x ∈ cthickening 1 K₀ := self_subset_cthickening _ ⟨x, hx, rfl⟩
  have hbK : bern n c x ∈ cthickening 1 K₀ := by
    refine mem_cthickening_of_dist_le _ (c x) _ _ ⟨x, hx, rfl⟩ ?_
    rw [dist_eq_norm]; exact hb.trans (min_le_left _ _)
  have hbd : dist (bern n c x) (c x) < min δ₁ δ₂ := by
    rw [dist_eq_norm]
    refine lt_of_le_of_lt hb ?_
    refine lt_of_le_of_lt (min_le_right _ _) ?_
    exact min_lt_min (half_lt_self hδ₁) (half_lt_self hδ₂)
  refine ⟨?_, fun j => ?_⟩
  · rw [← dist_eq_norm]
    exact (hδ₁c _ hbK _ hcK (hbd.trans_le (min_le_left _ _))).le
  · have hn2 : n₂ j ≤ n := (Finset.le_sup (Finset.mem_univ j)).trans (le_max_right _ _) |>.trans hn
    have hdj := hn₂ j n hn2 x hx
    have hfb : fderiv ℝ (π ∘ bern n c) x (Pi.single j 1) =
        fderiv ℝ π (bern n c x) (fderiv ℝ (bern n c) x (Pi.single j 1)) := by
      rw [fderiv_comp x ((hπ.differentiable one_ne_zero) _)
        ((contDiff_bern n c).differentiable (by simp) x)]; rfl
    have hfc : fderiv ℝ (π ∘ c) x (Pi.single j 1) =
        fderiv ℝ π (c x) (fderiv ℝ c x (Pi.single j 1)) := by
      rw [fderiv_comp x ((hπ.differentiable one_ne_zero) _) ((hc.differentiable one_ne_zero) x)]
      rfl
    rw [hfb, hfc]
    set db := fderiv ℝ (bern n c) x (Pi.single j 1)
    set dc := fderiv ℝ c x (Pi.single j 1)
    have hdc : ‖dc‖ ≤ B := by
      calc ‖dc‖ ≤ ‖fderiv ℝ c x‖ * ‖(Pi.single j 1 : Fin q → ℝ)‖ := (fderiv ℝ c x).le_opNorm _
        _ ≤ B * 1 := by
            gcongr
            · exact (hB₀ x hx).trans (le_max_left _ _)
            · rw [Pi.norm_single, norm_one]
        _ = B := mul_one B
    have hdb : ‖db‖ ≤ B + 1 := by
      have : ‖db‖ ≤ ‖dc‖ + ‖db - dc‖ := by
        calc ‖db‖ = ‖dc + (db - dc)‖ := by rw [add_sub_cancel]
          _ ≤ _ := norm_add_le _ _
      linarith [hdj.trans (min_le_left _ _)]
    have hDb : ‖fderiv ℝ π (bern n c x) - fderiv ℝ π (c x)‖ ≤ ε / (2 * (B + 2)) := by
      rw [← dist_eq_norm]; exact (hδ₂c _ hbK _ hcK (hbd.trans_le (min_le_right _ _))).le
    have hL : ‖fderiv ℝ π (c x)‖ ≤ L := (hL₀ _ hcK).trans (le_max_left _ _)
    have hsplit : fderiv ℝ π (bern n c x) db - fderiv ℝ π (c x) dc =
        (fderiv ℝ π (bern n c x) - fderiv ℝ π (c x)) db + fderiv ℝ π (c x) (db - dc) := by
      simp only [sub_apply, map_sub]; abel
    rw [hsplit]
    have hB0 : 0 ≤ B := le_max_right _ _
    have hL0 : 0 ≤ L := le_max_right _ _
    calc ‖(fderiv ℝ π (bern n c x) - fderiv ℝ π (c x)) db + fderiv ℝ π (c x) (db - dc)‖
        ≤ ‖fderiv ℝ π (bern n c x) - fderiv ℝ π (c x)‖ * ‖db‖ +
            ‖fderiv ℝ π (c x)‖ * ‖db - dc‖ :=
          (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.le_opNorm _ _)
            (ContinuousLinearMap.le_opNorm _ _))
      _ ≤ ε / (2 * (B + 2)) * (B + 1) + L * (ε / (2 * (L + 1))) := by
          gcongr
          exact hdj.trans (min_le_right _ _)
      _ ≤ ε / 2 + ε / 2 := by
          gcongr
          · rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
          · rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
      _ = ε := by ring

end SemialgMoments.Families.Bern
