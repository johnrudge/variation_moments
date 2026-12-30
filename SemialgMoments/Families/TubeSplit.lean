module

public import SemialgMoments.Families.TubeOps

/-!
# Splitting a null-homology near a fibre

**`exists_near_cycle`**: if `Z = ∂e + d` (with `e` in `Y`, `d` in `D`) avoids the fibres near `s`,
then for all small `ρ` and every `η > 0`, `Z` is tube-equivalent to a cycle `W = ∂e_near` whose
cubes lie in a fixed compact `K ⊆ Y` and in `U⁻¹(B(s, ρ))`, oscillate by less than `η` under `U`,
and either lie in `D` or avoid `U⁻¹(B̄(s, ρ/2))`.

The proof subdivides `e` (periods of `Z` are unchanged, `per_Sd_iter`) until every cube has
`U`-oscillation `< min(η, ρ/2)`, and keeps the cubes meeting `U⁻¹(B̄(s, ρ/2))`.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric MeasureTheory

namespace SemialgMoments.ArithVar.VarN.TubeOps

open CubeDatum TrivChains LerayCalc RayTop

variable {q N : ℕ}

theorem dist_cell_le {k : ℕ} {j : Fin q → ℕ} {x x' : Fin q → ℝ} (hx : x ∈ cube q)
    (hx' : x' ∈ cube q) : dist (cell k j x) (cell k j x') ≤ 1 / 2 ^ k := by
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  refine (dist_pi_le_iff (by positivity)).2 fun i => ?_
  rw [Real.dist_eq]
  simp only [cell]
  rw [← sub_div, abs_div, abs_of_pos h2, div_le_div_iff_of_pos_right h2, add_sub_add_left_eq_sub]
  have := hx.1 i; have := hx.2 i; have := hx'.1 i; have := hx'.2 i
  simp only [Pi.zero_apply, Pi.one_apply] at *
  rw [abs_le]; constructor <;> linarith

/-- **Small cells**: the cells of a fine subdivision have small oscillation. -/
theorem eventually_osc_cell {c : Cub q N} (hc : Continuous c) {f : (Fin N → ℂ) → ℂ}
    (hf : Continuous f) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k in atTop, ∀ j : Fin q → ℕ, (∀ i, j i < 2 ^ k) → ∀ x ∈ cube q, ∀ x' ∈ cube q,
      dist (f (c (cell k j x))) (f (c (cell k j x'))) < η := by
  have hu := (TrivPer.isCompact_cube q).uniformContinuousOn_of_continuous
    (hf.comp hc).continuousOn
  obtain ⟨δ, hδ, hδu⟩ := Metric.uniformContinuousOn_iff.1 hu η hη
  have ht : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  filter_upwards [ht.eventually (gt_mem_nhds hδ)] with k hk j hj x hx x' hx'
  refine hδu _ (cell_mem_cube hj hx) _ (cell_mem_cube hj hx') ?_
  calc dist (cell k j x) (cell k j x') ≤ 1 / 2 ^ k := dist_cell_le hx hx'
    _ = (1 / 2) ^ k := by rw [one_div_pow]
    _ < δ := hk

theorem mem_image_of_face {q N : ℕ} {c : Cub (q + 1) N} {i : Fin (q + 1)} {b : Bool}
    {x : Fin q → ℝ} (hx : x ∈ cube q) : ∃ x' ∈ cube (q + 1), face i (ev b) c x = c x' := by
  refine ⟨Fin.insertNth i (ev b) x, ?_, rfl⟩
  have hb : ev b ∈ Icc (0 : ℝ) 1 := by cases b <;> simp [ev]
  refine ⟨fun l => ?_, fun l => ?_⟩ <;>
  · refine Fin.succAboveCases i ?_ (fun l' => ?_) l
    · simp only [Fin.insertNth_apply_same]; first | exact hb.1 | exact hb.2
    · simp only [Fin.insertNth_apply_succAbove]; first | exact hx.1 l' | exact hx.2 l'

variable (𝔇 : CubeDatum)

/-- The data of a near cycle. -/
structure NearCycle (s : ℂ) (ρ η : ℝ) (K : Set (Fin 𝔇.N → ℂ)) (W : Chain (𝔇.q + 1) 𝔇.N) :
    Prop where
  cycle : bdry W = 0
  smooth : ∀ c ∈ W.support, ContDiff ℝ (⊤ : ℕ∞) c
  memK : ∀ c ∈ W.support, ∀ x ∈ cube (𝔇.q + 1), c x ∈ K
  near : ∀ c ∈ W.support, ∀ x ∈ cube (𝔇.q + 1), dist (MvPolynomial.eval (c x) 𝔇.U) s < ρ
  osc : ∀ c ∈ W.support, ∀ x ∈ cube (𝔇.q + 1), ∀ x' ∈ cube (𝔇.q + 1),
    dist (MvPolynomial.eval (c x) 𝔇.U) (MvPolynomial.eval (c x') 𝔇.U) < η
  split : ∀ c ∈ W.support, (∀ x ∈ cube (𝔇.q + 1), c x ∈ 𝔇.D) ∨
    ∀ x ∈ cube (𝔇.q + 1), ρ / 2 < dist (MvPolynomial.eval (c x) 𝔇.U) s

variable {𝔇}

theorem continuous_evalU : Continuous fun y : Fin 𝔇.N → ℂ => MvPolynomial.eval y 𝔇.U :=
  MvPolynomial.continuous_eval _

/-- **Splitting.** -/
theorem exists_near_cycle {s : ℂ} {Z : Chain (𝔇.q + 1) 𝔇.N} (hav : 𝔇.Avoids Z s)
    (hZs : ∀ c ∈ Z.support, ContDiff ℝ (⊤ : ℕ∞) c)
    {e : Chain (𝔇.q + 2) 𝔇.N} {d : Chain (𝔇.q + 1) 𝔇.N} (he : SuppIn e 𝔇.Y)
    (hd : SuppIn d 𝔇.D) (hZe : Z = bdry e + d) :
    ∃ K : Set (Fin 𝔇.N → ℂ), IsCompact K ∧ K ⊆ 𝔇.Y ∧ ∃ ρ₀ > 0, ∀ ρ ∈ Ioc 0 ρ₀, ∀ η > 0,
      ∃ W, NearCycle 𝔇 s ρ η K W ∧ TEq 𝔇 s Z W := by
  classical
  set K : Set (Fin 𝔇.N → ℂ) := ⋃ c ∈ e.support, c '' cube (𝔇.q + 2) with hK
  have hKc : IsCompact K := (e.support.finite_toSet).isCompact_biUnion fun c hc =>
    (TrivPer.isCompact_cube _).image (he c hc).1.continuous
  have hKY : K ⊆ 𝔇.Y := by
    intro y hy
    simp only [hK, mem_iUnion] at hy
    obtain ⟨c, hc, x, hx, rfl⟩ := hy
    exact (he c hc).2 x hx
  -- `Z` avoids a ball of fibres
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.eventually_nhds_iff_ball.1 hav
  have hZfar : ∀ c ∈ Z.support, ∀ x ∈ cube (𝔇.q + 1),
      δ₀ ≤ dist (MvPolynomial.eval (c x) 𝔇.U) s := fun c hc x hx => by
    by_contra h
    exact hball _ (mem_ball.2 (lt_of_not_ge h)) c hc x hx rfl
  refine ⟨K, hKc, hKY, δ₀, hδ₀, fun ρ hρ η hη => ?_⟩
  set η' := min η (ρ / 2) with hη'
  have hη'0 : 0 < η' := lt_min hη (half_pos hρ.1)
  have hev : ∀ᶠ k in atTop, ∀ c ∈ e.support, ∀ j : Fin (𝔇.q + 2) → ℕ, (∀ i, j i < 2 ^ k) →
      ∀ x ∈ cube (𝔇.q + 2), ∀ x' ∈ cube (𝔇.q + 2),
        dist (MvPolynomial.eval (c (cell k j x)) 𝔇.U)
          (MvPolynomial.eval (c (cell k j x')) 𝔇.U) < η' := by
    rw [Filter.eventually_all_finset]
    exact fun c hc => eventually_osc_cell (he c hc).1.continuous continuous_evalU hη'0
  obtain ⟨k, hk⟩ := hev.exists
  set e' := Sd^[k] e with he'
  set near : Cub (𝔇.q + 2) 𝔇.N → Prop :=
    fun c => ∃ x ∈ cube (𝔇.q + 2), dist (MvPolynomial.eval (c x) 𝔇.U) s ≤ ρ / 2 with hnear
  set en := e'.filter near with hen
  set ef := e'.filter fun c => ¬ near c with hef
  have hsplit : e' = en + ef := (Finsupp.filter_add_filter_not e' near).symm
  -- cubes of the subdivision
  have hcubes : ∀ c' ∈ e'.support, ContDiff ℝ (⊤ : ℕ∞) c' ∧ (∀ x ∈ cube (𝔇.q + 2), c' x ∈ K) ∧
      ∀ x ∈ cube (𝔇.q + 2), ∀ x' ∈ cube (𝔇.q + 2),
        dist (MvPolynomial.eval (c' x) 𝔇.U) (MvPolynomial.eval (c' x') 𝔇.U) < η' := by
    intro c' hc'
    obtain ⟨c, hc, j, hj, rfl⟩ := mem_support_Sd_iter k hc'
    refine ⟨(he c hc).1.comp ?_, fun x hx => ?_, fun x hx x' hx' => hk c hc j hj x hx x' hx'⟩
    · unfold cell; fun_prop
    · simp only [hK, mem_iUnion, Function.comp_apply]
      exact ⟨c, hc, _, cell_mem_cube hj hx, rfl⟩
  have hen_sub : ∀ c ∈ en.support, c ∈ e'.support ∧ near c := fun c hc => by
    rw [hen, Finsupp.support_filter, Finset.mem_filter] at hc; exact hc
  have hef_sub : ∀ c ∈ ef.support, c ∈ e'.support ∧ ¬ near c := fun c hc => by
    rw [hef, Finsupp.support_filter, Finset.mem_filter] at hc; exact hc
  set W := bdry en with hW
  -- `∂e' = Sd^k Z - Sd^k d`
  have hbe' : bdry e' = Sd^[k] Z - Sd^[k] d := by
    rw [he', bdry_Sd_iter, ← Sd_iter_sub, hZe, add_sub_cancel_right]
  have hWeq : W = Sd^[k] Z - Sd^[k] d - bdry ef := by
    rw [hW, ← hbe', hsplit, map_add, add_sub_cancel_right]
  refine ⟨W, ⟨bdry_bdry _, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro c' hc'
    obtain ⟨c, hc, i, b, rfl⟩ := mem_support_bdry hc'
    exact contDiff_face (hcubes c (hen_sub c hc).1).1 i _
  · intro c' hc' x hx
    obtain ⟨c, hc, i, b, rfl⟩ := mem_support_bdry hc'
    obtain ⟨x', hx', he⟩ := mem_image_of_face (c := c) (i := i) (b := b) hx
    rw [he]; exact (hcubes c (hen_sub c hc).1).2.1 x' hx'
  · intro c' hc' x hx
    obtain ⟨c, hc, i, b, rfl⟩ := mem_support_bdry hc'
    obtain ⟨x', hx', he⟩ := mem_image_of_face (c := c) (i := i) (b := b) hx
    obtain ⟨x₀, hx₀, h₀⟩ := (hen_sub c hc).2
    rw [he]
    have h1 := (hcubes c (hen_sub c hc).1).2.2 x' hx' x₀ hx₀
    have h2 := dist_triangle (MvPolynomial.eval (c x') 𝔇.U) (MvPolynomial.eval (c x₀) 𝔇.U) s
    have : η' ≤ ρ / 2 := min_le_right _ _
    linarith
  · intro c' hc' x hx x' hx'
    obtain ⟨c, hc, i, b, rfl⟩ := mem_support_bdry hc'
    obtain ⟨y, hy, hey⟩ := mem_image_of_face (c := c) (i := i) (b := b) hx
    obtain ⟨y', hy', hey'⟩ := mem_image_of_face (c := c) (i := i) (b := b) hx'
    rw [hey, hey']
    exact lt_of_lt_of_le ((hcubes c (hen_sub c hc).1).2.2 y hy y' hy') (min_le_left _ _)
  · intro c' hc'
    rw [hWeq] at hc'
    rcases Finset.mem_union.1 (Finsupp.support_sub hc') with h | h
    · rcases Finset.mem_union.1 (Finsupp.support_sub h) with h | h
      · right
        intro x hx
        obtain ⟨c, hc, j, hj, rfl⟩ := mem_support_Sd_iter k h
        have := hZfar c hc _ (cell_mem_cube hj hx)
        simp only [Function.comp_apply]
        linarith [hρ.2]
      · left
        exact fun x hx => ((suppIn_Sd_iter k hd) c' h).2 x hx
    · right
      intro x hx
      obtain ⟨c, hc, i, b, rfl⟩ := mem_support_bdry h
      obtain ⟨x', hx', he⟩ := mem_image_of_face (c := c) (i := i) (b := b) hx
      rw [he]
      have := (hef_sub c hc).2
      simp only [hnear, not_exists, not_and, not_le] at this
      exact this x' hx'
  · -- `Z ~ Sd^k Z = W + ∂ ef + Sd^k d`
    have hz : PerNull 𝔇 s (Z - Sd^[k] Z) := by
      filter_upwards [ball_mem_nhds s hδ₀] with s' hs'
      rw [per_sub 𝔇, RayTop.per_Sd_iter 𝔇 k fun c hc =>
        ⟨hZs c hc, fun x hx h => hball s' hs' c hc x hx h⟩, sub_self]
    have hef : SuppIn ef (𝔇.Y \ 𝔇.F s) := by
      intro c hc
      refine ⟨(hcubes c (hef_sub c hc).1).1, fun x hx => ⟨hKY ((hcubes c (hef_sub c hc).1).2.1 x hx),
        fun hF => ?_⟩⟩
      have := (hef_sub c hc).2
      simp only [hnear, not_exists, not_and, not_le] at this
      have h1 := this x hx
      rw [hF.2, dist_self] at h1
      linarith [hρ.1]
    refine ⟨ef, Sd^[k] d, Z - Sd^[k] Z, hef, suppIn_Sd_iter k hd, hz, ?_⟩
    rw [hWeq]; abel

end SemialgMoments.ArithVar.VarN.TubeOps
