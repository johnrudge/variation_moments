module

public import SemialgMoments.Families.LenLemmas

/-!
# The curve skeleton of the KOS length argument

**`curve_skeleton`**: let `G ε R c x` be a semialgebraic family of "good points" `x ∈ ℝⁿ` (level `c`,
precision `ε`, scale `R`). Suppose that for every `ε > 0` and every `c ∈ (c₁, c₂)`, good points exist
at arbitrarily large scales. Then there is an `h > 0`, independent of `ε`, such that for every `ε`
and arbitrarily large `R` there are a curve `γ` and an interval `[u, v]` of length `≥ h` with
`γ c` good for every `c ∈ [u, v]`, and each coordinate of `γ` differentiable on `(u, v)` and monotone
or antitone on `[u, v]`.

Ingredients: final rays (`final_ray`), uniform bounds on frontier counts
(`frontier_card_uniform`, from `uniform_finite`), long gaps (`long_gap`), a grid argument
(`grid_hit`), definable choice (`choice_fintype`) and the differentiability theorem
(`nondiff_finite`).
-/

@[expose] public section
noncomputable section

open Set

namespace SemialgMoments.Families.OMin

open OAI.NumberTheory.Transcendence.Geo

local notation "U" => (Set.univ : Set ℝ)

/-- **Uniform frontier counts** in a semialgebraic family of subsets of `ℝ`. -/
theorem frontier_card_uniform {m : ℕ} {S : (Fin m → ℝ) → ℝ → Prop}
    (hS : SA U fun p : (Fin m → ℝ) × ℝ => S p.1 p.2) :
    ∃ N : ℕ, ∀ x, (frontier {t | S x t}).Finite ∧ (frontier {t | S x t}).ncard ≤ N := by
  have hQ : SA U fun p : (Fin m → ℝ) × ℝ => ∀ ε : ℝ, ε > 0 →
      (∃ y, S p.1 y ∧ |y - p.2| < ε) ∧ (∃ y, ¬ S p.1 y ∧ |y - p.2| < ε) := by sadef
  obtain ⟨N, hN⟩ := uniform_finite (P := fun x t => ∀ ε : ℝ, ε > 0 →
      (∃ y, S x y ∧ |y - t| < ε) ∧ (∃ y, ¬ S x y ∧ |y - t| < ε)) hQ
  have he : ∀ x, {t | ∀ ε : ℝ, ε > 0 → (∃ y, S x y ∧ |y - t| < ε) ∧
      (∃ y, ¬ S x y ∧ |y - t| < ε)} = frontier {t | S x t} := fun x => by
    ext t; simp only [Set.mem_ofPred_eq, mem_frontier_iff_real]
  have hfin : ∀ x, (frontier {t | S x t}).Finite := fun x =>
    frontier_finite (hS.comp (SA.prod_mk SA.const_univ SA.self) : _)
  exact ⟨N, fun x => ⟨hfin x, by rw [← he]; exact hN x (by rw [he]; exact hfin x)⟩⟩

/-- **Grid points.** An interval `(u, v) ⊆ [c₁, c₁ + M d]` of length `≥ 2d` contains a grid point
`c₁ + (j + 1) d` with `j < M`. -/
theorem grid_hit {c1 d u v : ℝ} {M : ℕ} (hd : 0 < d) (hu : c1 ≤ u) (huv : u + 2 * d ≤ v)
    (hv : v ≤ c1 + M * d) : ∃ j < M, u < c1 + (j + 1) * d ∧ c1 + (j + 1) * d < v := by
  set j := ⌊(u - c1) / d⌋₊
  have h0 : 0 ≤ (u - c1) / d := div_nonneg (by linarith) hd.le
  have h1 : (u - c1) / d < j + 1 := Nat.lt_floor_add_one _
  have h2 : (j : ℝ) ≤ (u - c1) / d := Nat.floor_le h0
  have h1' : u - c1 < (j + 1) * d := by rwa [div_lt_iff₀ hd] at h1
  have h2' : j * d ≤ u - c1 := by rwa [le_div_iff₀ hd] at h2
  refine ⟨j, ?_, by linarith, by linarith⟩
  have : ((j : ℝ) + 1) * d < M * d := by linarith
  have := lt_of_mul_lt_mul_right this hd.le
  exact_mod_cast (show (j : ℝ) < M by linarith)

/-- Eventual existence along a final ray. -/
theorem eventually_good {P : ℝ → Prop} (hP : SA U fun R : ℝ => P R) (h : ∀ R₀, ∃ R ≥ R₀, P R) :
    ∃ T, ∀ R ≥ T, P R := by
  obtain ⟨R, hR | hR⟩ := final_ray (S := {R | P R}) hP
  · exact ⟨R + 1, fun R' hR' => hR (show R < R' by linarith)⟩
  · obtain ⟨R', hR', hP'⟩ := h (R + 1)
    exact absurd hP' (hR (show R < R' by linarith))

/-- **The curve skeleton.** -/
theorem curve_skeleton {ι : Type} [Fintype ι] {G : ℝ → ℝ → ℝ → (ι → ℝ) → Prop}
    (hG : SA U fun p : ((ℝ × ℝ) × ℝ) × (ι → ℝ) => G p.1.1.1 p.1.1.2 p.1.2 p.2)
    {c1 c2 : ℝ} (hc : c1 < c2)
    (hK : ∀ ε > 0, ∀ c ∈ Ioo c1 c2, ∀ R₀ : ℝ, ∃ R ≥ R₀, ∃ x, G ε R c x) :
    ∃ h > 0, ∀ ε > 0, ∀ R₀ : ℝ, ∃ R ≥ R₀, ∃ u v : ℝ, u + h ≤ v ∧ ∃ γ : ℝ → ι → ℝ,
      (∀ c ∈ Icc u v, G ε R c (γ c)) ∧
      (∀ i, ∀ c ∈ Ioo u v, DifferentiableAt ℝ (fun t => γ t i) c) ∧
      (∀ i, ContinuousOn (fun t => γ t i) (Icc u v)) ∧
      ∀ i, MonotoneOn (fun t => γ t i) (Icc u v) ∨ AntitoneOn (fun t => γ t i) (Icc u v) := by
  classical
  -- definable choice of good points
  obtain ⟨γ0, hγ0, hγ0G⟩ := choice_fintype (X := (ℝ × ℝ) × ℝ)
    (P := fun p y => G p.1.1 p.1.2 p.2 y) hG
  -- uniform frontier bounds
  obtain ⟨N1, hN1⟩ := frontier_card_uniform (m := 2)
    (S := fun x t => ∀ R', x 1 ≤ R' → ∃ y, G (x 0) R' t y) (by sadef)
  have hDp : ∀ i, ∃ N : ℕ, ∀ x : Fin 2 → ℝ,
      (frontier {t | ∃ L, 0 ≤ L ∧ HD (fun s => γ0 ((x 0, x 1), s) i) t L}).Finite ∧
      (frontier {t | ∃ L, 0 ≤ L ∧ HD (fun s => γ0 ((x 0, x 1), s) i) t L}).ncard ≤ N :=
    fun i => frontier_card_uniform (m := 2) (by simp only [HD]; sadef)
  have hDm : ∀ i, ∃ N : ℕ, ∀ x : Fin 2 → ℝ,
      (frontier {t | ∃ L, L ≤ 0 ∧ HD (fun s => γ0 ((x 0, x 1), s) i) t L}).Finite ∧
      (frontier {t | ∃ L, L ≤ 0 ∧ HD (fun s => γ0 ((x 0, x 1), s) i) t L}).ncard ≤ N :=
    fun i => frontier_card_uniform (m := 2) (by simp only [HD]; sadef)
  choose Np hNp using hDp
  choose Nm hNm using hDm
  set N2 := ∑ i, (Np i + Nm i)
  set d := (c2 - c1) / (2 * (N1 + 1)) with hd_def
  have hd : 0 < d := div_pos (by linarith) (by positivity)
  have hN2 : (0 : ℝ) < N2 + 1 := by positivity
  refine ⟨d / (N2 + 1), div_pos hd hN2, fun ε hε R₀ => ?_⟩
  -- thresholds at the grid points
  have hT : ∀ c ∈ Ioo c1 c2, ∃ T, ∀ R ≥ T, ∃ y, G ε R c y := fun c hc' =>
    eventually_good (P := fun R => ∃ y, G ε R c y) (by sadef) (hK ε hε c hc')
  let Tf : ℝ → ℝ := fun c => if h : c ∈ Ioo c1 c2 then (hT c h).choose else 0
  have hTf : ∀ c (h : c ∈ Ioo c1 c2), ∀ R ≥ Tf c, ∃ y, G ε R c y := fun c h R hR => by
    simp only [Tf, dite_eq_left h] at hR; exact (hT c h).choose_spec R hR
  set M := 2 * (N1 + 1)
  set R := max R₀ (∑ j ∈ Finset.range M, |Tf (c1 + (j + 1) * d)|)
  have hRT : ∀ j < M, Tf (c1 + (j + 1) * d) ≤ R := fun j hj => by
    refine (le_abs_self _).trans ((Finset.single_le_sum (f := fun j : ℕ => |Tf (c1 + (j + 1) * d)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_range.2 hj)).trans (le_max_right _ _))
  refine ⟨R, le_max_left _ _, ?_⟩
  -- stage 1: an interval of levels with good points at scale `R`
  set H := {t | ∀ R', R ≤ R' → ∃ y, G ε R' t y}
  have hH := hN1 ![ε, R]
  have hHe : {t | ∀ R', (![ε, R] : Fin 2 → ℝ) 1 ≤ R' → ∃ y, G ((![ε, R] : Fin 2 → ℝ) 0) R' t y} = H :=
    rfl
  rw [hHe] at hH
  obtain ⟨u, v, hu, huv, hv, hlen, hfree⟩ := long_gap N1 hH.1.toFinset
    (by rw [← ncard_eq_toFinset_card _ hH.1]; exact hH.2) c1 c2 hc
  have hMd : c1 + (M : ℝ) * d = c2 := by
    simp only [M, hd_def]; push_cast; field_simp; ring
  have hlen' : u + 2 * d ≤ v := by
    have : c2 - c1 = 2 * (N1 + 1) * d := by simp only [hd_def]; field_simp
    have hN1p : (0 : ℝ) < N1 + 1 := by positivity
    nlinarith
  obtain ⟨j, hjM, hj1, hj2⟩ := grid_hit hd hu hlen' (by rw [hMd]; exact hv)
  have hgI : c1 + (j + 1) * d ∈ Ioo c1 c2 := ⟨by linarith, by linarith⟩
  have hgH : c1 + (j + 1) * d ∈ H := fun R' hR' => hTf _ hgI R' ((hRT j hjM).trans hR')
  have hIH : Ioo u v ⊆ H := subset_of_preconnected isPreconnected_Ioo
    (fun z hz hzF => hfree z (by simpa using hzF) hz) ⟨hj1, hj2⟩ hgH
  -- stage 2: monotone coordinates
  set γ : ℝ → ι → ℝ := fun c => γ0 ((ε, R), c)
  have hγG : ∀ c ∈ Ioo u v, G ε R c (γ c) := fun c hc' =>
    hγ0G ((ε, R), c) (hIH hc' R le_rfl)
  have hγi : ∀ i, SA U fun t => γ t i := fun i => by simp only [γ]; sadef
  have hP := fun i => hNp i ![ε, R]
  have hM := fun i => hNm i ![ε, R]
  set Dp : ι → Set ℝ := fun i => {t | ∃ L, 0 ≤ L ∧ HD (fun s => γ s i) t L}
  set Dm : ι → Set ℝ := fun i => {t | ∃ L, L ≤ 0 ∧ HD (fun s => γ s i) t L}
  have hPe : ∀ i, (frontier (Dp i)).Finite ∧ (frontier (Dp i)).ncard ≤ Np i := fun i => hP i
  have hMe : ∀ i, (frontier (Dm i)).Finite ∧ (frontier (Dm i)).ncard ≤ Nm i := fun i => hM i
  set F2 : Finset ℝ := Finset.univ.biUnion fun i => (hPe i).1.toFinset ∪ (hMe i).1.toFinset
  have hF2 : F2.card ≤ N2 := by
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => ?_)
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
    · rw [← ncard_eq_toFinset_card _ (hPe i).1]; exact (hPe i).2
    · rw [← ncard_eq_toFinset_card _ (hMe i).1]; exact (hMe i).2
  obtain ⟨u', v', hu', huv', hv', hlen2, hfree2⟩ := long_gap N2 F2 hF2 u v huv
  have hsub : Ioo u' v' ⊆ Ioo u v := Ioo_subset_Ioo hu' hv'
  have hside : ∀ i, Ioo u' v' ⊆ Dp i ∨ Ioo u' v' ⊆ Dm i := fun i => by
    have hE := nondiff_finite (hγi i) u' v'
    obtain ⟨x, hx, hxd⟩ : ∃ x ∈ Ioo u' v', DifferentiableAt ℝ (fun t => γ t i) x := by
      by_contra hcon
      push Not at hcon
      exact (Ioo_infinite huv') (hE.subset fun x hx => ⟨hx, hcon x hx⟩)
    have hnoP : ∀ z ∈ Ioo u' v', z ∉ frontier (Dp i) := fun z hz hzF =>
      hfree2 z (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
        Finset.mem_union_left _ ((hPe i).1.mem_toFinset.2 hzF)⟩) hz
    have hnoM : ∀ z ∈ Ioo u' v', z ∉ frontier (Dm i) := fun z hz hzF =>
      hfree2 z (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
        Finset.mem_union_right _ ((hMe i).1.mem_toFinset.2 hzF)⟩) hz
    have hHD := hasDerivAt_iff_HD.1 hxd.hasDerivAt
    rcases le_total 0 (deriv (fun t => γ t i) x) with h0 | h0
    · exact Or.inl (subset_of_preconnected isPreconnected_Ioo hnoP hx ⟨_, h0, hHD⟩)
    · exact Or.inr (subset_of_preconnected isPreconnected_Ioo hnoM hx ⟨_, h0, hHD⟩)
  -- the closed subinterval
  set ℓ := v' - u'
  have hℓ : 0 < ℓ := by simp only [ℓ]; linarith
  have hIcc : Icc (u' + ℓ / 4) (v' - ℓ / 4) ⊆ Ioo u' v' := fun c hc' =>
    ⟨by linarith [hc'.1], by linarith [hc'.2]⟩
  have hdiff : ∀ i, ∀ c ∈ Ioo u' v', HasDerivAt (fun t => γ t i) (deriv (fun t => γ t i) c) c ∧
      ((Ioo u' v' ⊆ Dp i → 0 ≤ deriv (fun t => γ t i) c) ∧
        (Ioo u' v' ⊆ Dm i → deriv (fun t => γ t i) c ≤ 0)) := fun i c hc' => by
    have key : ∀ L, HD (fun s => γ s i) c L → HasDerivAt (fun t => γ t i) L c ∧
        deriv (fun t => γ t i) c = L := fun L hL => by
      have := hasDerivAt_iff_HD.2 hL; exact ⟨this, this.deriv⟩
    rcases hside i with h | h
    · obtain ⟨L, hL0, hL⟩ := h hc'
      obtain ⟨hd1, hd2⟩ := key L hL
      refine ⟨hd2 ▸ hd1, fun _ => hd2 ▸ hL0, fun h' => ?_⟩
      obtain ⟨L', hL', hL'D⟩ := h' hc'
      rw [(key L' hL'D).2]; exact hL'
    · obtain ⟨L, hL0, hL⟩ := h hc'
      obtain ⟨hd1, hd2⟩ := key L hL
      refine ⟨hd2 ▸ hd1, fun h' => ?_, fun _ => hd2 ▸ hL0⟩
      obtain ⟨L', hL', hL'D⟩ := h' hc'
      rw [(key L' hL'D).2]; exact hL'
  refine ⟨u' + ℓ / 4, v' - ℓ / 4, ?_, γ, ?_, ?_, ?_, ?_⟩
  · have h1 : v - u ≤ (N2 + 1) * ℓ := by simpa using hlen2
    have h2 : d / (N2 + 1) ≤ ℓ / 2 := by
      rw [div_le_iff₀ hN2]; nlinarith
    linarith
  · exact fun c hc' => hγG c (hsub (hIcc hc'))
  · exact fun i c hc' => (hdiff i c (hIcc (Ioo_subset_Icc_self hc'))).1.differentiableAt
  · exact fun i c hc' => (hdiff i c (hIcc hc')).1.continuousAt.continuousWithinAt
  · intro i
    have hcont : ContinuousOn (fun t => γ t i) (Icc (u' + ℓ / 4) (v' - ℓ / 4)) :=
      fun c hc' => (hdiff i c (hIcc hc')).1.continuousAt.continuousWithinAt
    have hdo : DifferentiableOn ℝ (fun t => γ t i) (interior (Icc (u' + ℓ / 4) (v' - ℓ / 4))) :=
      fun c hc' => by
        rw [interior_Icc] at hc'
        exact (hdiff i c (hIcc (Ioo_subset_Icc_self hc'))).1.differentiableAt.differentiableWithinAt
    rcases hside i with h | h
    · refine Or.inl (monotoneOn_of_deriv_nonneg (convex_Icc _ _) hcont hdo fun c hc' => ?_)
      rw [interior_Icc] at hc'
      exact (hdiff i c (hIcc (Ioo_subset_Icc_self hc'))).2.1 h
    · refine Or.inr (antitoneOn_of_deriv_nonpos (convex_Icc _ _) hcont hdo fun c hc' => ?_)
      rw [interior_Icc] at hc'
      exact (hdiff i c (hIcc (Ioo_subset_Icc_self hc'))).2.2 h

end SemialgMoments.Families.OMin
