module

public import SemialgMoments.Monodromy.Continuation

/-!
# The monodromy theorem for arbitrary holomorphic germs

`Continuation.lean` proves the monodromy theorem for algebraic functions by path lifting in a
covering space.  This file proves the classical theorem in general, with no algebraicity:

* `IsContinuation.exists_stable`: an analytic continuation along a path `γ` can be transported
  to every sufficiently close path `γ'`, keeping the germs at the points where `γ' = γ`.
* `monodromy_theorem`: if a germ can be continued along every path `H (s, ·)` of a homotopy with
  fixed endpoints, the germ obtained at the end point does not depend on `s`.
* `monodromy_theorem_homotopyRel`: the same for a Mathlib `ContinuousMap.HomotopyRel`.
-/

@[expose] public section
noncomputable section

open Filter Topology Metric Set unitInterval

namespace SemialgMoments.Monodromy

private lemma exists_pos_le_of_finset {α : Type*} (T : Finset α) (r : α → ℝ)
    (hr : ∀ i ∈ T, 0 < r i) : ∃ δ > 0, ∀ i ∈ T, δ ≤ r i := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a T _ ih =>
    obtain ⟨δ, hδ, h⟩ := ih fun i hi => hr i (Finset.mem_insert_of_mem hi)
    refine ⟨min δ (r a), lt_min hδ (hr a (Finset.mem_insert_self a T)), fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (h i hi)

/-- **Stability of analytic continuation.**  A continuation along `γ` can be transported to any
path uniformly close to `γ`; at the times where the two paths agree the germs agree. -/
theorem IsContinuation.exists_stable {γ : I → ℂ} (hγ : Continuous γ) {G : I → ℂ → ℂ}
    (hG : IsContinuation γ G) :
    ∃ δ > 0, ∀ γ' : I → ℂ, (∀ t, dist (γ' t) (γ t) < δ) →
      ∃ G' : I → ℂ → ℂ, IsContinuation γ' G' ∧ ∀ t, γ' t = γ t → G' t =ᶠ[𝓝 (γ t)] G t := by
  choose r hr hGa using fun t => (hG.analyticAt t).exists_ball_analyticOnNhd
  let U : I → Set I := fun t => {s | γ s ∈ ball (γ t) (r t / 2) ∧ G s =ᶠ[𝓝 (γ s)] G t}
  have hU : ∀ t, U t ∈ 𝓝 t := fun t =>
    Filter.Eventually.and (hγ.continuousAt.eventually (ball_mem_nhds _ (half_pos (hr t))))
      (hG.locally_eq t)
  obtain ⟨T, -, hT⟩ := isCompact_univ.elim_nhds_subcover (fun t => interior (U t))
    fun t _ => interior_mem_nhds.mpr (hU t)
  have hcov : ∀ s : I, ∃ i ∈ T, s ∈ interior (U i) := fun s => by
    simpa using hT (mem_univ s)
  choose idx hidxT hidx using hcov
  obtain ⟨δ, hδ, hδr⟩ := exists_pos_le_of_finset T (fun i => r i / 2) fun i _ => half_pos (hr i)
  refine ⟨δ, hδ, fun γ' hγ' => ?_⟩
  -- a point of `γ'` over a time in `U i` lies in the ball where `G i` is holomorphic
  have hmem : ∀ s i, i ∈ T → s ∈ U i → γ' s ∈ ball (γ i) (r i) := by
    intro s i hi hs
    have h1 : dist (γ s) (γ i) < r i / 2 := hs.1
    have h2 := hγ' s
    have h3 := hδr i hi
    rw [mem_ball]
    linarith [dist_triangle (γ' s) (γ s) (γ i)]
  have hmem' : ∀ s i, s ∈ U i → γ s ∈ ball (γ i) (r i) := fun s i hs =>
    ball_subset_ball (by linarith [hr i]) hs.1
  -- two charts agree where they overlap
  have hagree : ∀ s i j, i ∈ T → j ∈ T → s ∈ U i → s ∈ U j → G j =ᶠ[𝓝 (γ' s)] G i := by
    intro s i j hi hj hsi hsj
    have hpre : IsPreconnected (ball (γ i) (r i) ∩ ball (γ j) (r j)) :=
      ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
    have heq : G j =ᶠ[𝓝 (γ s)] G i := hsj.2.symm.trans hsi.2
    have := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      ((hGa j).mono inter_subset_right) ((hGa i).mono inter_subset_left) hpre
      ⟨hmem' s i hsi, hmem' s j hsj⟩ heq
    exact this.eventuallyEq_of_mem
      ((isOpen_ball.inter isOpen_ball).mem_nhds ⟨hmem s i hi hsi, hmem s j hj hsj⟩)
  refine ⟨fun s => G (idx s), ⟨fun s => ?_, fun s => ?_⟩, fun t ht => ?_⟩
  · exact hGa _ _ (hmem s _ (hidxT s) (interior_subset (hidx s)))
  · filter_upwards [isOpen_interior.mem_nhds (hidx s)] with s' hs'
    exact hagree s' (idx s) (idx s') (hidxT s) (hidxT s') (interior_subset hs')
      (interior_subset (hidx s'))
  · exact (interior_subset (hidx t)).2.symm

/-- **The monodromy theorem.**  Let `H` be a homotopy of paths with fixed endpoints and suppose
that for every `s` there is an analytic continuation `F s` along the path `H (s, ·)`, all with
the same initial germ.  Then they all have the same final germ. -/
theorem monodromy_theorem {H : I × I → ℂ} (hH : Continuous H) {F : I → I → ℂ → ℂ}
    (hF : ∀ s, IsContinuation (fun t => H (s, t)) (F s))
    (h0 : ∀ s, H (s, 0) = H (0, 0)) (h1 : ∀ s, H (s, 1) = H (0, 1))
    (hinit : ∀ s, F s 0 =ᶠ[𝓝 (H (0, 0))] F 0 0) (s : I) :
    F s 1 =ᶠ[𝓝 (H (0, 1))] F 0 1 := by
  have hpath : ∀ s : I, Continuous fun t : I => H (s, t) := fun s =>
    hH.comp (Continuous.prodMk_right s)
  -- the final germ is locally constant in `s`
  have hloc : ∀ s₀ : I, ∀ᶠ s in 𝓝 s₀, F s 1 =ᶠ[𝓝 (H (0, 1))] F s₀ 1 := by
    intro s₀
    obtain ⟨δ, hδ, hstab⟩ := (hF s₀).exists_stable (hpath s₀)
    have hclose : ∀ᶠ s in 𝓝 s₀, ∀ t ∈ (univ : Set I), dist (H (s, t)) (H (s₀, t)) < δ := by
      refine isCompact_univ.eventually_forall_of_forall_eventually fun t _ => ?_
      have hc : ContinuousAt (fun z : I × I => dist (H z) (H (s₀, z.2))) (s₀, t) :=
        (hH.dist (hH.comp (continuous_const.prodMk continuous_snd))).continuousAt
      have := hc.eventually (gt_mem_nhds (by simpa using hδ))
      exact this
    filter_upwards [hclose] with s hs
    obtain ⟨G', hG', hfix⟩ := hstab (fun t => H (s, t)) fun t => hs t (mem_univ t)
    have hG0 : G' 0 =ᶠ[𝓝 (H (0, 0))] F s₀ 0 := by
      have := hfix 0 ((h0 s).trans (h0 s₀).symm)
      rwa [h0 s₀] at this
    have hG1 : G' 1 =ᶠ[𝓝 (H (0, 1))] F s₀ 1 := by
      have := hfix 1 ((h1 s).trans (h1 s₀).symm)
      rwa [h1 s₀] at this
    have hstart : F s 0 =ᶠ[𝓝 (H (s, 0))] G' 0 := by
      rw [h0 s]
      exact (hinit s).trans ((hinit s₀).symm.trans hG0.symm)
    have hend := (hF s).eventuallyEq (hpath s) hG' (t₀ := 0) hstart 1
    rw [h1 s] at hend
    exact hend.trans hG1
  have hclopen : IsClopen {s | F s 1 =ᶠ[𝓝 (H (0, 1))] F 0 1} := by
    constructor
    · refine isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun s₀ hs₀ => ?_)
      filter_upwards [hloc s₀] with s hs hmem
      exact hs₀ (hs.symm.trans hmem)
    · refine isOpen_iff_mem_nhds.mpr fun s₀ hs₀ => ?_
      filter_upwards [hloc s₀] with s hs
      exact hs.trans hs₀
  exact (hclopen.eq_univ ⟨0, EventuallyEq.rfl⟩).ge (mem_univ s)

/-- The monodromy theorem for a Mathlib homotopy relative to the endpoints. -/
theorem monodromy_theorem_homotopyRel {γ₀ γ₁ : C(I, ℂ)} (H : γ₀.HomotopyRel γ₁ {0, 1})
    {F : I → I → ℂ → ℂ} (hF : ∀ s, IsContinuation (fun t => H (s, t)) (F s))
    (hinit : ∀ s, F s 0 =ᶠ[𝓝 (γ₀ 0)] F 0 0) :
    F 1 1 =ᶠ[𝓝 (γ₀ 1)] F 0 1 := by
  have e0 : ∀ s, H (s, 0) = γ₀ 0 := fun s => H.eq_fst s (by simp)
  have e1 : ∀ s, H (s, 1) = γ₀ 1 := fun s => H.eq_fst s (by simp)
  have := monodromy_theorem (H := fun x => H x) H.continuous hF
    (fun s => (e0 s).trans (e0 0).symm) (fun s => (e1 s).trans (e1 0).symm)
    (by simpa only [e0 0] using hinit) 1
  simpa only [e1 0] using this

end SemialgMoments.Monodromy
