module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# Lemma lattice: from pointwise finiteness to finiteness of germs

Let `g i` (`i : ι`) be holomorphic on a disc `B`. If for uncountably many `t ∈ B` the values
`g i t` span a finite dimensional `ℚ`-space, then the functions `g i` on `B` span a finite
dimensional `ℚ`-space (`fd_restrict_of_pointwise`). Countably many dimensions, countably many
rational relations: one relation holds on an uncountable set, which accumulates inside `B`,
and the identity theorem applies.
-/

@[expose] public section
noncomputable section

open Filter Topology Set Metric

namespace SemialgMoments.LatticePt

/-- An uncountable subset of a disc accumulates at one of its points' neighbours inside the
disc. -/
theorem exists_accPt_in_ball {c : ℂ} {r : ℝ} {A : Set ℂ} (hA : A ⊆ ball c r)
    (hAu : ¬ A.Countable) : ∃ x ∈ ball c r, AccPt x (𝓟 A) := by
  have hcov : A ⊆ ⋃ n : ℕ, A ∩ closedBall c (r * (1 - 1 / ((n : ℝ) + 2))) := by
    intro z hz
    have hzr : dist z c < r := hA hz
    have hr : 0 < r := lt_of_le_of_lt dist_nonneg hzr
    obtain ⟨n, hn⟩ := exists_nat_gt (r / (r - dist z c))
    refine mem_iUnion.2 ⟨n, hz, ?_⟩
    rw [mem_closedBall]
    have h1 : 0 < r - dist z c := by linarith
    have h2 : r / (r - dist z c) < (n : ℝ) + 2 := by linarith
    have h3 : r < ((n : ℝ) + 2) * (r - dist z c) := by
      rwa [div_lt_iff₀ h1] at h2
    have h4 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    rw [mul_sub, mul_one, mul_one_div, le_sub_iff_add_le, ← le_sub_iff_add_le']
    rw [div_le_iff₀ h4]
    nlinarith
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ¬ (A ∩ closedBall c (r * (1 - 1 / ((n : ℝ) + 2)))).Countable := by
    by_contra h
    push Not at h
    exact hAu ((countable_iUnion fun n => (h n)).mono hcov)
  obtain ⟨x, hxK, hx⟩ := Set.Infinite.exists_accPt_of_subset_isCompact
    (s := A ∩ closedBall c (r * (1 - 1 / ((n : ℝ) + 2)))) (fun hfin => hn hfin.countable)
    (isCompact_closedBall _ _) inter_subset_right
  refine ⟨x, ?_, hx.mono (principal_mono.2 inter_subset_left)⟩
  have hr : 0 < r := by
    obtain ⟨z, hz⟩ : A.Nonempty := by
      by_contra h
      exact hAu (by rw [Set.not_nonempty_iff_eq_empty.1 h]; exact countable_empty)
    exact lt_of_le_of_lt dist_nonneg (hA hz)
  have h4 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
  rw [mem_closedBall] at hxK
  rw [mem_ball]
  nlinarith

/-- **One rational relation on a disc.** -/
theorem exists_relation {ι : Type*} {c : ℂ} {r : ℝ} (g : ι → ℂ → ℂ)
    (hg : ∀ i, AnalyticOnNhd ℂ (g i) (ball c r)) {T : Set ℂ} (hTB : T ⊆ ball c r)
    (hT : ¬ T.Countable) {d : ℕ}
    (hd : ∀ t ∈ T, Module.finrank ℚ (Submodule.span ℚ (range fun i => g i t)) ≤ d ∧
      FiniteDimensional ℚ (Submodule.span ℚ (range fun i => g i t)))
    (v : Fin (d + 1) → ι) :
    ∃ a : Fin (d + 1) → ℚ, a ≠ 0 ∧ ∀ z ∈ ball c r, ∑ k, (a k : ℂ) * g (v k) z = 0 := by
  -- at each `t ∈ T` the `d + 1` values are dependent
  have hdep : ∀ t ∈ T, ∃ a : Fin (d + 1) → ℚ, a ≠ 0 ∧ ∑ k, (a k : ℂ) * g (v k) t = 0 := by
    intro t ht
    obtain ⟨hdim, hfd⟩ := hd t ht
    set W := Submodule.span ℚ (range fun i => g i t)
    have hmem : ∀ k, g (v k) t ∈ W := fun k => Submodule.subset_span ⟨v k, rfl⟩
    have hni : ¬ LinearIndependent ℚ (fun k => (⟨g (v k) t, hmem k⟩ : W)) := by
      intro hli
      have := hli.fintype_card_le_finrank
      simp only [Fintype.card_fin] at this
      omega
    rw [Fintype.not_linearIndependent_iff] at hni
    obtain ⟨a, ha, k, hk⟩ := hni
    refine ⟨a, fun h => hk (by rw [h]; rfl), ?_⟩
    have := congrArg Subtype.val ha
    simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero] at this
    rw [← this]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Rat.smul_def]
  choose! a ha hrel using hdep
  -- some relation holds on an uncountable set
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : Fin (d + 1) → ℚ, ¬ {t ∈ T | a t = a₀}.Countable := by
    by_contra h
    push Not at h
    refine hT ((countable_iUnion fun a₀ : Fin (d + 1) → ℚ => h a₀).mono fun t ht => ?_)
    exact mem_iUnion.2 ⟨a t, ht, rfl⟩
  obtain ⟨x, hxB, hx⟩ := exists_accPt_in_ball (fun t ht => hTB ht.1) ha₀
  obtain ⟨t₁, ht₁⟩ : {t ∈ T | a t = a₀}.Nonempty := by
    by_contra h
    exact ha₀ (by rw [Set.not_nonempty_iff_eq_empty.1 h]; exact countable_empty)
  refine ⟨a₀, ht₁.2 ▸ ha t₁ ht₁.1, ?_⟩
  set f : ℂ → ℂ := fun z => ∑ k, (a₀ k : ℂ) * g (v k) z with hf
  have hfA : AnalyticOnNhd ℂ f (ball c r) := fun z hz =>
    Finset.analyticAt_fun_sum (𝕜 := ℂ) _ fun k _ => analyticAt_const.mul (hg (v k) z hz)
  have hfreq : ∃ᶠ z in 𝓝[≠] x, f z = 0 := by
    rw [accPt_iff_frequently_nhdsNE] at hx
    refine hx.mono fun z hz => ?_
    obtain ⟨hzT, hza⟩ := hz
    have := hrel z hzT
    rw [hza] at this
    exact this
  intro z hz
  exact hfA.eqOn_zero_of_preconnected_of_frequently_eq_zero (convex_ball c r).isPreconnected
    hxB hfreq hz

/-- **Pointwise finiteness implies finiteness on the disc.** -/
theorem fd_restrict_of_pointwise {ι : Type*} {c : ℂ} {r : ℝ} (g : ι → ℂ → ℂ)
    (hg : ∀ i, AnalyticOnNhd ℂ (g i) (ball c r)) {T : Set ℂ} (hTB : T ⊆ ball c r)
    (hT : ¬ T.Countable)
    (hfin : ∀ t ∈ T, FiniteDimensional ℚ (Submodule.span ℚ (range fun i => g i t))) :
    FiniteDimensional ℚ
      (Submodule.span ℚ (range fun i => (ball c r).domRestrict (g i))) := by
  -- a dimension bound on an uncountable subset
  obtain ⟨d, hd⟩ : ∃ d : ℕ, {t ∈ T |
      Module.finrank ℚ (Submodule.span ℚ (range fun i => g i t)) ≤ d}.Countable → False := by
    refine Classical.byContradiction fun h => ?_
    have h' : ∀ d : ℕ, {t ∈ T |
        Module.finrank ℚ (Submodule.span ℚ (range fun i => g i t)) ≤ d}.Countable := fun d =>
      Classical.byContradiction fun hd => h ⟨d, hd⟩
    refine hT ((countable_iUnion fun d : ℕ => h' d).mono fun t ht => ?_)
    exact mem_iUnion.2 ⟨_, ht, le_rfl⟩
  have hrel := exists_relation g hg (fun t ht => hTB ht.1) hd
    (fun t ht => ⟨ht.2, hfin t ht.1⟩)
  -- a linearly independent spanning subset is finite
  set s : Set ((ball c r) → ℂ) := range fun i => (ball c r).domRestrict (g i) with hs
  obtain ⟨b, hbs, hbspan, hbli⟩ := exists_linearIndependent ℚ s
  have hbfin : b.Finite := by
    by_contra hinf
    obtain ⟨u, hub, hucard⟩ := Set.Infinite.exists_subset_card_eq hinf (d + 1)
    have hu : ∀ h ∈ u, ∃ i, (ball c r).domRestrict (g i) = h := fun h hh => hbs (hub hh)
    choose idx hidx using hu
    set e : Fin (d + 1) ≃ u := (Finset.equivFinOfCardEq hucard).symm
    obtain ⟨a, ha, hz⟩ := hrel fun k => idx (e k) (e k).2
    have hli : LinearIndependent ℚ (fun k : Fin (d + 1) => ((e k : u) : (ball c r) → ℂ)) :=
      hbli.comp (fun k => ⟨(e k : (ball c r) → ℂ), hub (e k).2⟩) fun k k' h => by
        have := congrArg Subtype.val h
        exact e.injective (Subtype.ext this)
    rw [Fintype.linearIndependent_iff] at hli
    have hsum : ∑ k, a k • ((e k : u) : (ball c r) → ℂ) = 0 := by
      funext z
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply]
      rw [← hz z z.2]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h1 := congrFun (hidx (e k) (e k).2) z
      rw [Rat.smul_def, ← h1]
      rfl
    exact ha (funext fun k => hli a hsum k)
  have : Submodule.span ℚ s = Submodule.span ℚ b := hbspan.symm
  rw [this]
  haveI := hbfin.fintype
  exact FiniteDimensional.span_of_finite ℚ hbfin

end SemialgMoments.LatticePt
