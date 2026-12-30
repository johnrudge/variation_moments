module

public import SemialgMoments.Families.Choice

/-!
# The differentiability theorem and the curve selection lemma

For `f : ℝ → ℝ` semialgebraic:

* `nondiff_finite`: `f` is differentiable at all but finitely many points of an interval.
  The set of bad points is semialgebraic and Lebesgue-null by the monotonicity theorem, so it is
  finite by o-minimality.
* `sa_deriv`: `deriv f` is semialgebraic.
* `exists_contDiffOn_one`: `f` is `C¹` on `(a, a + ε)` for some `ε > 0`.

**Curve selection.**

* `curve_selection`: if `x` lies in the closure of a semialgebraic set `A ⊆ ι → ℝ`, there is a
  semialgebraic curve `γ`, `C¹` on `(0, ε)`, with `γ(τ) ∈ A` and `γ(τ) → x` as `τ → 0⁺`.
* `curve_selection_infty`: the version at infinity, for an unbounded `A`.
-/

@[expose] public section
noncomputable section

open Set Topology Filter MeasureTheory
open scoped ContDiff

namespace SemialgMoments.Families.OMin

open OAI.NumberTheory.Transcendence.Geo

local notation "U" => (Set.univ : Set ℝ)

/-- Differentiability, as a first-order formula. -/
def HD (f : ℝ → ℝ) (x L : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ y, y ≠ x → |y - x| < δ → |(f y - f x) / (y - x) - L| < ε

theorem hasDerivAt_iff_HD {f : ℝ → ℝ} {x L : ℝ} : HasDerivAt f L x ↔ HD f x L := by
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  simp only [HD, mem_compl_iff, mem_singleton_iff, Real.dist_eq, slope_def_field]

theorem sa_HD {f : ℝ → ℝ} (hf : SA U f) : SA U fun p : ℝ × ℝ => HD f p.1 p.2 := by
  simp only [HD]; sadef

/-- **Differentiability theorem**: a semialgebraic function is differentiable at all but finitely
many points of an open interval. -/
theorem nondiff_finite {f : ℝ → ℝ} (hf : SA U f) (a b : ℝ) :
    {x | x ∈ Ioo a b ∧ ¬ DifferentiableAt ℝ f x}.Finite := by
  have hiff : ∀ x, DifferentiableAt ℝ f x ↔ ∃ L, HD f x L := fun x =>
    ⟨fun h => ⟨_, hasDerivAt_iff_HD.1 h.hasDerivAt⟩,
      fun ⟨L, h⟩ => (hasDerivAt_iff_HD.2 h).differentiableAt⟩
  have hsa : SA U fun x : ℝ => x ∈ {x | x ∈ Ioo a b ∧ ¬ DifferentiableAt ℝ f x} := by
    simp only [mem_ofPred_eq, mem_Ioo, hiff]
    have := sa_HD hf
    sadef
  refine finite_of_interior_empty hsa ?_
  by_contra hne
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 hne
  obtain ⟨c, d, hxcd, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 (mem_interior_iff_mem_nhds.1 hx)
  obtain ⟨c', d', hcd', hsub', hae⟩ := exists_Ioo_ae_differentiableAt hf (hxcd.1.trans hxcd.2)
  have hne' : (volume.restrict (Ioo c' d')) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioo]; simpa using hcd'
  have : (ae (volume.restrict (Ioo c' d'))).NeBot := ae_neBot.2 hne'
  obtain ⟨t, ht, hdt⟩ := (hae.and (ae_restrict_mem measurableSet_Ioo)).exists
  exact (hsub (hsub' hdt)).2 ht

/-- The derivative of a semialgebraic function is semialgebraic. -/
theorem sa_deriv {f : ℝ → ℝ} (hf : SA U f) : SA U (deriv f) := by
  have hHD := sa_HD hf
  refine SA.of_iff (fun x L => HD f x L ∨ (¬ ∃ L', HD f x L') ∧ L = 0) (by sadef) fun x L => ?_
  constructor
  · rintro rfl
    by_cases hd : DifferentiableAt ℝ f x
    · exact Or.inl (hasDerivAt_iff_HD.1 hd.hasDerivAt)
    · refine Or.inr ⟨fun ⟨L', h⟩ => hd (hasDerivAt_iff_HD.2 h).differentiableAt, ?_⟩
      exact deriv_zero_of_not_differentiableAt hd
  · rintro (h | ⟨h, rfl⟩)
    · exact (hasDerivAt_iff_HD.2 h).deriv
    · exact deriv_zero_of_not_differentiableAt fun hd =>
        h ⟨_, hasDerivAt_iff_HD.1 hd.hasDerivAt⟩

/-- A finite set of reals avoids an interval `(a, a + ε)`. -/
theorem exists_Ioo_disjoint_of_finite {S : Set ℝ} (hS : S.Finite) (a : ℝ) :
    ∃ ε > 0, ∀ x ∈ Ioo a (a + ε), x ∉ S := by
  have hS' : (S \ {a}).Finite := hS.sdiff
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
    (hS'.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)
  refine ⟨ε, hε, fun x hx hxS => hball ?_ ⟨hxS, (ne_of_gt hx.1)⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2]

/-- **A semialgebraic function is `C¹` near the right of every point.** -/
theorem exists_contDiffOn_one {f : ℝ → ℝ} (hf : SA U f) (a : ℝ) :
    ∃ ε > 0, ContDiffOn ℝ 1 f (Ioo a (a + ε)) := by
  have h1 := nondiff_finite hf a (a + 1)
  have h2 := nondiff_finite (sa_deriv hf) a (a + 1)
  obtain ⟨ε, hε, hdis⟩ := exists_Ioo_disjoint_of_finite (h1.union h2) a
  refine ⟨min ε 1, lt_min hε one_pos, ?_⟩
  have hmem : ∀ x ∈ Ioo a (a + min ε 1), x ∈ Ioo a (a + 1) ∧ x ∈ Ioo a (a + ε) := fun x hx =>
    ⟨⟨hx.1, by linarith [hx.2, min_le_right ε 1]⟩, ⟨hx.1, by linarith [hx.2, min_le_left ε 1]⟩⟩
  have hd : ∀ x ∈ Ioo a (a + min ε 1), DifferentiableAt ℝ f x := fun x hx => by
    by_contra h; exact hdis x (hmem x hx).2 (Or.inl ⟨(hmem x hx).1, h⟩)
  have hd' : ∀ x ∈ Ioo a (a + min ε 1), DifferentiableAt ℝ (deriv f) x := fun x hx => by
    by_contra h; exact hdis x (hmem x hx).2 (Or.inr ⟨(hmem x hx).1, h⟩)
  show ContDiffOn ℝ (0 + 1) f _
  rw [contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ioo a (a + min ε 1))]
  refine ⟨fun x hx => (hd x hx).differentiableWithinAt, by simp, ?_⟩
  have : EqOn (derivWithin f (Ioo a (a + min ε 1))) (deriv f) (Ioo a (a + min ε 1)) :=
    fun x hx => derivWithin_of_isOpen isOpen_Ioo hx
  refine (contDiffOn_congr this).2 ?_
  exact contDiffOn_zero.2 fun x hx => (hd' x hx).continuousAt.continuousWithinAt

/-- A semialgebraic curve in `ι → ℝ` is `C¹` near the right of every point. -/
theorem exists_contDiffOn_one_pi {ι : Type} [Fintype ι] {γ : ℝ → ι → ℝ}
    (hγ : ∀ i, SA U fun t => γ t i) (a : ℝ) : ∃ ε > 0, ContDiffOn ℝ 1 γ (Ioo a (a + ε)) := by
  classical
  have key : ∀ s : Finset ι, ∃ ε > 0, ∀ i ∈ s, ContDiffOn ℝ 1 (fun t => γ t i) (Ioo a (a + ε)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, one_pos, by simp⟩
    | insert j s hj ih =>
      obtain ⟨ε, hε, h⟩ := ih
      obtain ⟨ε', hε', h'⟩ := exists_contDiffOn_one (hγ j) a
      refine ⟨min ε ε', lt_min hε hε', fun i hi => ?_⟩
      have hsub1 : Ioo a (a + min ε ε') ⊆ Ioo a (a + ε) :=
        Ioo_subset_Ioo_right (by linarith [min_le_left ε ε'])
      have hsub2 : Ioo a (a + min ε ε') ⊆ Ioo a (a + ε') :=
        Ioo_subset_Ioo_right (by linarith [min_le_right ε ε'])
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact h'.mono hsub2
      · exact (h i hi).mono hsub1
  obtain ⟨ε, hε, h⟩ := key Finset.univ
  exact ⟨ε, hε, contDiffOn_pi.2 fun i => h i (Finset.mem_univ i)⟩

/-- **Curve selection lemma.** -/
theorem curve_selection {ι : Type} [Fintype ι] {A : Set (ι → ℝ)}
    (hA : SA U fun y : ι → ℝ => y ∈ A) {x : ι → ℝ} (hx : x ∈ closure A) :
    ∃ γ : ℝ → ι → ℝ, (∀ i, SA U fun t => γ t i) ∧ ∃ ε > 0,
      (∀ τ ∈ Ioo 0 ε, γ τ ∈ A) ∧ ContDiffOn ℝ 1 γ (Ioo 0 ε) ∧
      Tendsto γ (𝓝[>] 0) (𝓝 x) := by
  have hP : SA U fun p : ℝ × (ι → ℝ) => p.2 ∈ A ∧ ∀ i, |p.2 i - x i| < p.1 := by
    have hx' : SA U fun _ : ℝ × (ι → ℝ) => x := SA.const_univ
    sadef
  obtain ⟨γ, hγ, hγP⟩ := choice_fintype (P := fun τ y => y ∈ A ∧ ∀ i, |y i - x i| < τ) hP
  have hex : ∀ τ > 0, γ τ ∈ A ∧ ∀ i, |γ τ i - x i| < τ := fun τ hτ => hγP τ (by
    obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.1 hx τ hτ
    refine ⟨y, hy, fun i => ?_⟩
    have := (dist_le_pi_dist x y i).trans_lt hd
    rwa [Real.dist_eq, abs_sub_comm] at this)
  have hγi : ∀ i, SA U fun t => γ t i := fun i => hγ.app i
  obtain ⟨ε, hε, hC⟩ := exists_contDiffOn_one_pi hγi 0
  refine ⟨γ, hγi, ε, hε, fun τ hτ => (hex τ (by simpa using hτ.1)).1, by simpa using hC, ?_⟩
  rw [tendsto_pi_nhds]
  intro i
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro δ hδ
  refine ⟨δ, hδ, fun τ hτ hd => ?_⟩
  have hτ0 : 0 < τ := hτ
  rw [Real.dist_eq]
  rw [Real.dist_eq, sub_zero, abs_of_pos hτ0] at hd
  exact ((hex τ hτ0).2 i).trans hd

/-- **Curve selection at infinity.** -/
theorem curve_selection_infty {ι : Type} [Fintype ι] {A : Set (ι → ℝ)}
    (hA : SA U fun y : ι → ℝ => y ∈ A) (hunb : ¬ Bornology.IsBounded A) :
    ∃ γ : ℝ → ι → ℝ, (∀ i, SA U fun t => γ t i) ∧ ∃ ε > 0,
      (∀ τ ∈ Ioo 0 ε, γ τ ∈ A ∧ τ⁻¹ < ‖γ τ‖) ∧ ContDiffOn ℝ 1 γ (Ioo 0 ε) := by
  have hP : SA U fun p : ℝ × (ι → ℝ) => p.2 ∈ A ∧ ∃ i, p.1⁻¹ < |p.2 i| := by sadef
  obtain ⟨γ, hγ, hγP⟩ := choice_fintype (P := fun τ y => y ∈ A ∧ ∃ i, τ⁻¹ < |y i|) hP
  have hex : ∀ τ > 0, γ τ ∈ A ∧ ∃ i, τ⁻¹ < |γ τ i| := fun τ hτ => hγP τ (by
    rw [Metric.isBounded_iff_subset_closedBall 0] at hunb
    obtain ⟨y, hy, hny⟩ := Set.not_subset.1 fun h => hunb ⟨τ⁻¹, h⟩
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hny
    obtain ⟨i, hi⟩ : ∃ i, τ⁻¹ < ‖y i‖ := by
      by_contra h; push Not at h
      exact absurd ((pi_norm_le_iff_of_nonneg (inv_nonneg.2 hτ.le)).2 h) (not_le.2 hny)
    exact ⟨y, hy, i, by rwa [Real.norm_eq_abs] at hi⟩)
  have hγi : ∀ i, SA U fun t => γ t i := fun i => hγ.app i
  obtain ⟨ε, hε, hC⟩ := exists_contDiffOn_one_pi hγi 0
  refine ⟨γ, hγi, ε, hε, fun τ hτ => ?_, by simpa using hC⟩
  have hτ0 : 0 < τ := hτ.1
  obtain ⟨hA', i, hi⟩ := hex τ hτ0
  refine ⟨hA', hi.trans_le ?_⟩
  rw [← Real.norm_eq_abs]
  exact norm_le_pi_norm (γ τ) i

end SemialgMoments.Families.OMin
