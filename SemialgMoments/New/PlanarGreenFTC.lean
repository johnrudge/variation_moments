module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# FTC on a bounded set which is locally constant off a finite set

* `integral_deriv_eq_sum_jump`: `∫ t in A, h' t = ∑ t ∈ D, jump A t * h t`.
* `jump_eq_zero_of_not_brk`: the jump weight vanishes where `A` is locally constant.
-/

open MeasureTheory Set Filter Topology

@[expose] public section
noncomputable section

namespace SemialgMoments.Planar

/-- `A` contains a left punctured neighbourhood of `t`. -/
def LeftFull (A : Set ℝ) (t : ℝ) : Prop := ∃ ε : ℝ, 0 < ε ∧ ∀ u : ℝ, t - ε < u → u < t → u ∈ A

/-- `A` contains a right punctured neighbourhood of `t`. -/
def RightFull (A : Set ℝ) (t : ℝ) : Prop := ∃ ε : ℝ, 0 < ε ∧ ∀ u : ℝ, t < u → u < t + ε → u ∈ A

/-- `A` is not locally constant at `t`. -/
def Brk (A : Set ℝ) (t : ℝ) : Prop := ¬ ∃ ε : ℝ, 0 < ε ∧ ∀ u : ℝ, |u - t| < ε → (u ∈ A ↔ t ∈ A)

open Classical in
/-- the jump weight: `+1` at right ends of `A`, `-1` at left ends. -/
def jump (A : Set ℝ) (t : ℝ) : ℂ := (if LeftFull A t then 1 else 0) - (if RightFull A t then 1 else 0)

/-- If membership in `A` near `t` on the left / right is governed by `p` / `q`, the jump is the
difference of indicator values. -/
theorem jump_eq_indicator {A : Set ℝ} {t p q : ℝ} (hL : LeftFull A t ↔ p ∈ A)
    (hR : RightFull A t ↔ q ∈ A) :
    jump A t = A.indicator (fun _ => (1 : ℂ)) p - A.indicator (fun _ => (1 : ℂ)) q := by
  unfold jump
  by_cases hp : p ∈ A <;> by_cases hq : q ∈ A <;> simp [hL, hR, hp, hq]

theorem leftFull_iff_mem_of_not_brk {A : Set ℝ} {t : ℝ} (h : ¬ Brk A t) :
    LeftFull A t ↔ t ∈ A := by
  obtain ⟨ε, hε, he⟩ := not_not.mp h
  constructor
  · rintro ⟨δ, hδ, hd⟩
    have h1 : t - min ε δ / 2 ∈ A := hd _ (by have := min_le_right ε δ; have := lt_min hε hδ; linarith)
      (by have := lt_min hε hδ; linarith)
    refine (he _ ?_).mp h1
    have := min_le_left ε δ; have := lt_min hε hδ
    rw [abs_lt]; constructor <;> linarith
  · intro ht
    exact ⟨ε, hε, fun u h1 h2 => (he u (by rw [abs_lt]; constructor <;> linarith)).mpr ht⟩

theorem rightFull_iff_mem_of_not_brk {A : Set ℝ} {t : ℝ} (h : ¬ Brk A t) :
    RightFull A t ↔ t ∈ A := by
  obtain ⟨ε, hε, he⟩ := not_not.mp h
  constructor
  · rintro ⟨δ, hδ, hd⟩
    have h1 : t + min ε δ / 2 ∈ A := hd _ (by have := lt_min hε hδ; linarith)
      (by have := min_le_right ε δ; have := lt_min hε hδ; linarith)
    refine (he _ ?_).mp h1
    have := min_le_left ε δ; have := lt_min hε hδ
    rw [abs_lt]; constructor <;> linarith
  · intro ht
    exact ⟨ε, hε, fun u h1 h2 => (he u (by rw [abs_lt]; constructor <;> linarith)).mpr ht⟩

/-- The jump weight vanishes at points where `A` is locally constant. -/
theorem jump_eq_zero_of_not_brk {A : Set ℝ} {t : ℝ} (h : ¬ Brk A t) : jump A t = 0 := by
  rw [jump_eq_indicator (leftFull_iff_mem_of_not_brk h) (rightFull_iff_mem_of_not_brk h), sub_self]

/-- Membership in `A` is constant on a preconnected set without break points. -/
theorem mem_iff_mem_of_not_brk {A I : Set ℝ} (hI : IsPreconnected I) (h : ∀ t ∈ I, ¬ Brk A t) :
    ∀ u ∈ I, ∀ v ∈ I, (u ∈ A ↔ v ∈ A) := by
  have hsub : I ⊆ interior A ∪ interior Aᶜ := by
    intro t ht
    obtain ⟨ε, hε, he⟩ := not_not.mp (h t ht)
    by_cases hA : t ∈ A
    · left
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
      exact ⟨ε, hε, fun u hu => (he u (by simpa [Real.dist_eq] using hu)).mpr hA⟩
    · right
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
      exact ⟨ε, hε, fun u hu hu' => hA ((he u (by simpa [Real.dist_eq] using hu)).mp hu')⟩
  have hdisj : Disjoint (interior A) (interior Aᶜ) :=
    (disjoint_compl_right (a := A)).mono interior_subset interior_subset
  intro u hu v hv
  rcases hI.subset_or_subset isOpen_interior isOpen_interior hdisj hsub with h1 | h1
  · exact ⟨fun _ => interior_subset (h1 hv), fun _ => interior_subset (h1 hu)⟩
  · exact ⟨fun hx => absurd hx (interior_subset (h1 hu)),
      fun hx => absurd hx (interior_subset (h1 hv))⟩

theorem exists_lt_separating (D : Finset ℝ) (t : ℝ) :
    ∃ u' < t, ∀ s ∈ D, s < t → s < u' := by
  induction D using Finset.induction_on with
  | empty => exact ⟨t - 1, by linarith, by simp⟩
  | insert a D _ ih =>
    obtain ⟨u', hu', h⟩ := ih
    by_cases hat : a < t
    · refine ⟨max u' ((a + t) / 2), max_lt hu' (by linarith), ?_⟩
      intro s hs hst
      rcases Finset.mem_insert.mp hs with rfl | hs
      · exact lt_max_of_lt_right (by linarith)
      · exact lt_max_of_lt_left (h s hs hst)
    · refine ⟨u', hu', ?_⟩
      intro s hs hst
      rcases Finset.mem_insert.mp hs with rfl | hs
      · exact absurd hst hat
      · exact h s hs hst

/-- Counting lemma: the indicator of `A` at `u ∉ D` is minus the sum of the jumps to the left. -/
theorem indicator_eq_neg_sum_jump {A : Set ℝ} {m : ℝ} (hm : ∀ u < m, u ∉ A) {D : Finset ℝ}
    (hD : ∀ t, Brk A t → t ∈ D) :
    ∀ (n : ℕ) (u : ℝ), u ∉ D → (D.filter (· < u)).card = n →
      A.indicator (fun _ => (1 : ℂ)) u = -∑ t ∈ D.filter (· < u), jump A t := by
  intro n
  induction n with
  | zero =>
    intro u hu hcard
    rw [Finset.card_eq_zero] at hcard
    rw [hcard, Finset.sum_empty, neg_zero]
    have hno : ∀ t ∈ Set.Iic u, ¬ Brk A t := by
      intro t ht hb
      have htD := hD t hb
      have hlt : t < u := lt_of_le_of_ne ht (fun h => hu (h ▸ htD))
      have : t ∈ D.filter (· < u) := Finset.mem_filter.mpr ⟨htD, hlt⟩
      rw [hcard] at this
      exact absurd this (Finset.notMem_empty _)
    have hc := mem_iff_mem_of_not_brk isPreconnected_Iic hno u (Set.mem_Iic.mpr le_rfl)
      (min u m - 1) (Set.mem_Iic.mpr (by have := min_le_left u m; linarith))
    have : u ∉ A := fun h => hm _ (by have := min_le_right u m; linarith) (hc.mp h)
    simp [this]
  | succ n ih =>
    intro u hu hcard
    have hne : (D.filter (· < u)).Nonempty := by
      rw [← Finset.card_pos]; omega
    set t := (D.filter (· < u)).max' hne with ht_def
    have htF : t ∈ D.filter (· < u) := Finset.max'_mem _ hne
    obtain ⟨htD, htu⟩ := Finset.mem_filter.mp htF
    have hmax : ∀ s ∈ D, s < u → s ≤ t := fun s hs hsu =>
      Finset.le_max' _ s (Finset.mem_filter.mpr ⟨hs, hsu⟩)
    -- right side
    have hnoR : ∀ s ∈ Set.Ioc t u, ¬ Brk A s := by
      intro s hs hb
      have hsD := hD s hb
      have hlt : s < u := lt_of_le_of_ne hs.2 (fun h => hu (h ▸ hsD))
      exact absurd (hmax s hsD hlt) (not_le.mpr hs.1)
    have hcR := mem_iff_mem_of_not_brk isPreconnected_Ioc hnoR
    have hR : RightFull A t ↔ u ∈ A := by
      constructor
      · rintro ⟨ε, hε, he⟩
        have h1 : min u (t + ε / 2) ∈ A :=
          he _ (lt_min htu (by linarith)) (lt_of_le_of_lt (min_le_right _ _) (by linarith))
        exact (hcR _ ⟨lt_min htu (by linarith), min_le_left _ _⟩ u ⟨htu, le_rfl⟩).mp h1
      · intro huA
        exact ⟨u - t, by linarith, fun s h1 h2 =>
          (hcR s ⟨h1, by linarith⟩ u ⟨htu, le_rfl⟩).mpr huA⟩
    -- left side
    obtain ⟨u', hu't, hsep⟩ := exists_lt_separating D t
    have hu'D : u' ∉ D := fun h => lt_irrefl _ (hsep u' h hu't)
    have hnoL : ∀ s ∈ Set.Ico u' t, ¬ Brk A s := by
      intro s hs hb
      exact absurd (hsep s (hD s hb) hs.2) (not_lt.mpr hs.1)
    have hcL := mem_iff_mem_of_not_brk isPreconnected_Ico hnoL
    have hL : LeftFull A t ↔ u' ∈ A := by
      constructor
      · rintro ⟨ε, hε, he⟩
        have h1 : max u' (t - ε / 2) ∈ A :=
          he _ (lt_of_lt_of_le (by linarith) (le_max_right _ _)) (max_lt hu't (by linarith))
        exact (hcL _ ⟨le_max_left _ _, max_lt hu't (by linarith)⟩ u' ⟨le_rfl, hu't⟩).mp h1
      · intro huA
        exact ⟨t - u', by linarith, fun s h1 h2 =>
          (hcL s ⟨by linarith, h2⟩ u' ⟨le_rfl, hu't⟩).mpr huA⟩
    have hfilt : D.filter (· < u') = (D.filter (· < u)).erase t := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hs, hsu'⟩
        exact ⟨by intro h; rw [h] at hsu'; linarith, hs, by linarith⟩
      · rintro ⟨hst, hs, hsu⟩
        exact ⟨hs, hsep s hs (lt_of_le_of_ne (hmax s hs hsu) hst)⟩
    have hcard' : (D.filter (· < u')).card = n := by
      rw [hfilt, Finset.card_erase_of_mem htF, hcard]; rfl
    have hIH := ih u' hu'D hcard'
    rw [hfilt] at hIH
    rw [← Finset.add_sum_erase _ _ htF, jump_eq_indicator hL hR, hIH]
    ring

/-- FTC on a bounded set that is locally constant off a finite set. -/
theorem integral_deriv_eq_sum_jump {A : Set ℝ} (hA : MeasurableSet A) (hb : Bornology.IsBounded A)
    {D : Finset ℝ} (hD : ∀ t, Brk A t → t ∈ D) {h h' : ℝ → ℂ}
    (hd : ∀ t, HasDerivAt h (h' t) t) (hc : Continuous h') :
    ∫ t in A, h' t = ∑ t ∈ D, jump A t * h t := by
  obtain ⟨M, hM0, hM⟩ :=
    (hb.union (D.finite_toSet.isBounded)).subset_ball_lt 0 (0 : ℝ)
  have hAM : ∀ u ∈ A, |u| < M := fun u hu => by
    simpa using hM (Or.inl hu)
  have hDM : ∀ u ∈ D, |u| < M := fun u hu => by
    simpa using hM (Or.inr (Finset.mem_coe.mpr hu))
  have hm : ∀ u < -M, u ∉ A := fun u hu huA => by
    have := abs_lt.mp (hAM u huA); linarith
  have hcount := indicator_eq_neg_sum_jump hm hD
  have hMA : M ∉ A := fun h => by have := hAM M h; rw [abs_of_pos hM0] at this; linarith
  have hMD : M ∉ D := fun h => by have := hDM M h; rw [abs_of_pos hM0] at this; linarith
  have hfM : D.filter (· < M) = D :=
    Finset.filter_true_of_mem fun t ht => (abs_lt.mp (hDM t ht)).2
  have hsum0 : ∑ t ∈ D, jump A t = 0 := by
    have := hcount _ M hMD rfl
    rw [hfM, Set.indicator_of_notMem hMA] at this
    exact neg_eq_zero.mp this.symm
  have hae : A.indicator h' =ᵐ[volume]
      fun u => ∑ t ∈ D, (-jump A t) * (Set.Ioc t M).indicator h' u := by
    filter_upwards [D.finite_toSet.countable.ae_notMem volume] with u hu
    have hu' : u ∉ D := fun h => hu (Finset.mem_coe.mpr h)
    by_cases huM : u ≤ M
    · have key : ∑ t ∈ D, (-jump A t) * (Set.Ioc t M).indicator h' u
          = (∑ t ∈ D.filter (· < u), -jump A t) * h' u := by
        rw [Finset.sum_mul, Finset.sum_filter]
        refine Finset.sum_congr rfl fun t _ => ?_
        by_cases htu : t < u <;> simp [Set.indicator, Set.mem_Ioc, htu, huM]
      have h1 := hcount _ u hu' rfl
      rw [key, Finset.sum_neg_distrib, ← h1]
      by_cases huA : u ∈ A <;> simp [huA]
    · have huA : u ∉ A := fun h => huM (abs_lt.mp (hAM u h)).2.le
      rw [Set.indicator_of_notMem huA]
      symm
      refine Finset.sum_eq_zero fun t _ => ?_
      rw [Set.indicator_of_notMem (fun h => huM h.2), mul_zero]
  have hint : ∀ t ∈ D, Integrable (fun u => (-jump A t) * (Set.Ioc t M).indicator h' u) volume :=
    fun t _ => ((hc.integrableOn_Ioc).integrable_indicator measurableSet_Ioc).const_mul _
  have hpiece : ∀ t ∈ D, ∫ u, (-jump A t) * (Set.Ioc t M).indicator h' u
      = (-jump A t) * (h M - h t) := by
    intro t ht
    have htM : t ≤ M := (abs_lt.mp (hDM t ht)).2.le
    rw [MeasureTheory.integral_const_mul, integral_indicator measurableSet_Ioc,
      ← intervalIntegral.integral_of_le htM,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hc.intervalIntegrable _ _)]
  rw [← integral_indicator hA, integral_congr_ae hae, integral_finsetSum _ hint,
    Finset.sum_congr rfl hpiece]
  have : ∀ t ∈ D, (-jump A t) * (h M - h t) = jump A t * h t - jump A t * h M := fun t _ => by ring
  rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum0]
  ring

end SemialgMoments.Planar

end
end

#print axioms SemialgMoments.Planar.integral_deriv_eq_sum_jump
