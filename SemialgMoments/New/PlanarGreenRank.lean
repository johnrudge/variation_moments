module

public import Mathlib.Data.Finset.Max
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Rank of a point in a finite set of reals

* `Rk T k t`: first-order recursive formulation of "`t` satisfies `T` and exactly `k` points
  below `t` satisfy `T`".
* `rk_iff_card`: for `T = (· ∈ D)` with `D` a finset, this is the cardinality statement.
* `rk_unique`: the point of rank `k` is unique.
* `sum_eq_sum_rk`: a sum over a finite set of reals, reorganised by rank.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments.Planar

/-- `Rk T k t`: `t` satisfies `T` and exactly `k` points below `t` satisfy `T`
(first-order recursive formulation). -/
def Rk (T : ℝ → Prop) : ℕ → ℝ → Prop
  | 0, t => T t ∧ ∀ u : ℝ, u < t → ¬ T u
  | k + 1, t => T t ∧ ∃ u : ℝ, u < t ∧ Rk T k u ∧ ∀ w : ℝ, u < w → w < t → ¬ T w

theorem rk_iff_card (D : Finset ℝ) (k : ℕ) (t : ℝ) :
    Rk (fun u => u ∈ D) k t ↔ t ∈ D ∧ (D.filter (fun u => u < t)).card = k := by
  induction k generalizing t with
  | zero =>
    simp only [Rk, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    refine and_congr_right fun _ => ⟨fun h u hu hut => h u hut hu, fun h u hut hu => h hu hut⟩
  | succ k ih =>
    simp only [Rk]
    refine and_congr_right fun ht => ⟨?_, ?_⟩
    · rintro ⟨u, hut, hRk, hgap⟩
      obtain ⟨huD, hcard⟩ := (ih u).1 hRk
      have hEq : D.filter (fun x => x < t) = insert u (D.filter (fun x => x < u)) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hxD, hxt⟩
          rcases lt_trichotomy x u with h | h | h
          · exact Or.inr ⟨hxD, h⟩
          · exact Or.inl h
          · exact absurd hxD (hgap x h hxt)
        · rintro (rfl | ⟨hxD, hxu⟩)
          · exact ⟨huD, hut⟩
          · exact ⟨hxD, hxu.trans hut⟩
      rw [hEq, Finset.card_insert_of_notMem (by simp), hcard]
    · intro hcard
      have hne : (D.filter (fun x => x < t)).Nonempty := by
        rw [← Finset.card_pos, hcard]; exact Nat.succ_pos k
      set S := D.filter (fun x => x < t) with hS
      have huS : S.max' hne ∈ S := Finset.max'_mem S hne
      obtain ⟨huD, hut⟩ := Finset.mem_filter.1 huS
      refine ⟨S.max' hne, hut, (ih _).2 ⟨huD, ?_⟩, ?_⟩
      · have hEq : D.filter (fun x => x < S.max' hne) = S.erase (S.max' hne) := by
          ext x
          simp only [hS, Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨hxD, hxu⟩
            exact ⟨hxu.ne, hxD, hxu.trans hut⟩
          · rintro ⟨hne', hxD, hxt⟩
            exact ⟨hxD, lt_of_le_of_ne
              (Finset.le_max' S x (Finset.mem_filter.2 ⟨hxD, hxt⟩)) hne'⟩
        rw [hEq, Finset.card_erase_of_mem huS, hcard]; rfl
      · intro w huw hwt hwD
        exact absurd (Finset.le_max' S w (Finset.mem_filter.2 ⟨hwD, hwt⟩)) (not_le.2 huw)

/-- The rank map is strictly monotone. -/
theorem card_filter_lt_of_lt {D : Finset ℝ} {t t' : ℝ} (ht : t ∈ D) (h : t < t') :
    (D.filter (fun u => u < t)).card < (D.filter (fun u => u < t')).card := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.2 ⟨fun x hx => ?_, fun hEq => ?_⟩
  · obtain ⟨hxD, hxt⟩ := Finset.mem_filter.1 hx
    exact Finset.mem_filter.2 ⟨hxD, hxt.trans h⟩
  · have : t ∈ D.filter (fun u => u < t) := hEq ▸ Finset.mem_filter.2 ⟨ht, h⟩
    exact lt_irrefl _ (Finset.mem_filter.1 this).2

/-- The rank of a point of `D` is less than `D.card`. -/
theorem card_filter_lt_card {D : Finset ℝ} {t : ℝ} (ht : t ∈ D) :
    (D.filter (fun u => u < t)).card < D.card := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.filter_subset _ _, fun hEq => ?_⟩
  have : t ∈ D.filter (fun u => u < t) := by rw [hEq]; exact ht
  exact lt_irrefl _ (Finset.mem_filter.1 this).2

theorem rk_congr {T : ℝ → Prop} {D : Finset ℝ} (hT : ∀ u, T u ↔ u ∈ D) :
    Rk T = Rk (fun u => u ∈ D) := by
  have : T = fun u => u ∈ D := funext fun u => propext (hT u)
  rw [this]

theorem rk_unique {T : ℝ → Prop} {D : Finset ℝ} (hT : ∀ u, T u ↔ u ∈ D) {k : ℕ} {t t' : ℝ}
    (h : Rk T k t) (h' : Rk T k t') : t = t' := by
  rw [rk_congr hT] at h h'
  obtain ⟨ht, hc⟩ := (rk_iff_card D k t).1 h
  obtain ⟨ht', hc'⟩ := (rk_iff_card D k t').1 h'
  rcases lt_trichotomy t t' with hlt | heq | hlt
  · have := card_filter_lt_of_lt ht hlt; omega
  · exact heq
  · have := card_filter_lt_of_lt ht' hlt; omega

open Classical in
/-- A sum over a finite set of reals, reorganised by rank. -/
theorem sum_eq_sum_rk {T : ℝ → Prop} {D : Finset ℝ} (hT : ∀ u, T u ↔ u ∈ D) {K : ℕ}
    (hK : D.card ≤ K) (w : ℝ → ℂ) :
    ∑ t ∈ D, w t =
      ∑ k ∈ Finset.range K, if h : ∃ t, Rk T k t then w (Classical.choose h) else 0 := by
  set ρ : ℝ → ℕ := fun t => (D.filter (fun u => u < t)).card with hρ
  have hRk : ∀ t ∈ D, Rk T (ρ t) t := fun t ht => by
    rw [rk_congr hT]; exact (rk_iff_card D _ t).2 ⟨ht, rfl⟩
  have hinj : Set.InjOn ρ (D : Set ℝ) := fun a ha b hb hab =>
    rk_unique hT (hRk a ha) (hab ▸ hRk b hb)
  have hsub : D.image ρ ⊆ Finset.range K := fun k hk => by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hk
    exact Finset.mem_range.2 ((card_filter_lt_card ht).trans_le hK)
  rw [← Finset.sum_subset hsub, Finset.sum_image hinj]
  · refine Finset.sum_congr rfl fun t ht => ?_
    have hex : ∃ t', Rk T (ρ t) t' := ⟨t, hRk t ht⟩
    rw [dite_eq_left hex]
    exact congrArg w (rk_unique hT (hRk t ht) (Classical.choose_spec hex))
  · intro k _ hk
    rw [dite_eq_right]
    rintro ⟨t, ht⟩
    rw [rk_congr hT] at ht
    obtain ⟨htD, hc⟩ := (rk_iff_card D k t).1 ht
    exact hk (Finset.mem_image.2 ⟨t, htD, hc⟩)

end SemialgMoments.Planar

end
end

#print axioms SemialgMoments.Planar.rk_iff_card
#print axioms SemialgMoments.Planar.rk_unique
#print axioms SemialgMoments.Planar.sum_eq_sum_rk
