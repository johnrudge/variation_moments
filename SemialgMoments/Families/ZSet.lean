module

public import SemialgMoments.Families.CylHyps

/-!
# Fibrewise frontiers of a closure

Hardt over `(0, ε)`, stage H8.

* `exists_frontier_between`: a set of reals containing `a` but not `b` has a frontier point
  between them.
* **`frontier_fibre_closure`**: the fibrewise frontier of `closure A` lies in the closure of the
  fibrewise frontier of `A`. This handles the slice `r = 0` of `closure (S ∩ {0 < r ≤ ε})`.
-/

@[expose] public section
noncomputable section

open Set Topology Metric

namespace SemialgMoments.Families.OMin

theorem exists_frontier_between {s : Set ℝ} {a b : ℝ} (ha : a ∈ s) (hb : b ∉ s) :
    ∃ z ∈ uIcc a b, z ∈ frontier s := by
  by_contra h
  push Not at h
  exact hb ((mem_iff_of_preconnected isPreconnected_uIcc h left_mem_uIcc right_mem_uIcc).1 ha)

/-- The fibrewise frontier of a set. -/
def fibFr {Y : Type*} (A : Set (Y × ℝ)) : Set (Y × ℝ) :=
  {w | w.2 ∈ frontier {y | (w.1, y) ∈ A}}

/-- **The fibrewise frontier of a closure.** -/
theorem frontier_fibre_closure {Y : Type*} [PseudoMetricSpace Y] (A : Set (Y × ℝ)) :
    fibFr (closure A) ⊆ closure (fibFr A) := by
  rintro ⟨x, y0⟩ hw
  simp only [fibFr, Set.mem_ofPred_eq] at hw
  have hfc : IsClosed {y | (x, y) ∈ closure A} :=
    isClosed_closure.preimage (Continuous.prodMk_right x)
  have hy0 : (x, y0) ∈ closure A := by
    have := frontier_subset_closure hw
    rw [hfc.closure_eq] at this; exact this
  rw [Metric.mem_closure_iff]
  intro δ hδ
  -- a nearby point of the fibre outside the closure
  have hc : y0 ∈ closure {y | (x, y) ∈ closure A}ᶜ := by
    rw [← frontier_compl] at hw; exact frontier_subset_closure hw
  obtain ⟨y1, hy1, hy1d⟩ := Metric.mem_closure_iff.1 hc (δ / 2) (half_pos hδ)
  have hy1' : (x, y1) ∉ closure A := hy1
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl (x, y1) hy1'
  -- a nearby point of `A`
  obtain ⟨w', hw'A, hw'd⟩ := Metric.mem_closure_iff.1 hy0 (min η (δ / 2)) (lt_min hη (half_pos hδ))
  obtain ⟨x', y'⟩ := w'
  have hd : max (dist x x') (dist y0 y') < min η (δ / 2) := by
    rw [Prod.dist_eq] at hw'd; exact hw'd
  have hxx : dist x x' < min η (δ / 2) := lt_of_le_of_lt (le_max_left _ _) hd
  have hyy : dist y0 y' < min η (δ / 2) := lt_of_le_of_lt (le_max_right _ _) hd
  have hx'y1 : (x', y1) ∉ A := by
    intro hA
    have hin : (x', y1) ∈ ball (x, y1) η := by
      rw [mem_ball, Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_comm]
      exact lt_of_lt_of_le hxx (min_le_left _ _)
    exact hball hin (subset_closure hA)
  obtain ⟨z, hz, hzf⟩ := exists_frontier_between (s := {y | (x', y) ∈ A}) hw'A hx'y1
  refine ⟨(x', z), hzf, ?_⟩
  rw [Prod.dist_eq]
  refine max_lt (lt_of_lt_of_le hxx ((min_le_right _ _).trans (half_le_self hδ.le))) ?_
  -- `z` lies between `y'` and `y1`, both within `δ / 2` of `y0`
  have h1 : |y0 - y'| < δ / 2 := by
    rw [← Real.dist_eq]; exact lt_of_lt_of_le hyy (min_le_right _ _)
  have h2 : |y1 - y0| < δ / 2 := by rw [← Real.dist_eq, dist_comm]; exact hy1d
  rw [Real.dist_eq]
  rcases le_total y' y1 with h | h
  · rw [uIcc_of_le h] at hz
    rw [abs_lt] at h1 h2 ⊢; constructor <;> linarith [hz.1, hz.2]
  · rw [uIcc_of_ge h] at hz
    rw [abs_lt] at h1 h2 ⊢; constructor <;> linarith [hz.1, hz.2]

end SemialgMoments.Families.OMin
