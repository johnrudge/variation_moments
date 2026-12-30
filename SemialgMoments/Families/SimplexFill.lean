module

public import SemialgMoments.Families.Fill

/-!
# Radial structure of a simplex

Triangulation, stage T5j. For an affinely independent `u` and `t ∈ u`, the barycentric coordinate
`bc u · t` and the radial projection `rad u t` form radial data on `conv u` with face
`conv (u.erase t)`.

* `bc_eq_zero_iff`: `bc u p t = 0` iff `p` lies on the opposite face;
* **`simplexFillData`**: the `FillData` structure for continuous bounds `lo ≤ hi`, strictly
  ordered off the face.
-/

@[expose] public section
noncomputable section

set_option linter.deprecated false

open Set Finset Topology

namespace SemialgMoments.Families.OMin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

theorem bc_eq_zero_iff {u : Finset E} (hu : AffineIndependent ℝ ((↑) : u → E)) {t p : E}
    (ht : t ∈ u) (hp : p ∈ convexHull ℝ (↑u : Set E)) :
    bc u p t = 0 ↔ p ∈ convexHull ℝ (↑(u.erase t) : Set E) := by
  constructor
  · intro h0
    obtain ⟨hb0, hb1, hbx⟩ := bc_spec hp
    refine Finset.mem_convexHull'.2 ⟨bc u p, fun v hv => hb0 v (Finset.mem_of_mem_erase hv), ?_, ?_⟩
    · rw [← Finset.add_sum_erase _ _ ht, h0, zero_add] at hb1; exact hb1
    · rw [← Finset.add_sum_erase _ _ ht, h0, zero_smul, zero_add] at hbx; exact hbx
  · intro hq
    obtain ⟨ν, hν0, hν1, hνx⟩ := Finset.mem_convexHull'.1 hq
    set ν' : E → ℝ := fun v => if v = t then 0 else ν v
    have hc : IsCoord u p ν' := by
      refine ⟨fun v hv => ?_, ?_, ?_⟩
      · simp only [ν']; split_ifs with h
        · exact le_rfl
        · exact hν0 v (Finset.mem_erase.2 ⟨h, hv⟩)
      · rw [← Finset.add_sum_erase _ _ ht]
        simp only [ν', if_pos rfl, zero_add]
        rw [Finset.sum_congr rfl fun v hv => if_neg (Finset.ne_of_mem_erase hv)]; exact hν1
      · rw [← Finset.add_sum_erase _ _ ht]
        simp only [ν', if_pos rfl, zero_smul, zero_add]
        rw [Finset.sum_congr rfl fun v hv => by rw [if_neg (Finset.ne_of_mem_erase hv)]]
        exact hνx
    rw [bc_unique hu hc t ht]; simp [ν']

theorem rad_of_bc_zero {u : Finset E} {t p : E} (h : bc u p t = 0) : rad u t p = p := by
  simp [rad, h]

theorem bc_mem_Icc {u : Finset E} {t p : E} (ht : t ∈ u) (hp : p ∈ convexHull ℝ (↑u : Set E)) :
    0 ≤ bc u p t ∧ bc u p t ≤ 1 := by
  obtain ⟨h0, h1, -⟩ := bc_spec hp
  refine ⟨h0 t ht, ?_⟩
  have := Finset.single_le_sum (f := bc u p) (fun v hv => h0 v hv) ht
  rwa [h1] at this

/-- **Radial data of a simplex.** -/
theorem simplexFillData {u : Finset E} (hu : AffineIndependent ℝ ((↑) : u → E)) {t : E}
    (ht : t ∈ u) {lo hi : E → ℝ} (hlo : ContinuousOn lo (convexHull ℝ (↑u : Set E)))
    (hhi : ContinuousOn hi (convexHull ℝ (↑u : Set E)))
    (hle : ∀ p ∈ convexHull ℝ (↑u : Set E), lo p ≤ hi p)
    (hlt : ∀ p ∈ convexHull ℝ (↑u : Set E), 0 < bc u p t → lo p < hi p) :
    FillData (convexHull ℝ (↑u : Set E)) (convexHull ℝ (↑(u.erase t) : Set E))
      (fun p => bc u p t) (rad u t) lo hi where
  sub := convexHull_mono (by simpa using Finset.erase_subset t u)
  cs := continuousOn_bc hu t
  s01 := fun p hp => bc_mem_Icc ht hp
  sF := fun p hp => bc_eq_zero_iff hu ht hp
  cr := continuousOn_rad hu t
  rF := fun p hp hs => rad_mem ht hp hs
  rid := fun p hp => by
    have hpu : p ∈ convexHull ℝ (↑u : Set E) :=
      convexHull_mono (by simpa using Finset.erase_subset t u) hp
    exact rad_of_bc_zero ((bc_eq_zero_iff hu ht hpu).2 hp)
  clo := hlo
  chi := hhi
  le := hle
  lt := hlt

end SemialgMoments.Families.OMin
