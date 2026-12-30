module

public import SemialgMoments.Families.PLFun

/-!
# Barycentric and radial coordinates on a simplex

Triangulation, stage T5h. Let `u` be an affinely independent finite set.

* `bc u p v`: the barycentric coordinate of `p ∈ conv u` at the vertex `v`. It satisfies
  `bc_spec`, `bc_unique`, and **`continuousOn_bc`** (it is continuous on `conv u`).
* For `t ∈ u`, the radial coordinates are `s = bc u p t` and
  `rad u t p = (1 - s)⁻¹ • (p - s • t)`, a point of the opposite face (`rad_mem`), with
  `p = (1 - s) • rad u t p + s • t` (`eq_rad`). The map `rad` is continuous away from `t`
  (`continuousOn_rad`).
-/

@[expose] public section
noncomputable section

set_option linter.deprecated false

open Set Finset Topology

namespace SemialgMoments.Families.OMin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

/-- Convex coordinates. -/
def IsCoord (u : Finset E) (p : E) (μ : E → ℝ) : Prop :=
  (∀ v ∈ u, 0 ≤ μ v) ∧ ∑ v ∈ u, μ v = 1 ∧ ∑ v ∈ u, μ v • v = p

open Classical in
/-- Barycentric coordinates (zero outside `u` and outside `conv u`). -/
def bc (u : Finset E) (p : E) (v : E) : ℝ :=
  if h : ∃ μ, IsCoord u p μ then (if v ∈ u then h.choose v else 0) else 0

theorem bc_spec {u : Finset E} {p : E} (hp : p ∈ convexHull ℝ (↑u : Set E)) :
    IsCoord u p (bc u p) := by
  have h : ∃ μ, IsCoord u p μ := Finset.mem_convexHull'.1 hp
  have hs := h.choose_spec
  have heq : ∀ v ∈ u, bc u p v = h.choose v := fun v hv => by simp [bc, h, hv]
  refine ⟨fun v hv => (heq v hv).symm ▸ hs.1 v hv, ?_, ?_⟩
  · rw [Finset.sum_congr rfl heq]; exact hs.2.1
  · rw [Finset.sum_congr rfl fun v hv => by rw [heq v hv]]; exact hs.2.2

theorem bc_unique {u : Finset E} (hu : AffineIndependent ℝ ((↑) : u → E)) {p : E}
    {μ : E → ℝ} (hμ : IsCoord u p μ) : ∀ v ∈ u, bc u p v = μ v := by
  have hp : p ∈ convexHull ℝ (↑u : Set E) := Finset.mem_convexHull'.2 ⟨μ, hμ⟩
  have hs := bc_spec hp
  exact hu.eq_of_sum_eq_sum_subtype (hs.2.1.trans hμ.2.1.symm) (hs.2.2.trans hμ.2.2.symm)

theorem bc_of_notMem {u : Finset E} {p v : E} (hv : v ∉ u) : bc u p v = 0 := by
  simp [bc, hv]

/-- **Barycentric coordinates are continuous on the simplex.** -/
theorem continuousOn_bc {u : Finset E} (hu : AffineIndependent ℝ ((↑) : u → E)) (v : E) :
    ContinuousOn (fun p => bc u p v) (convexHull ℝ (↑u : Set E)) := by
  rw [← simplexMap_image u]
  refine continuousOn_image_of_comp (isCompact_stdSimplex ℝ u)
    (continuous_simplexMap u).continuousOn ?_
  by_cases hv : v ∈ u
  · have : EqOn ((fun p => bc u p v) ∘ simplexMap u) (fun μ => μ ⟨v, hv⟩) (stdSimplex ℝ u) := by
      intro μ ⟨h0, h1⟩
      simp only [Function.comp]
      rw [bc_unique hu (μ := fun w => if h : w ∈ u then μ ⟨w, h⟩ else 0)
        ⟨fun w hw => by simp [hw, h0], by rw [← Finset.sum_coe_sort u]; simpa using h1,
          by rw [← Finset.sum_coe_sort u]; simp [simplexMap]⟩ v hv]
      simp [hv]
    exact ContinuousOn.congr (continuous_apply _).continuousOn this
  · simp only [bc_of_notMem hv]
    exact continuousOn_const

/-- The radial projection from `t` to the opposite face. -/
def rad (u : Finset E) (t : E) (p : E) : E := (1 - bc u p t)⁻¹ • (p - bc u p t • t)

theorem eq_rad {u : Finset E} {t p : E} (hs : bc u p t ≠ 1) :
    p = (1 - bc u p t) • rad u t p + bc u p t • t := by
  rw [rad, smul_smul, mul_inv_cancel₀ (sub_ne_zero.2 (Ne.symm hs)), one_smul, sub_add_cancel]

theorem rad_coord {u : Finset E} {t p : E} (ht : t ∈ u)
    (hp : p ∈ convexHull ℝ (↑u : Set E)) (hs : bc u p t ≠ 1) :
    IsCoord (u.erase t) (rad u t p) fun v => (1 - bc u p t)⁻¹ * bc u p v := by
  obtain ⟨h0, h1, hx⟩ := bc_spec hp
  set s := bc u p t
  have hs1 : s ≤ 1 := by
    have := Finset.single_le_sum (f := bc u p) (fun v hv => h0 v hv) ht
    rw [h1] at this; exact this
  have hpos : 0 < 1 - s := sub_pos.2 (lt_of_le_of_ne hs1 hs)
  refine ⟨fun v hv => mul_nonneg (inv_nonneg.2 hpos.le) (h0 v (Finset.mem_of_mem_erase hv)),
    ?_, ?_⟩
  · rw [← Finset.mul_sum, ← Finset.sum_erase_add _ _ ht] at *
    have : ∑ v ∈ u.erase t, bc u p v = 1 - s := by linarith
    rw [this, inv_mul_cancel₀ hpos.ne']
  · rw [← Finset.add_sum_erase _ _ ht] at hx
    have hx' : ∑ v ∈ u.erase t, bc u p v • v = p - s • t := eq_sub_of_add_eq' hx
    rw [rad, ← hx', Finset.smul_sum]
    simp only [smul_smul]
    rfl

theorem rad_mem {u : Finset E} {t p : E} (ht : t ∈ u)
    (hp : p ∈ convexHull ℝ (↑u : Set E)) (hs : bc u p t ≠ 1) :
    rad u t p ∈ convexHull ℝ (↑(u.erase t) : Set E) :=
  Finset.mem_convexHull'.2 ⟨_, rad_coord ht hp hs⟩

theorem continuousOn_rad {u : Finset E} (hu : AffineIndependent ℝ ((↑) : u → E)) (t : E) :
    ContinuousOn (rad u t) (convexHull ℝ (↑u : Set E) ∩ {p | bc u p t ≠ 1}) := by
  have hb := (continuousOn_bc hu t).mono (inter_subset_left (t := {p | bc u p t ≠ 1}))
  refine ContinuousOn.smul ?_ (continuousOn_id.sub (hb.smul continuousOn_const))
  refine ((continuousOn_const.sub hb)).inv₀ fun p hp => ?_
  exact sub_ne_zero.2 (Ne.symm hp.2)

end SemialgMoments.Families.OMin
