module

public import SemialgMoments.Families.AnaFun
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Subdividing the unit cube

`∫_box f = Σ_k L^{-N} ∫_box f((k + x)/L)`, the sum over the `L^N` grid cells.
-/

@[expose] public section
noncomputable section

open Set Filter Topology MeasureTheory
open OAI.NumberTheory.Transcendence Rect

namespace SemialgMoments.Ana

variable {N : ℕ}

/-- The affine chart of the grid cell `k`. -/
def aff (L : ℕ) (k : Fin N → Fin L) (x : BoxSpace N) : BoxSpace N :=
  fun i => ((k i : ℝ) + x i) / L

/-- The open grid cell `k`. -/
def cell (L : ℕ) (k : Fin N → Fin L) : Set (BoxSpace N) :=
  univ.pi fun i => Ioo ((k i : ℝ) / L) (((k i : ℝ) + 1) / L)

variable {L : ℕ}

theorem mem_box_iff_aff (hL : 0 < L) (k : Fin N → Fin L) (x : BoxSpace N) :
    x ∈ box ↔ aff L k x ∈ cell L k := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  simp only [box, cell, aff, mem_univ_pi, mem_Ioo]
  refine forall_congr' fun i => ?_
  rw [div_lt_div_iff_of_pos_right hL', div_lt_div_iff_of_pos_right hL']
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem aff_eq (k : Fin N → Fin L) (x : BoxSpace N) :
    aff L k x = (L : ℝ)⁻¹ • (x + fun i => (k i : ℝ)) := by
  funext i; simp only [aff, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring

theorem measurableSet_cell (k : Fin N → Fin L) : MeasurableSet (cell L k) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioo

theorem measurableSet_box : MeasurableSet (box : Set (BoxSpace N)) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioo

/-- Change of variables to a cell. -/
theorem integral_aff (hL : 0 < L) (k : Fin N → Fin L) (f : BoxSpace N → ℂ) :
    ∫ x in box, f (aff L k x) = (L : ℝ) ^ N • ∫ y in cell L k, f y := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  set g := (cell L k).indicator f
  have h1 : ∫ x in box, f (aff L k x) = ∫ x, g ((L : ℝ)⁻¹ • (x + fun i => (k i : ℝ))) := by
    rw [← integral_indicator measurableSet_box]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [g, ← aff_eq]
    by_cases hx : x ∈ box
    · rw [indicator_of_mem hx, indicator_of_mem ((mem_box_iff_aff hL k x).1 hx)]
    · rw [indicator_of_notMem hx, indicator_of_notMem (fun h => hx ((mem_box_iff_aff hL k x).2 h))]
  rw [h1, integral_add_right_eq_self (fun x => g ((L : ℝ)⁻¹ • x)), Measure.integral_comp_smul,
    Module.finrank_fin_fun, integral_indicator (measurableSet_cell k), inv_pow, inv_inv,
    abs_of_pos (by positivity)]

theorem cell_disjoint : Pairwise (Function.onFun Disjoint (cell (N := N) L)) := by
  intro k k' hkk'
  obtain ⟨i, hi⟩ : ∃ i, k i ≠ k' i := by
    by_contra h; push Not at h; exact hkk' (funext h)
  rw [Function.onFun, Set.disjoint_left]
  intro x hx hx'
  have a := (mem_univ_pi.1 hx) i
  have b := (mem_univ_pi.1 hx') i
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi) with h | h
  · have h' : ((k i : ℕ) : ℝ) + 1 ≤ (k' i : ℕ) := by exact_mod_cast h
    have := lt_trans b.1 a.2
    rw [div_lt_div_iff_of_pos_right (by
      have : 0 < L := Fin.pos (k i); exact_mod_cast this)] at this
    linarith
  · have h' : ((k' i : ℕ) : ℝ) + 1 ≤ (k i : ℕ) := by exact_mod_cast h
    have := lt_trans a.1 b.2
    rw [div_lt_div_iff_of_pos_right (by
      have : 0 < L := Fin.pos (k i); exact_mod_cast this)] at this
    linarith

theorem cell_subset (hL : 0 < L) (k : Fin N → Fin L) : cell L k ⊆ box := by
  intro x hx
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  refine mem_box.2 fun i => ?_
  have h := (mem_univ_pi.1 hx) i
  have hk : ((k i : ℕ) : ℝ) + 1 ≤ L := by exact_mod_cast (k i).isLt
  constructor
  · exact lt_of_le_of_lt (by positivity) h.1
  · exact lt_of_lt_of_le h.2 (by rw [div_le_one hL']; exact hk)

theorem volume_hyperplane (i : Fin N) (c : ℝ) : volume {x : BoxSpace N | x i = c} = 0 := by
  have : {x : BoxSpace N | x i = c} = univ.pi (Function.update (fun _ : Fin N => (univ : Set ℝ)) i ({c} : Set ℝ)) := by
    ext x
    simp only [Set.mem_ofPred_eq, mem_univ_pi]
    constructor
    · intro h j
      by_cases hj : j = i
      · subst hj; simp [h]
      · simp [Function.update_of_ne hj]
    · intro h; simpa using h i
  rw [this, volume_pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

theorem box_ae_eq_cells (hL : 0 < L) :
    (box : Set (BoxSpace N)) =ᵐ[volume] ⋃ k, cell L k := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  refine (ae_eq_set.2 ⟨?_, ?_⟩)
  · have hsub : box \ ⋃ k, cell L k ⊆
        ⋃ i : Fin N, ⋃ j : Fin (L + 1), {x : BoxSpace N | x i = (j : ℝ) / L} := by
      intro x ⟨hx, hnot⟩
      by_contra hH
      simp only [mem_iUnion, Set.mem_ofPred_eq, not_exists] at hH
      refine hnot (mem_iUnion.2 ⟨fun i => ⟨⌊L * x i⌋₊, ?_⟩, mem_univ_pi.2 fun i => ?_⟩)
      · have h1 := (mem_box.1 hx) i
        have : L * x i < L := by nlinarith [h1.2]
        exact (Nat.floor_lt (by nlinarith [h1.1])).2 (by exact_mod_cast this)
      · have h1 := (mem_box.1 hx) i
        have h0 : 0 ≤ L * x i := by nlinarith [h1.1]
        have hf1 := Nat.floor_le h0
        have hf2 := Nat.lt_floor_add_one (L * x i)
        have hlt : ⌊L * x i⌋₊ < L + 1 := by
          have : L * x i < L := by nlinarith [h1.2]
          have := (Nat.floor_lt h0).2 (by exact_mod_cast this : L * x i < (L : ℕ))
          omega
        have hne := hH i ⟨⌊L * x i⌋₊, hlt⟩
        simp only at hne
        constructor
        · rw [div_lt_iff₀ hL']
          refine lt_of_le_of_ne (le_of_le_of_eq hf1 (mul_comm _ _)) fun h => hne ?_
          rw [eq_div_iff hL'.ne']; linarith
        · rw [lt_div_iff₀ hL']; exact lt_of_eq_of_lt (mul_comm _ _) hf2
    refine measure_mono_null hsub (measure_iUnion_null fun i => measure_iUnion_null fun j =>
      volume_hyperplane i _)
  · rw [Set.sdiff_eq_empty.2 (iUnion_subset fun k => cell_subset hL k), measure_empty]

/-- **Subdivision of the cube.** -/
theorem integral_subdiv (hL : 0 < L) {f : BoxSpace N → ℂ} (hf : IntegrableOn f box) :
    ∫ x in box, f x = ∑ k : Fin N → Fin L, ((L : ℝ) ^ N)⁻¹ • ∫ x in box, f (aff L k x) := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  rw [setIntegral_congr_set (box_ae_eq_cells hL), integral_iUnion_fintype measurableSet_cell
    cell_disjoint fun k => hf.mono_set (cell_subset hL k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_aff hL, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]

end SemialgMoments.Ana
