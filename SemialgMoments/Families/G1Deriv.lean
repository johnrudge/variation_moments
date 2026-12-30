module

public import SemialgMoments.Families.G1Region
public import SemialgMoments.New.MassLoc

/-!
# The partial derivative of a prepared function

For `φ = y^a u` with `a ≥ 0`, `a_j ≥ 1`, `u ≥ κ` and `u` `L`-Lipschitz, the partial derivative
`∂_jφ(y)` is at least `(κ/2) y_j^{a_j-1} ∏_{i≠j} y_i^{a_i}` when `y_j L ≤ κ/2`.
-/

@[expose] public section
noncomputable section

open Set Filter Topology
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Rect (BoxSpace box tile mem_box box_tile open_box laur)

namespace SemialgMoments.Growth1Gen

variable {N : ℕ}

theorem laur_update (a : Fin N → ℤ) (y : BoxSpace N) (j : Fin N) (s : ℝ) :
    laur a (Function.update y j s) = s ^ a j * ∏ i ∈ Finset.univ.erase j, y i ^ a i := by
  unfold laur
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

theorem hasDerivAt_update' (y : BoxSpace N) (j : Fin N) (s : ℝ) :
    HasDerivAt (fun s => Function.update y j s) (Pi.single j 1) s := by
  rw [hasDerivAt_pi]
  intro i
  by_cases h : i = j
  · subst h; simpa using hasDerivAt_id' s
  · simpa [Function.update_of_ne h, Pi.single_apply, h] using hasDerivAt_const s (y i)

theorem box_mem_nhds_tile {y : BoxSpace N} (hy : y ∈ box) : (tile : Set (BoxSpace N)) ∈ 𝓝 y :=
  Filter.mem_of_superset (open_box.mem_nhds hy) box_tile

/-- **Lower bound for the partial derivative.** -/
theorem deriv_lower {a : Fin N → ℤ} (ha : 0 ≤ a) {u : BoxSpace N → ℝ} (hu : ContDiffOn ℝ 1 u tile)
    {L : NNReal} (hL : LipschitzOnWith L u tile) {j : Fin N} (hj : 1 ≤ a j) {y : BoxSpace N}
    (hy : y ∈ box) {κ : ℝ} (hκ : κ ≤ u y) (hyL : y j * L ≤ κ / 2) :
    κ / 2 * (y j ^ (a j - 1) * ∏ i ∈ Finset.univ.erase j, y i ^ a i) ≤
      fderiv ℝ (fun z => laur a z * u z) y (Pi.single j 1) := by
  have hyj : 0 < y j := ((mem_box.mp hy) j).1
  set P := ∏ i ∈ Finset.univ.erase j, y i ^ a i with hP
  have hP0 : 0 ≤ P := Finset.prod_nonneg fun i _ => zpow_nonneg ((mem_box.mp hy) i).1.le _
  have hud : DifferentiableAt ℝ u y :=
    (hu.contDiffAt (box_mem_nhds_tile hy)).differentiableAt one_ne_zero
  have hlaurd : DifferentiableAt ℝ (laur a) y :=
    ((SemialgMoments.R.Rect.laur_gate ha).smooth.contDiffAt
      (box_mem_nhds_tile hy)).differentiableAt (by simp)
  have hfd : DifferentiableAt ℝ (fun z => laur a z * u z) y := hlaurd.mul hud
  -- the derivative along the line through `y` in direction `e_j`
  have hupd : HasDerivAt (fun s => Function.update y j s) (Pi.single j 1) (y j) :=
    hasDerivAt_update' y j (y j)
  have h1 : HasDerivAt (fun s => laur a (Function.update y j s) * u (Function.update y j s))
      (fderiv ℝ (fun z => laur a z * u z) y (Pi.single j 1)) (y j) := by
    have hfd' : HasFDerivAt (fun z => laur a z * u z) (fderiv ℝ (fun z => laur a z * u z) y)
        (Function.update y j (y j)) := by
      rw [Function.update_eq_self]; exact hfd.hasFDerivAt
    exact hfd'.comp_hasDerivAt (y j) hupd
  set u' := fderiv ℝ u y (Pi.single j 1)
  have hw : HasDerivAt (fun s => u (Function.update y j s)) u' (y j) := by
    have hud' : HasFDerivAt u (fderiv ℝ u y) (Function.update y j (y j)) := by
      rw [Function.update_eq_self]; exact hud.hasFDerivAt
    exact hud'.comp_hasDerivAt (y j) hupd
  have hz : HasDerivAt (fun s : ℝ => s ^ a j) ((a j : ℝ) * y j ^ (a j - 1)) (y j) :=
    hasDerivAt_zpow (a j) (y j) (Or.inl hyj.ne')
  have h2 : HasDerivAt (fun s => laur a (Function.update y j s) * u (Function.update y j s))
      ((a j : ℝ) * y j ^ (a j - 1) * P * u y + y j ^ a j * P * u') (y j) := by
    have := (hz.mul_const P).mul hw
    simp only [laur_update, ← hP]
    convert this using 1
    simp [Function.update_eq_self]
  rw [h1.unique h2]
  -- the estimate
  have hu' : |u'| ≤ L := by
    have h := norm_fderiv_le_of_lipschitzOn ℝ (box_mem_nhds_tile hy) hL
    calc |u'| = ‖fderiv ℝ u y (Pi.single j 1)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ u y‖ * ‖(Pi.single j 1 : BoxSpace N)‖ := (fderiv ℝ u y).le_opNorm _
      _ ≤ L * 1 := by
          refine mul_le_mul h ?_ (norm_nonneg _) L.coe_nonneg
          rw [Pi.norm_single, norm_one]
      _ = L := mul_one _
  have hyz : y j ^ a j = y j * y j ^ (a j - 1) := by
    rw [← zpow_one_add₀ hyj.ne']; ring_nf
  have hpow0 : 0 ≤ y j ^ (a j - 1) := zpow_nonneg hyj.le _
  have hκ0 : 0 ≤ κ := by
    have := mul_nonneg hyj.le L.coe_nonneg; linarith
  have ha1 : (1 : ℝ) ≤ a j := by exact_mod_cast hj
  have key : κ / 2 ≤ (a j : ℝ) * u y + y j * u' := by
    have h3 : -(y j * L) ≤ y j * u' := by
      have := neg_abs_le u'
      nlinarith [hyj.le]
    have h4 : u y ≤ (a j : ℝ) * u y := le_mul_of_one_le_left (hκ0.trans hκ) ha1
    linarith
  calc κ / 2 * (y j ^ (a j - 1) * P)
      ≤ ((a j : ℝ) * u y + y j * u') * (y j ^ (a j - 1) * P) :=
        mul_le_mul_of_nonneg_right key (mul_nonneg hpow0 hP0)
    _ = (a j : ℝ) * y j ^ (a j - 1) * P * u y + y j ^ a j * P * u' := by
        rw [hyz]; ring

end SemialgMoments.Growth1Gen

end
