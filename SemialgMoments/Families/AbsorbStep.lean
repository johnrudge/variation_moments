module

public import SemialgMoments.Families.UnitAbsorb
public import SemialgMoments.Families.CoreV

/-!
# The absorption step

`goodW_absorb`: under `AbsHyp`, goodness of `(z^d g(z|_{z_j=1}), w')` for a suitable locally
analytic `w'` implies goodness of `(x^d g, w)`.
-/

@[expose] public section
noncomputable section

open Complex Filter Topology Set MeasureTheory Function
open OAI.NumberTheory.Transcendence Geo Rect Problem26
open SemialgMoments.Ana

namespace SemialgMoments.ArithVar

variable {N : ℕ}

theorem integrableOn_test {φ : ℝ → ℝ} (hφ : Measurable φ) {B : ℝ} (hB : ∀ r, |φ r| ≤ B)
    {u : BoxSpace N → ℝ} (hu : ContinuousOn u tile) {w : BoxSpace N → ℂ}
    (hw : ContinuousOn w tile) : IntegrableOn (fun x => (φ (u x) : ℂ) * w x) box := by
  obtain ⟨Cw, hCw⟩ := compact_tile.exists_bound_of_continuousOn hw
  have hfin : IsFiniteMeasure (volume.restrict (box : Set (BoxSpace N))) :=
    inferInstanceAs (IsFiniteMeasure (volume.restrict (MonoDens.cube N)))
  have hum : AEMeasurable u (volume.restrict box) :=
    (hu.mono box_tile).aemeasurable Ana.measurableSet_box
  have hm : AEStronglyMeasurable (fun x => (φ (u x) : ℂ) * w x) (volume.restrict box) :=
    ((Complex.measurable_ofReal.comp hφ).comp_aemeasurable hum).aestronglyMeasurable.mul
      ((hw.mono box_tile).aestronglyMeasurable Ana.measurableSet_box)
  refine Integrable.of_bound hm (B * Cw)
    ((ae_restrict_iff' Ana.measurableSet_box).2 (Eventually.of_forall fun x hx => ?_))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul (hB _) (hCw x (box_tile hx)) (norm_nonneg _) (le_trans (abs_nonneg _) (hB 0))

theorem prod_update_pow (x : BoxSpace N) (j : Fin N) (v : ℝ) (d : Fin N → ℕ) :
    ∏ i, update x j v i ^ d i = v ^ d j * ∏ i ∈ Finset.univ.erase j, x i ^ d i := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), update_self]
  congr 1
  exact Finset.prod_congr rfl fun i hi => by rw [update_of_ne (Finset.ne_of_mem_erase hi)]

theorem AbsHyp.psi_pow {j : Fin N} {dn : ℕ} {g : BoxSpace N → ℝ} {O : Set (BoxSpace N)}
    (H : AbsHyp j (dn : ℝ) g O) {x : BoxSpace N} (hx : x ∈ Odom j O) :
    psi j dn g x ^ dn * g (update x j 1) = x j ^ dn * g x := by
  have hdn : (dn : ℝ) ≠ 0 := H.dj_pos.ne'
  have h1 := H.pos x hx.1
  have h2 := H.pos _ hx.2
  simp only [psi, lr, mul_pow, ← Real.exp_nat_mul]
  rw [show (dn : ℝ) * ((Real.log (g x) - Real.log (g (update x j 1))) / dn) =
    Real.log (g x) - Real.log (g (update x j 1)) by field_simp, Real.exp_sub, Real.exp_log h1,
    Real.exp_log h2]
  field_simp

/-- **The absorption step.** -/
theorem goodW_absorb {n : ℕ} (d : Fin (n + 1) → ℕ) (j : Fin (n + 1)) {g : BoxSpace (n + 1) → ℝ}
    {O : Set (BoxSpace (n + 1))} (H : AbsHyp j (d j : ℝ) g O) {w : BoxSpace (n + 1) → ℂ}
    (hw : AnaL w) :
    ∃ w', AnaL w' ∧ (GoodW (fun z => (∏ i, z i ^ d i) * g (update z j 1)) w' →
      GoodW (fun x => (∏ i, x i ^ d i) * g x) w) := by
  set Θ := Theta j (d j : ℝ) g
  set D := Dj j (d j : ℝ) g
  have hT := H.anaL_Theta
  have hw' : AnaL (fun z => w (Θ z) * (((D (Θ z))⁻¹ : ℝ) : ℂ)) := by
    have h1 : AnaL (w ∘ Θ) := hw.comp hT H.Theta_mapsTo
    have hDg : AnaG (fun x => (D x)⁻¹) := AnaG.inv ⟨D, Odom j O, H.isOpen_Odom, H.sub_Odom,
      fun x hx => H.ana_Dj hx, fun _ _ => rfl⟩ (fun x hx => H.Dj_pos hx)
    exact h1.mul (hDg.anaL.comp hT H.Theta_mapsTo).ofReal
  refine ⟨_, hw', fun h => GoodI.congr h ⟨1, one_pos, fun φ hφ => ?_⟩⟩
  obtain ⟨hφm, ⟨B, hB⟩, -⟩ := hφ
  have hupd : ContinuousOn (fun z : BoxSpace (n + 1) => g (update z j 1)) tile :=
    H.ana.continuousOn.comp (continuous_id.update j continuous_const).continuousOn
      fun z hz => H.sub (update_mem_tile hz j (right_mem_Icc.2 zero_le_one))
  have hprod : Continuous fun z : BoxSpace (n + 1) => ∏ i, z i ^ d i :=
    continuous_finsetProd _ fun i _ => (continuous_apply i).pow _
  have hu' : ContinuousOn (fun z : BoxSpace (n + 1) => (∏ i, z i ^ d i) * g (update z j 1)) tile :=
    hprod.continuousOn.mul hupd
  have hu : ContinuousOn (fun z : BoxSpace (n + 1) => (∏ i, z i ^ d i) * g z) tile :=
    hprod.continuousOn.mul (H.ana.continuousOn.mono H.sub)
  have hder : ∀ y ∈ (box : Set (BoxSpace n)), ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s => psi j (d j : ℝ) g (j.insertNth s y)) (D (j.insertNth t y)) t := by
    intro y hy t ht
    have hx := insertNth_mem_tile j ht hy
    have := H.hasDerivAt_psi (H.sub_Odom hx)
    simp only [Fin.update_insertNth, Fin.insertNth_apply_same] at this
    exact this
  show ∫ x in box, ((φ ((∏ i, x i ^ d i) * g (update x j 1)) : ℝ) : ℂ) *
      (w (Θ x) * (((D (Θ x))⁻¹ : ℝ) : ℂ)) =
    ∫ x in box, ((φ ((∏ i, x i ^ d i) * g x) : ℝ) : ℂ) * w x
  refine integral_subst_coord j (ψ := psi j (d j : ℝ) g) (D := D)
    (fun y hy t ht => (hder y hy t ht).continuousAt.continuousWithinAt)
    (fun y hy t ht => hder y hy t (Ioo_subset_Icc_self ht))
    (fun x hx => H.Dj_pos (box_tile hx))
    (fun y _ => H.psi_zero (Fin.insertNth_apply_same _ _ _))
    (fun y _ => H.psi_one (Fin.insertNth_apply_same _ _ _))
    (integrableOn_test hφm hB hu' hw'.continuousOn)
    (integrableOn_test hφm hB hu hw.continuousOn) fun x hx => ?_
  have hxt := box_tile hx
  have hxO := H.sub_Odom hxt
  have hΘ : Θ (Psi j (d j : ℝ) g x) = x := H.Theta_Psi hxt
  have hu_eq : (∏ i, Psi j (d j : ℝ) g x i ^ d i) * g (update (Psi j (d j : ℝ) g x) j 1) =
      (∏ i, x i ^ d i) * g x := by
    simp only [Psi, update_idem]
    rw [prod_update_pow, ← Finset.mul_prod_erase Finset.univ (fun i => x i ^ d i)
      (Finset.mem_univ j)]
    have := H.psi_pow hxO
    linear_combination (∏ i ∈ Finset.univ.erase j, x i ^ d i) * this
  show ((φ ((∏ i, Psi j (d j : ℝ) g x i ^ d i) * g (update (Psi j (d j : ℝ) g x) j 1)) : ℝ) : ℂ) *
      (w (Θ (Psi j (d j : ℝ) g x)) * (((D (Θ (Psi j (d j : ℝ) g x)))⁻¹ : ℝ) : ℂ)) * (D x : ℂ) =
    ((φ ((∏ i, x i ^ d i) * g x) : ℝ) : ℂ) * w x
  rw [hu_eq, hΘ]
  have hD0 : (D x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (H.Dj_pos hxt).ne'
  push_cast
  field_simp

end SemialgMoments.ArithVar
