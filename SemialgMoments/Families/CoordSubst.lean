module

public import SemialgMoments.Families.GoodW
public import SemialgMoments.Families.CubeGrid

/-!
# Substitution in one coordinate of the unit cube

`integral_subst_coord`: if `t ↦ ψ(x)` (with `t = x_j`) is, for every choice of the other
coordinates, a `C¹` increasing bijection of `[0,1]` with derivative `D > 0`, then
`∫_box F = ∫_box G` whenever `G x = F (update x j (ψ x)) * D x`.
-/

@[expose] public section
noncomputable section

open Complex Filter Topology Set MeasureTheory Function
open OAI.NumberTheory.Transcendence Geo Rect Problem26

namespace SemialgMoments.ArithVar

variable {n : ℕ}

/-- Inserting the coordinate `j`. -/
def insE (j : Fin (n + 1)) : BoxSpace n × ℝ ≃ᵐ BoxSpace (n + 1) :=
  MeasurableEquiv.prodComm.trans (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) j).symm

theorem insE_apply (j : Fin (n + 1)) (p : BoxSpace n × ℝ) : insE j p = j.insertNth p.2 p.1 := rfl

theorem insE_mp (j : Fin (n + 1)) : MeasurePreserving (insE j) (volume.prod volume) volume :=
  ((volume_preserving_piFinSuccAbove (fun _ => ℝ) j).symm _).comp
    (Measure.measurePreserving_swap (μ := (volume : Measure (BoxSpace n))) (ν := (volume : Measure ℝ)))

theorem insertNth_mem_box (j : Fin (n + 1)) {t : ℝ} {y : BoxSpace n} :
    j.insertNth t y ∈ (box : Set (BoxSpace (n + 1))) ↔ t ∈ Ioo 0 1 ∧ y ∈ box := by
  simp only [mem_box]
  rw [Fin.forall_iff_succAbove j]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

theorem insE_preimage_box (j : Fin (n + 1)) : insE j ⁻¹' box = box ×ˢ Ioo 0 1 := by
  ext p; simp only [mem_preimage, insE_apply, insertNth_mem_box, mem_prod]; tauto

theorem box_fubini_at (j : Fin (n + 1)) {f : BoxSpace (n + 1) → ℂ} (hf : IntegrableOn f box) :
    ∫ x in box, f x = ∫ y in box, ∫ t in Ioo 0 1, f (j.insertNth t y) := by
  have h1 := (insE_mp j).setIntegral_preimage_emb (insE j).measurableEmbedding f box
  rw [← h1, insE_preimage_box]
  have hi : IntegrableOn (f ∘ insE j) (box ×ˢ Ioo 0 1) (volume.prod volume) := by
    rw [← insE_preimage_box]
    exact ((insE_mp j).integrableOn_comp_preimage (insE j).measurableEmbedding).2 hf
  exact setIntegral_prod (fun p => f (insE j p)) hi

/-- One-dimensional substitution on `(0,1)`. -/
theorem subst_Ioo {ψ D : ℝ → ℝ} (hc : ContinuousOn ψ (Icc 0 1))
    (hd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt ψ (D t) t) (hD : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < D t)
    (h0 : ψ 0 = 0) (h1 : ψ 1 = 1) (G : ℝ → ℂ) :
    ∫ s in Ioo 0 1, G s = ∫ t in Ioo 0 1, (D t : ℂ) * G (ψ t) := by
  have hmono : StrictMonoOn ψ (Icc 0 1) := strictMonoOn_of_deriv_pos (convex_Icc 0 1) hc
    fun x hx => by
      rw [interior_Icc] at hx; rw [(hd x hx).deriv]; exact hD x hx
  have himg : ψ '' Ioo 0 1 = Ioo 0 1 := by
    apply Subset.antisymm
    · rintro _ ⟨t, ht, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [← h0]; exact hmono (left_mem_Icc.2 zero_le_one) (Ioo_subset_Icc_self ht) ht.1
      · rw [← h1]; exact hmono (Ioo_subset_Icc_self ht) (right_mem_Icc.2 zero_le_one) ht.2
    · have := intermediate_value_Ioo (zero_le_one' ℝ) hc
      rwa [h0, h1] at this
  have := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun x hx => (hd x hx).hasDerivWithinAt) (hmono.injOn.mono Ioo_subset_Icc_self) G
  rw [himg] at this
  rw [this]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  rw [abs_of_pos (hD t ht), Complex.real_smul]

/-- **Substitution in the coordinate `j`.** -/
theorem integral_subst_coord (j : Fin (n + 1)) {ψ D : BoxSpace (n + 1) → ℝ}
    (hc : ∀ y ∈ (box : Set (BoxSpace n)), ContinuousOn (fun t => ψ (j.insertNth t y)) (Icc 0 1))
    (hd : ∀ y ∈ (box : Set (BoxSpace n)), ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun t => ψ (j.insertNth t y)) (D (j.insertNth t y)) t)
    (hD : ∀ x ∈ (box : Set (BoxSpace (n + 1))), 0 < D x)
    (h0 : ∀ y ∈ (box : Set (BoxSpace n)), ψ (j.insertNth 0 y) = 0)
    (h1 : ∀ y ∈ (box : Set (BoxSpace n)), ψ (j.insertNth 1 y) = 1)
    {F G : BoxSpace (n + 1) → ℂ} (hF : IntegrableOn F box) (hG : IntegrableOn G box)
    (hFG : ∀ x ∈ (box : Set (BoxSpace (n + 1))), F (update x j (ψ x)) * D x = G x) :
    ∫ x in box, F x = ∫ x in box, G x := by
  rw [box_fubini_at j hF, box_fubini_at j hG]
  refine setIntegral_congr_fun Ana.measurableSet_box fun y hy => ?_
  rw [subst_Ioo (hc y hy) (hd y hy) (fun t ht => hD _ ((insertNth_mem_box j).2 ⟨ht, hy⟩))
    (h0 y hy) (h1 y hy) (fun s => F (j.insertNth s y))]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have := hFG _ ((insertNth_mem_box j).2 ⟨ht, hy⟩)
  rw [Fin.update_insertNth] at this
  rw [← this, mul_comm]

end SemialgMoments.ArithVar
