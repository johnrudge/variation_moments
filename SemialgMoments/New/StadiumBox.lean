module

public import SemialgMoments.New.PathFamily

/-!
# Boxes `∏ [-wᵢ, wᵢ]`: polytopes, and their monomial integrals
-/

open MeasureTheory Set

@[expose] public section
noncomputable section

namespace SemialgMoments.Stadium

/-- A box `∏ᵢ [-wᵢ, wᵢ]` with positive half-widths is a polytope. -/
theorem isPolytopeUnion_box {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) :
    IsPolytopeUnion (Icc (-w) w) := by
  classical
  have key : convexHull ℝ ((Fintype.piFinset fun i : Fin n => ({-w i, w i} : Finset ℝ) :
      Finset (Fin n → ℝ)) : Set (Fin n → ℝ)) = Icc (-w) w := by
    rw [Fintype.coe_piFinset, convexHull_pi]
    have h1 : ∀ i : Fin n, convexHull ℝ ((({-w i, w i} : Finset ℝ) : Set ℝ)) = Icc (-w i) (w i) := by
      intro i
      rw [Finset.coe_insert, Finset.coe_singleton, convexHull_pair,
        segment_eq_Icc (by linarith [hw i])]
    simp_rw [h1]
    rw [← Set.pi_univ_Icc]; rfl
  refine ⟨⟨0, fun i => by simp [(hw i).le], fun i => by simp [(hw i).le]⟩, 1,
    fun _ => Fintype.piFinset fun i : Fin n => ({-w i, w i} : Finset ℝ), fun _ => ?_, ?_⟩
  · rw [key]
    refine ⟨0, mem_interior.2 ⟨Set.pi Set.univ fun i => Set.Ioo (-w i) (w i), ?_, ?_, ?_⟩⟩
    · intro x hx
      rw [Set.mem_Icc, Pi.le_def, Pi.le_def]
      exact ⟨fun i => (hx i (Set.mem_univ i)).1.le, fun i => (hx i (Set.mem_univ i)).2.le⟩
    · exact isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
    · intro i _; simp [hw i]
  · rw [Set.iUnion_const, key]

/-- The integral of a monomial over a box. -/
theorem integral_box_monomial {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (s : Fin n → ℕ) :
    ∫ x in Icc (-w) w, ∏ i, ((x i : ℂ)) ^ s i
      = ∏ i, ((∫ y in (-w i)..(w i), y ^ s i : ℝ) : ℂ) := by
  have hbox : Icc (-w) w = Set.pi Set.univ fun i => Icc (-w i) (w i) := by
    rw [Set.pi_univ_Icc]; rfl
  rw [hbox, volume_pi, Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod (fun i (y : ℝ) => (y : ℂ) ^ s i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_of_le (by linarith [hw i]), integral_Icc_eq_integral_Ioc,
    ← integral_complex_ofReal]
  push_cast; rfl

end SemialgMoments.Stadium

end
