module

public import SemialgMoments.Families.TubeW

/-!
# Subdivision preserves periods

**`per_Sd_iter`**: `per (Sd^k Z) s = per Z s` for a smooth chain `Z` avoiding `F_s` on the cube.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric MeasureTheory

namespace SemialgMoments.ArithVar.VarN.RayTop

open CubeDatum TrivChains LerayCalc

variable (𝔇 : CubeDatum)

theorem perDens_comp_aff (c : Cub (𝔇.q + 1) 𝔇.N) (s : ℂ) (ε : Fin (𝔇.q + 1) → Bool)
    (x : Fin (𝔇.q + 1) → ℝ) :
    𝔇.perDens (c ∘ aff ε) s x = ((1 / 2 : ℂ)) ^ (𝔇.q + 1) * 𝔇.perDens c s (aff ε x) := by
  unfold CubeDatum.perDens
  set M : Matrix (Fin (𝔇.q + 1)) (Fin (𝔇.q + 1)) ℂ := Matrix.of fun i j =>
    fderiv ℝ (fun x' => 𝔇.z (c x') i) (aff ε x) (Pi.single j 1) with hM
  have hmat : (Matrix.of fun i j : Fin (𝔇.q + 1) =>
      fderiv ℝ (fun x' => 𝔇.z ((c ∘ aff ε) x') i) x (Pi.single j 1)) =
      M * Matrix.diagonal (fun _ => (1 / 2 : ℂ)) := by
    ext i j
    rw [Matrix.mul_diagonal]
    simp only [Matrix.of_apply, hM, Function.comp_apply]
    rw [fderiv_comp_aff (fun y => 𝔇.z (c y) i) ε x (Pi.single j 1)]
    rw [Complex.real_smul]; push_cast; ring
  rw [hmat, Matrix.det_mul, Matrix.det_diagonal]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Function.comp_apply]
  ring

theorem continuousOn_perDens_cube {c : Cub (𝔇.q + 1) 𝔇.N} (hc : ContDiff ℝ (⊤ : ℕ∞) c) {s : ℂ}
    (hs : ∀ x ∈ cube (𝔇.q + 1), MvPolynomial.eval (c x) 𝔇.U ≠ s) :
    ContinuousOn (fun x => 𝔇.perDens c s x) (cube (𝔇.q + 1)) :=
  (FibLoc.continuousOn_perDens 𝔇 hc s).mono fun x hx => hs x hx

theorem per_Sd {Z : Chain (𝔇.q + 1) 𝔇.N} {s : ℂ}
    (hZ : ∀ c ∈ Z.support, ContDiff ℝ (⊤ : ℕ∞) c ∧
      ∀ x ∈ cube (𝔇.q + 1), MvPolynomial.eval (c x) 𝔇.U ≠ s) :
    𝔇.per (Sd Z) s = 𝔇.per Z s := by
  classical
  conv_lhs => rw [← Finsupp.sum_single Z]
  rw [Finsupp.sum, map_sum, per_sum]
  show _ = ∑ c ∈ Z.support, (Z c : ℂ) * ∫ x in cube (𝔇.q + 1), 𝔇.perDens c s x
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [Sd_single, per_zsmul, sdCube, per_sum]
  congr 1
  rw [integral_cube_eq_sum_aff ((continuousOn_perDens_cube 𝔇 (hZ c hc).1
    (hZ c hc).2).integrableOn_compact isCompact_Icc)]
  refine Finset.sum_congr rfl fun ε _ => ?_
  rw [per_single, show (fun x => 𝔇.perDens (c ∘ aff ε) s x) =
      fun x => ((1 / 2 : ℂ)) ^ (𝔇.q + 1) * 𝔇.perDens c s (aff ε x) from
    funext fun x => perDens_comp_aff 𝔇 c s ε x, integral_const_mul, Complex.real_smul]
  push_cast; ring

theorem per_Sd_iter (k : ℕ) {Z : Chain (𝔇.q + 1) 𝔇.N} {s : ℂ}
    (hZ : ∀ c ∈ Z.support, ContDiff ℝ (⊤ : ℕ∞) c ∧
      ∀ x ∈ cube (𝔇.q + 1), MvPolynomial.eval (c x) 𝔇.U ≠ s) :
    𝔇.per (Sd^[k] Z) s = 𝔇.per Z s := by
  induction k generalizing Z with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, per_Sd 𝔇 hZ]
    intro c' hc'
    obtain ⟨c, hc, ε, rfl⟩ := mem_support_Sd hc'
    exact ⟨(hZ c hc).1.comp (contDiff_aff ε), fun x hx => (hZ c hc).2 _ (aff_mem_cube ε hx)⟩

end SemialgMoments.ArithVar.VarN.RayTop
