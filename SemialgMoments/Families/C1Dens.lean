module

public import SemialgMoments.Families.OSReparam

/-!
# The residue density of a `C¹` chain is continuous

* `resDens_congr`: `resDens` only depends on the map near the point;
* `continuousOn_resDens`: for `ψ` of class `C¹`, `resDens ψ` is continuous on any set on which
  `ψ` stays in the region `dJ ≠ 0`, `∇_z U ≠ 0`;
* **`integrableOn_resDens_C1`**: hence integrable on compact such sets.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology Matrix

namespace SemialgMoments.ArithVar.VarN

open CubeDatum ExplLift ComplexConjugate

variable (𝔇 : CubeDatum)

theorem resDens_congr {φ ψ : Cub 𝔇.q 𝔇.N} {x : Fin 𝔇.q → ℝ} (h : φ =ᶠ[𝓝 x] ψ) :
    resDens 𝔇 φ x = resDens 𝔇 ψ x := by
  unfold resDens
  have hx : φ x = ψ x := h.self_of_nhds
  have hi : ∀ i, (fun x' => 𝔇.z (φ x') i) =ᶠ[𝓝 x] fun x' => 𝔇.z (ψ x') i := fun i =>
    h.mono fun y hy => by simp only [hy]
  simp only [hx, (hi _).fderiv_eq]

theorem continuousOn_resDens {ψ : Cub 𝔇.q 𝔇.N} (hψ : ContDiff ℝ 1 ψ) {K : Set (Fin 𝔇.q → ℝ)}
    (hK : ∀ x ∈ K, dJ 𝔇 (ψ x) ≠ 0 ∧ gradSq 𝔇 (ψ x) ≠ 0) : ContinuousOn (resDens 𝔇 ψ) K := by
  have hψc := hψ.continuous
  have hmaps : MapsTo ψ K (Bd 𝔇) := fun x hx => (hK x hx).1
  have hg : ∀ m, ContinuousOn (fun x => grad 𝔇 (ψ x) m) K := fun m =>
    (contDiffOn_grad 𝔇 m).continuousOn.comp hψc.continuousOn hmaps
  have hgs : ContinuousOn (fun x => gradSq 𝔇 (ψ x)) K := by
    unfold gradSq
    exact continuousOn_finsetSum _ fun m _ => ((hg m).norm).pow 2
  have hd : ∀ x, DifferentiableAt ℝ ψ x := fun x => (hψ.differentiable one_ne_zero) x
  have hfd : Continuous fun x => fderiv ℝ ψ x := hψ.continuous_fderiv one_ne_zero
  have hentry : ∀ i c, ContinuousOn (fun x => (Matrix.of fun i : Fin (𝔇.q + 1) =>
      Fin.cases (vres 𝔇 (ψ x) i)
      (fun j : Fin 𝔇.q => fderiv ℝ (fun x' => 𝔇.z (ψ x') i) x (Pi.single j 1))) i c) K := by
    intro i c
    refine Fin.cases ?_ (fun j => ?_) c
    · simp only [Matrix.of_apply, Fin.cases_zero, vres]
      exact ((Complex.continuous_conj.comp_continuousOn (hg i))).div
        (Complex.continuous_ofReal.comp_continuousOn hgs)
        fun x hx => Complex.ofReal_ne_zero.2 (hK x hx).2
    · simp only [Matrix.of_apply, Fin.cases_succ]
      have e : ∀ x, fderiv ℝ (fun x' => 𝔇.z (ψ x') i) x (Pi.single j 1) =
          fderiv ℝ ψ x (Pi.single j 1) (Fin.castAdd 𝔇.k i) := fun x =>
        LerayCalc.fderiv_coord (hd x) _ _
      simp only [e]
      exact ((continuous_apply _).comp (hfd.clm_apply continuous_const)).continuousOn
  unfold resDens
  refine ContinuousOn.mul ((ExplLift.hev 𝔇 _).continuous.comp_continuousOn hψc.continuousOn) ?_
  simp only [Matrix.det_apply']
  exact continuousOn_finsetSum _ fun σ _ => continuousOn_const.mul
    (continuousOn_finsetProd _ fun i _ => hentry _ _)

/-- **A `C¹` chain on a compact non-degenerate set has an integrable residue density.** -/
theorem integrableOn_resDens_C1 {ψ : Cub 𝔇.q 𝔇.N} (hψ : ContDiff ℝ 1 ψ)
    {K : Set (Fin 𝔇.q → ℝ)} (hKc : IsCompact K)
    (hK : ∀ x ∈ K, dJ 𝔇 (ψ x) ≠ 0 ∧ gradSq 𝔇 (ψ x) ≠ 0) : IntegrableOn (resDens 𝔇 ψ) K :=
  (continuousOn_resDens 𝔇 hψ hK).integrableOn_compact hKc

end SemialgMoments.ArithVar.VarN
