module

public import SemialgMoments.Families.RayChain

/-!
# Reparametrising a chain does not change the integral of the residue density

Appendix "Integration over transported chains", subsection "Continuous semialgebraic maps":
after the Ohmoto–Shiota reparametrisation `χ`, the integral of the residue density of `Φ ∘ χ` over a
simplex equals that of `Φ`, and the integrals converge absolutely together.

* `resDens_comp`: the chain rule `resDens (φ ∘ χ) x = resDens φ (χ x) · det Dχ(x)`;
* **`integral_resDens_reparam`**: change of variables, for `χ` injective with `det Dχ ≥ 0`
  with a derivative off a null set.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology Matrix

namespace SemialgMoments.ArithVar.VarN

open CubeDatum

variable (𝔇 : CubeDatum)

theorem clm_apply_eq_sum {q : ℕ} (L : (Fin q → ℝ) →L[ℝ] ℂ) (w : Fin q → ℝ) :
    L w = ∑ l, (w l : ℂ) * L (Pi.single l 1) := by
  conv_lhs => rw [← Finset.univ_sum_single w]
  rw [map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have : (Pi.single l (w l) : Fin q → ℝ) = w l • Pi.single l 1 := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [this, map_smul, Complex.real_smul]

theorem det_jacBlock {q : ℕ} (J : Matrix (Fin q) (Fin q) ℝ) :
    (Matrix.of fun (l c : Fin (q + 1)) => (Fin.cases (Fin.cases 1 (fun _ => 0) c)
      (fun l' => Fin.cases 0 (fun j => ((J l' j : ℝ) : ℂ)) c) l : ℂ)).det = ((J.det : ℝ) : ℂ) := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp only [Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, mul_zero, zero_mul,
    Finset.sum_const_zero, add_zero, pow_zero, one_mul, Fin.succAbove_zero]
  rw [show (Complex.ofReal J.det) = Complex.ofRealHom J.det from rfl, RingHom.map_det]
  simp only [Fin.val_zero, pow_zero, one_mul]
  congr 1

theorem det_toMatrix_fderiv {q : ℕ} (L : (Fin q → ℝ) →L[ℝ] (Fin q → ℝ)) :
    (Matrix.of fun l j : Fin q => L (Pi.single j 1) l).det = L.det := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix']
  congr 1

/-- **Chain rule for the residue density.** -/
theorem resDens_comp {φ : Cub 𝔇.q 𝔇.N} {χ : (Fin 𝔇.q → ℝ) → (Fin 𝔇.q → ℝ)} {x : Fin 𝔇.q → ℝ}
    (hχ : DifferentiableAt ℝ χ x) (hφ : DifferentiableAt ℝ φ (χ x)) :
    resDens 𝔇 (φ ∘ χ) x = resDens 𝔇 φ (χ x) * (((fderiv ℝ χ x).det : ℝ) : ℂ) := by
  unfold resDens
  simp only [Function.comp_apply]
  rw [mul_assoc]
  congr 1
  set J : Matrix (Fin 𝔇.q) (Fin 𝔇.q) ℝ := Matrix.of fun l j => fderiv ℝ χ x (Pi.single j 1) l
  set M := Matrix.of fun i : Fin (𝔇.q + 1) => Fin.cases (vres 𝔇 (φ (χ x)) i)
      (fun j : Fin 𝔇.q => fderiv ℝ (fun y => 𝔇.z (φ y) i) (χ x) (Pi.single j 1))
  set B : Matrix (Fin (𝔇.q + 1)) (Fin (𝔇.q + 1)) ℂ := Matrix.of fun (l c : Fin (𝔇.q + 1)) =>
    (Fin.cases (Fin.cases 1 (fun _ => 0) c) (fun l' => Fin.cases 0 (fun j => ((J l' j : ℝ) : ℂ)) c) l : ℂ)
  have hg : ∀ i, DifferentiableAt ℝ (fun y => 𝔇.z (φ y) i) (χ x) := fun i =>
    (differentiableAt_apply (𝕜 := ℝ) (Fin.castAdd 𝔇.k i) (φ (χ x))).comp (χ x) hφ
  have hcol : ∀ i j, fderiv ℝ (fun x' => 𝔇.z (φ (χ x')) i) x (Pi.single j 1) =
      ∑ l, ((J l j : ℝ) : ℂ) * fderiv ℝ (fun y => 𝔇.z (φ y) i) (χ x) (Pi.single l 1) := by
    intro i j
    have e : (fun x' => 𝔇.z (φ (χ x')) i) = (fun y => 𝔇.z (φ y) i) ∘ χ := rfl
    rw [e, fderiv_comp x (hg i) hχ, ContinuousLinearMap.comp_apply, clm_apply_eq_sum]
    rfl
  have hMB : (Matrix.of fun i : Fin (𝔇.q + 1) => Fin.cases (vres 𝔇 (φ (χ x)) i)
      (fun j : Fin 𝔇.q => fderiv ℝ (fun x' => 𝔇.z (φ (χ x')) i) x (Pi.single j 1))) = M * B := by
    ext i c
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun j => ?_) c
    · simp [M, B]
    · simp only [Matrix.of_apply, Fin.cases_succ, Fin.cases_zero, M, B, mul_zero, zero_add, hcol]
      exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  rw [hMB, Matrix.det_mul, det_jacBlock, det_toMatrix_fderiv]

/-- **Change of variables for the residue density.** -/
theorem integral_resDens_reparam {U s : Set (Fin 𝔇.q → ℝ)} {φ : Cub 𝔇.q 𝔇.N}
    {χ : (Fin 𝔇.q → ℝ) → (Fin 𝔇.q → ℝ)} {χ' : (Fin 𝔇.q → ℝ) → (Fin 𝔇.q → ℝ) →L[ℝ] (Fin 𝔇.q → ℝ)}
    (hs : MeasurableSet s) (hsU : s ⊆ U) (hn1 : volume (U \ s) = 0) (himg : χ '' s ⊆ U)
    (hn2 : volume (U \ χ '' s) = 0) (hχ : ∀ x ∈ s, HasFDerivAt χ (χ' x) x) (hinj : InjOn χ s)
    (hpos : ∀ x ∈ s, 0 ≤ (χ' x).det) (hφ : ∀ x ∈ s, DifferentiableAt ℝ φ (χ x)) :
    (IntegrableOn (resDens 𝔇 φ) U ↔ IntegrableOn (resDens 𝔇 (φ ∘ χ)) U) ∧
      ∫ x in U, resDens 𝔇 φ x = ∫ x in U, resDens 𝔇 (φ ∘ χ) x := by
  have h1 : s =ᵐ[volume] U := ae_eq_set.2 ⟨by simp [Set.sdiff_eq_empty.2 hsU], hn1⟩
  have h2 : χ '' s =ᵐ[volume] U := ae_eq_set.2 ⟨by simp [Set.sdiff_eq_empty.2 himg], hn2⟩
  have hf' : ∀ x ∈ s, HasFDerivWithinAt χ (χ' x) s x := fun x hx => (hχ x hx).hasFDerivWithinAt
  have heq : EqOn (fun x => |(χ' x).det| • resDens 𝔇 φ (χ x)) (resDens 𝔇 (φ ∘ χ)) s := by
    intro x hx
    simp only
    rw [resDens_comp 𝔇 (hχ x hx).differentiableAt (hφ x hx), (hχ x hx).fderiv,
      abs_of_nonneg (hpos x hx), Complex.real_smul, mul_comm]
  constructor
  · rw [← integrableOn_congr_set_ae h2, integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
      volume hs hf' hinj, integrableOn_congr_fun heq hs, integrableOn_congr_set_ae h1]
  · rw [← setIntegral_congr_set h2, integral_image_eq_integral_abs_det_fderiv_smul volume hs hf'
      hinj, setIntegral_congr_fun hs heq, setIntegral_congr_set h1]

end SemialgMoments.ArithVar.VarN
