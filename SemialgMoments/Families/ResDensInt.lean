module

public import SemialgMoments.Families.JacInt
public import SemialgMoments.Families.TriHypProof

/-!
# Integrability of the residue density of a continuous semialgebraic cube

**`integrableOn_resDens_sa`**: for `φ` semialgebraic and continuous on the cube, with image in
`{dJ ≠ 0, |∇U| ≠ 0}`, the residue density `resDens φ` is integrable on the open cube. Expanding the
determinant along the `vres` column, each complex `q × q` minor of `∂(z ∘ φ)` is bounded by the
sum over `s ⊆ Fin q` of the real Jacobians `pJac` of the maps taking real parts of the rows in `s`
and imaginary parts of the others, which are integrable by `integrableOn_pJac`.

This replaces the Ohmoto–Shiota `C¹`-ization, which was used only for this integrability.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric MeasureTheory

namespace SemialgMoments.ArithVar.VarN

open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Geo.SA
open SemialgMoments.Families.OMin CubeDatum FibStokes Collapse

local notation "Uℝ" => (Set.univ : Set ℝ)

/-- A complex determinant is bounded by the real determinants of mixed real and imaginary parts. -/
theorem norm_det_le_sum {n : ℕ} (N : Matrix (Fin n) (Fin n) ℂ) :
    ‖N.det‖ ≤ ∑ s : Finset (Fin n),
      |(Matrix.of fun a j => if a ∈ s then (N a j).re else (N a j).im).det| := by
  classical
  set P : Fin n → Fin n → ℂ := fun a j => ((N a j).re : ℂ)
  set Q : Fin n → Fin n → ℂ := fun a j => Complex.I * ((N a j).im : ℂ)
  have hN : N = P + Q := by
    funext a j
    simp only [P, Q, Pi.add_apply]
    rw [mul_comm]; exact (Complex.re_add_im (N a j)).symm
  have hexp : N.det = ∑ s : Finset (Fin n), Matrix.det (s.piecewise P Q) := by
    rw [hN]
    exact (Matrix.detRowAlternating (n := Fin n) (R := ℂ)).toMultilinearMap.map_add_univ P Q
  rw [hexp]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  have hpw : (s.piecewise P Q : Matrix (Fin n) (Fin n) ℂ) =
      Matrix.of fun a j => (if a ∈ s then (1 : ℂ) else Complex.I) *
        (Complex.ofRealHom.mapMatrix
          (Matrix.of fun a j => if a ∈ s then (N a j).re else (N a j).im)) a j := by
    funext a j
    simp only [Finset.piecewise, P, Q, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
    split_ifs <;> simp
  rw [hpw, Matrix.det_mul_column, ← RingHom.map_det]
  rw [norm_mul, Complex.ofRealHom_eq_coe, Complex.norm_real, Real.norm_eq_abs, norm_prod]
  have : ∏ a, ‖(if a ∈ s then (1 : ℂ) else Complex.I)‖ = 1 :=
    Finset.prod_eq_one fun a _ => by split_ifs <;> simp
  rw [this, one_mul]

theorem fderiv_re_apply {q : ℕ} {f : (Fin q → ℝ) → ℂ} {x : Fin q → ℝ}
    (hf : DifferentiableAt ℝ f x) (v : Fin q → ℝ) :
    fderiv ℝ (fun x' => (f x').re) x v = (fderiv ℝ f x v).re := by
  rw [show (fun x' => (f x').re) = Complex.reCLM ∘ f from rfl,
    (Complex.reCLM.hasFDerivAt.comp x hf.hasFDerivAt).fderiv]; rfl

theorem fderiv_im_apply {q : ℕ} {f : (Fin q → ℝ) → ℂ} {x : Fin q → ℝ}
    (hf : DifferentiableAt ℝ f x) (v : Fin q → ℝ) :
    fderiv ℝ (fun x' => (f x').im) x v = (fderiv ℝ f x v).im := by
  rw [show (fun x' => (f x').im) = Complex.imCLM ∘ f from rfl,
    (Complex.imCLM.hasFDerivAt.comp x hf.hasFDerivAt).fderiv]; rfl

variable (𝔇 : CubeDatum)

/-- The minor of `∂(z ∘ φ)` omitting row `i`. -/
def zMinor (φ : Cub 𝔇.q 𝔇.N) (i : Fin (𝔇.q + 1)) (x : Fin 𝔇.q → ℝ) :
    Matrix (Fin 𝔇.q) (Fin 𝔇.q) ℂ :=
  Matrix.of fun a j => fderiv ℝ (fun x' => 𝔇.z (φ x') (i.succAbove a)) x (Pi.single j 1)

/-- The real map: real parts of the rows in `s`, imaginary parts of the others. -/
def zReal (φ : Cub 𝔇.q 𝔇.N) (i : Fin (𝔇.q + 1)) (s : Finset (Fin 𝔇.q)) :
    (Fin 𝔇.q → ℝ) → (Fin 𝔇.q → ℝ) :=
  fun y a => if a ∈ s then (𝔇.z (φ y) (i.succAbove a)).re else (𝔇.z (φ y) (i.succAbove a)).im

variable {𝔇}

theorem resDens_expand (φ : Cub 𝔇.q 𝔇.N) (x : Fin 𝔇.q → ℝ) :
    resDens 𝔇 φ x = MvPolynomial.eval (φ x) 𝔇.b *
      ∑ i : Fin (𝔇.q + 1), (-1) ^ (i : ℕ) * vres 𝔇 (φ x) i * (zMinor 𝔇 φ i x).det := by
  unfold resDens
  rw [Matrix.det_succ_column_zero]
  rfl

theorem norm_det_zMinor_le (φ : Cub 𝔇.q 𝔇.N) (i : Fin (𝔇.q + 1)) (x : Fin 𝔇.q → ℝ) :
    ‖(zMinor 𝔇 φ i x).det‖ ≤ ∑ s : Finset (Fin 𝔇.q), |pJac (zReal 𝔇 φ i s) x| := by
  refine (norm_det_le_sum _).trans (Finset.sum_le_sum fun s _ => ?_)
  by_cases hd : ∀ a, DifferentiableAt ℝ (fun x' => 𝔇.z (φ x') (i.succAbove a)) x
  · refine le_of_eq (congrArg _ ?_)
    unfold pJac
    congr 1
    ext a j
    simp only [Matrix.of_apply, zMinor, zReal]
    split_ifs with ha
    · exact (fderiv_re_apply (hd a) _).symm
    · exact (fderiv_im_apply (hd a) _).symm
  · push Not at hd
    obtain ⟨a, ha⟩ := hd
    have h0 : (Matrix.of fun a' j => if a' ∈ s then (zMinor 𝔇 φ i x a' j).re
        else (zMinor 𝔇 φ i x a' j).im).det = 0 :=
      Matrix.det_eq_zero_of_row_eq_zero a fun j => by
        simp [zMinor, fderiv_zero_of_not_differentiableAt ha]
    rw [h0, abs_zero]
    exact abs_nonneg _

theorem measurable_det_zMinor (φ : Cub 𝔇.q 𝔇.N) (i : Fin (𝔇.q + 1)) :
    Measurable fun x => (zMinor 𝔇 φ i x).det := by
  unfold zMinor
  simp only [Matrix.det_apply, Matrix.of_apply, Units.smul_def, zsmul_eq_mul]
  exact Finset.measurable_sum _ fun σ _ => measurable_const.mul
    (Finset.measurable_prod _ fun a _ => measurable_fderiv_apply_const ℝ _ _)

/-- **The residue density of a continuous semialgebraic cube is integrable.** -/
theorem integrableOn_resDens_sa {φ : Cub 𝔇.q 𝔇.N} (hφ : SA Uℝ φ)
    (hφc : ContinuousOn φ (cube 𝔇.q)) (hnd : ∀ x ∈ cube 𝔇.q, φ x ∈ G 𝔇) :
    IntegrableOn (resDens 𝔇 φ) Vc := by
  have hK : IsCompact (cube 𝔇.q) := isCompact_Icc
  have hVc : Vc ⊆ cube 𝔇.q := Vc_sub_cube
  have hVm : MeasurableSet (Vc : Set (Fin 𝔇.q → ℝ)) := isOpen_Vc.measurableSet
  -- bounds for `b` and `vres`
  have hbc : ContinuousOn (fun x => MvPolynomial.eval (φ x) 𝔇.b) (cube 𝔇.q) :=
    (MvPolynomial.continuous_eval _).comp_continuousOn hφc
  have hvc : ContinuousOn (fun x => fun i => vres 𝔇 (φ x) i) (cube 𝔇.q) :=
    continuousOn_pi.2 fun i => (contDiffOn_vres 𝔇 i).continuousOn.comp hφc fun x hx => hnd x hx
  obtain ⟨Cb, hCb⟩ := hK.exists_bound_of_continuousOn hbc
  obtain ⟨Cv, hCv⟩ := hK.exists_bound_of_continuousOn hvc
  -- the real maps
  have hzr : ∀ i s, IntegrableOn (pJac (zReal 𝔇 φ i s)) Vc := fun i s => by
    refine integrableOn_pJac (fun a => ?_) (sa_Vc_empty (kp := Set.univ)) ?_
    · unfold zReal CubeDatum.z
      split_ifs <;> sadef
    · have hcont : ContinuousOn (zReal 𝔇 φ i s) (cube 𝔇.q) := by
        refine continuousOn_pi.2 fun a => ?_
        unfold zReal CubeDatum.z
        split_ifs
        · exact Complex.continuous_re.comp_continuousOn ((continuous_apply _).comp_continuousOn hφc)
        · exact Complex.continuous_im.comp_continuousOn ((continuous_apply _).comp_continuousOn hφc)
      exact (hK.image_of_continuousOn hcont).isBounded.subset (image_mono hVc)
  set g : (Fin 𝔇.q → ℝ) → ℝ := fun x =>
    Cb * ∑ i : Fin (𝔇.q + 1), Cv * ∑ s : Finset (Fin 𝔇.q), |pJac (zReal 𝔇 φ i s) x|
  have hg : IntegrableOn g Vc :=
    (integrable_finsetSum _ fun i _ =>
      (integrable_finsetSum _ fun s _ => (hzr i s).abs).const_mul Cv).const_mul Cb
  -- measurability
  have hmeas : AEStronglyMeasurable (resDens 𝔇 φ) (volume.restrict Vc) := by
    have he : resDens 𝔇 φ = fun x => MvPolynomial.eval (φ x) 𝔇.b *
        ∑ i : Fin (𝔇.q + 1), (-1) ^ (i : ℕ) * vres 𝔇 (φ x) i * (zMinor 𝔇 φ i x).det :=
      funext fun x => resDens_expand φ x
    rw [he]
    refine ((hbc.mono hVc).aestronglyMeasurable hVm).mul
      (Finset.aestronglyMeasurable_fun_sum _ fun i _ => ?_)
    refine (aestronglyMeasurable_const.mul ?_).mul (measurable_det_zMinor φ i).aestronglyMeasurable
    exact (((continuous_apply i).comp_continuousOn hvc).mono hVc).aestronglyMeasurable hVm
  refine hg.mono' hmeas ((ae_restrict_mem hVm).mono fun x hx => ?_)
  have hxc := hVc hx
  rw [resDens_expand, norm_mul]
  refine mul_le_mul (hCb x hxc) ?_ (norm_nonneg _) ((norm_nonneg _).trans (hCb x hxc))
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  refine mul_le_mul ((norm_le_pi_norm (fun i => vres 𝔇 (φ x) i) i).trans (hCv x hxc))
    (norm_det_zMinor_le φ i x) (norm_nonneg _) ((norm_nonneg _).trans (hCv x hxc))

end SemialgMoments.ArithVar.VarN
