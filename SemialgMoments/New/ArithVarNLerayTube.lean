module

public import SemialgMoments.New.ArithVarNLerayCalc

/-!
# The period of a Leray tube (the residue formula)

For a fibre family `Φ : FibFam s₀` (cubes `Ψ_j(s, ·) : [0,1]^q → F_s`) the *tube* of radius `ε`
around `s'` is the `(q+1)`-chain
`tube Φ s' ε = Σ_j n_j [(θ, x) ↦ Ψ_j(s' + ε e^{2πiθ}, x)]`.
Its period at `s'` is computed exactly (`per_tube`):
`per (tube Φ s' ε) s' = -2πi ∫_{θ ∈ [0,1]} fibPer Φ (s' + ε e^{2πiθ}) dθ`.
The key pointwise identity (`perDens_tubeCube`) is the residue computation
`ω_{s'}(∂_θ, ∂_x) = (ṡ / (s' - s)) · b · det(dz(∂_{Re s}Ψ), dz(∂_xΨ))`, which uses that
`∂_{Im s}Ψ - i ∂_{Re s}Ψ` is tangent to the fibre (`det_col_im`, via `tangent_factor`).
Letting `ε → 0` (`tendsto_tubeAvg`) gives the residue formula `-2πi · fibPer Φ s'`.
-/

@[expose] public section
noncomputable section

open Filter Topology Metric Set MeasureTheory

namespace SemialgMoments.ArithVar.VarN

namespace LerayTube

open LerayCalc

variable (𝔇 : CubeDatum)

/-- The circle `θ ↦ s' + ε e^{2πiθ}`. -/
def circ (s' : ℂ) (ε θ : ℝ) : ℂ := s' + (ε : ℂ) * Complex.exp (2 * Real.pi * Complex.I * θ)

/-- Its derivative. -/
def circD (ε θ : ℝ) : ℂ :=
  (ε : ℂ) * (Complex.exp (2 * Real.pi * Complex.I * θ) * (2 * Real.pi * Complex.I))

theorem hasDerivAt_circ (s' : ℂ) (ε θ : ℝ) : HasDerivAt (circ s' ε) (circD ε θ) θ := by
  have h : HasDerivAt (fun w : ℂ => s' + (ε : ℂ) * Complex.exp (2 * Real.pi * Complex.I * w))
      (circD ε θ) (θ : ℂ) := by
    have h1 : HasDerivAt (fun w : ℂ => 2 * Real.pi * Complex.I * w) (2 * Real.pi * Complex.I)
        (θ : ℂ) := by simpa using (hasDerivAt_id (θ : ℂ)).const_mul (2 * Real.pi * Complex.I)
    exact (h1.cexp.const_mul (ε : ℂ)).const_add s'
  exact h.comp_ofReal

theorem continuous_circ (s' : ℂ) : Continuous fun p : ℝ × ℝ => circ s' p.1 p.2 := by
  unfold circ; fun_prop

/-- The joint map `(s, x) ↦ Ψ(s, x)`. -/
def hat {q N : ℕ} (Ψ : ℂ → Cub q N) : ℂ × (Fin q → ℝ) → (Fin N → ℂ) := fun w => Ψ w.1 w.2

/-- The tube cube `(θ, x) ↦ Ψ(s' + ε e^{2πiθ}, x)`. -/
def tubeCube (Ψ : ℂ → Cub 𝔇.q 𝔇.N) (s' : ℂ) (ε : ℝ) : Cub (𝔇.q + 1) 𝔇.N :=
  fun v => Ψ (circ s' ε (v 0)) (Fin.tail v)

/-- The tube chain. -/
def tube {s₀ : ℂ} (Φ : 𝔇.FibFam s₀) (s' : ℂ) (ε : ℝ) : Chain (𝔇.q + 1) 𝔇.N :=
  ∑ j, Φ.coef j • Finsupp.single (tubeCube 𝔇 (Φ.Ψ j) s' ε) 1

/-! ## Matrices with a distinguished first column -/

/-- The matrix with first column `c` and further columns `X j`. -/
def colMat {q : ℕ} (c : Fin (q + 1) → ℂ) (X : Fin q → Fin (q + 1) → ℂ) :
    Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ :=
  Matrix.of fun k j => Fin.cases (c k) (fun j => X j k) j

theorem det_colMat_linear {q : ℕ} (c d : Fin (q + 1) → ℂ) (X : Fin q → Fin (q + 1) → ℂ)
    (α β : ℂ) : (colMat (α • c + β • d) X).det =
      α * (colMat c X).det + β * (colMat d X).det := by
  simp only [Matrix.det_succ_column_zero, colMat, Matrix.of_apply, Fin.cases_zero,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have key : ∀ c' : Fin (q + 1) → ℂ,
      (Matrix.of fun k j => Fin.cases (c' k) (fun j => X j k) j :
        Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ).submatrix i.succAbove Fin.succ =
      Matrix.of fun a b => X b (i.succAbove a) := fun c' => by ext a b; simp
  rw [key (fun k => α * c k + β * d k), key c, key d]
  ring

/-! ## Derivatives along the tube -/

variable {𝔇}

theorem fderiv_z_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ψ : ℂ → Cub 𝔇.q 𝔇.N} {φ : E → ℂ × (Fin 𝔇.q → ℝ)} {φ' : E →L[ℝ] ℂ × (Fin 𝔇.q → ℝ)}
    {a : E} (hφ : HasFDerivAt φ φ' a) (hΨ : DifferentiableAt ℝ (hat Ψ) (φ a))
    (k : Fin (𝔇.q + 1)) (v : E) :
    fderiv ℝ (fun a' => 𝔇.z (hat Ψ (φ a')) k) a v =
      fderiv ℝ (hat Ψ) (φ a) (φ' v) (Fin.castAdd 𝔇.k k) := by
  have h := hΨ.hasFDerivAt.comp a hφ
  show fderiv ℝ (fun a' => (hat Ψ ∘ φ) a' (Fin.castAdd 𝔇.k k)) a v = _
  rw [fderiv_coord h.differentiableAt, h.fderiv]; rfl

/-- The fibre density in terms of the derivative of the joint map. -/
theorem fibDens_eq {Ψ : ℂ → Cub 𝔇.q 𝔇.N} (hΨ : Differentiable ℝ (hat Ψ)) (s : ℂ)
    (x : Fin 𝔇.q → ℝ) :
    𝔇.fibDens Ψ s x = MvPolynomial.eval (Ψ s x) 𝔇.b *
      (colMat (fun k => fderiv ℝ (hat Ψ) (s, x) (1, 0) (Fin.castAdd 𝔇.k k))
        (fun j k => fderiv ℝ (hat Ψ) (s, x) (0, Pi.single j 1) (Fin.castAdd 𝔇.k k))).det := by
  unfold CubeDatum.fibDens
  congr 2
  ext k j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp only [Matrix.of_apply, Fin.cases_zero, colMat]
    exact fderiv_z_comp (𝔇 := 𝔇) (Ψ := Ψ) (hasFDerivAt_prodMk_left (𝕜 := ℝ) s x) (hΨ _) k 1
  · simp only [Matrix.of_apply, Fin.cases_succ, colMat]
    exact fderiv_z_comp (𝔇 := 𝔇) (Ψ := Ψ) (hasFDerivAt_prodMk_right (𝕜 := ℝ) s x) (hΨ _) k _

/-- The tail as a continuous linear map. -/
def tailCLM (q : ℕ) : (Fin (q + 1) → ℝ) →L[ℝ] (Fin q → ℝ) :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj j.succ

/-- The derivative of `v ↦ (s' + ε e^{2πi v₀}, tail v)`. -/
def tubeD (q : ℕ) (ε θ : ℝ) : (Fin (q + 1) → ℝ) →L[ℝ] ℂ × (Fin q → ℝ) :=
  ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (circD ε θ)).comp
    (ContinuousLinearMap.proj 0)).prod (tailCLM q)

theorem hasFDerivAt_tubeMap (q : ℕ) (s' : ℂ) (ε : ℝ) (v : Fin (q + 1) → ℝ) :
    HasFDerivAt (fun v : Fin (q + 1) → ℝ => (circ s' ε (v 0), Fin.tail v)) (tubeD q ε (v 0)) v :=
  by
  have h1 : HasFDerivAt (fun v : Fin (q + 1) → ℝ => circ s' ε (v 0))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (circD ε (v 0))).comp
        (ContinuousLinearMap.proj 0)) v := by
    have h0 := (hasDerivAt_circ s' ε (v 0)).hasFDerivAt
    have ha : HasFDerivAt (fun f : Fin (q + 1) → ℝ => f 0)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (q + 1) => ℝ) 0) v :=
      hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin (q + 1)) v
    exact h0.comp v ha
  exact h1.prodMk (tailCLM q).hasFDerivAt

theorem tubeD_zero (q : ℕ) (ε θ : ℝ) :
    tubeD q ε θ (Pi.single 0 1) = (circD ε θ, 0) := by
  ext j
  · simp [tubeD]
  · simp [tubeD, tailCLM, Fin.succ_ne_zero]

theorem tubeD_succ (q : ℕ) (ε θ : ℝ) (j : Fin q) :
    tubeD q ε θ (Pi.single j.succ 1) = (0, Pi.single j 1) := by
  ext i
  · simp [tubeD, (Fin.succ_ne_zero j).symm]
  · simp [tubeD, tailCLM, Pi.single_apply]

/-! ## The residue computation, pointwise -/

/-- The open unit cube. -/
def oCube (q : ℕ) : Set (Fin q → ℝ) := Set.pi univ fun _ => Ioo (0 : ℝ) 1

theorem isOpen_oCube (q : ℕ) : IsOpen (oCube q) :=
  isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo

theorem oCube_subset (q : ℕ) : oCube q ⊆ cube q := fun _ hx =>
  ⟨fun i => (hx i (mem_univ i)).1.le, fun i => (hx i (mem_univ i)).2.le⟩

/-- **The residue computation**: at an interior point of the tube, the density of `ω_{s'}` is
`-2πi` times the fibre density. -/
theorem perDens_tubeCube {Ψ : ℂ → Cub 𝔇.q 𝔇.N} (hΨ : ContDiff ℝ (⊤ : ℕ∞) (hat Ψ))
    {W : Set ℂ} (hWo : IsOpen W) (hW : ∀ s'' ∈ W, ∀ x ∈ cube 𝔇.q, Ψ s'' x ∈ 𝔇.F s'')
    {s' : ℂ} {ε : ℝ} (hε : ε ≠ 0) {v : Fin (𝔇.q + 1) → ℝ} (hv0 : circ s' ε (v 0) ∈ W)
    (hvx : Fin.tail v ∈ oCube 𝔇.q) :
    𝔇.perDens (tubeCube 𝔇 Ψ s' ε) s' v =
      -(2 * Real.pi * Complex.I) * 𝔇.fibDens Ψ (circ s' ε (v 0)) (Fin.tail v) := by
  set σ := circ s' ε (v 0) with hσ
  set x := Fin.tail v with hx
  set p : ℂ × (Fin 𝔇.q → ℝ) := (σ, x) with hp
  set y := Ψ σ x with hy
  set L := fderiv ℝ (hat Ψ) p with hL
  have hd : Differentiable ℝ (hat Ψ) := hΨ.differentiable (by simp)
  have hnear : ∀ᶠ w in 𝓝 p, w.1 ∈ W ∧ w.2 ∈ cube 𝔇.q :=
    (Filter.Eventually.prod_nhds (hWo.mem_nhds hv0)
      ((isOpen_oCube 𝔇.q).mem_nhds hvx)).mono fun w hw => ⟨hw.1, oCube_subset _ hw.2⟩
  have hY : ∀ᶠ w in 𝓝 p, hat Ψ w ∈ 𝔇.Y := hnear.mono fun w hw => (hW _ hw.1 _ hw.2).1
  have hU : (fun w => MvPolynomial.eval (hat Ψ w) 𝔇.U) =ᶠ[𝓝 p] fun w => w.1 :=
    hnear.mono fun w hw => (hW _ hw.1 _ hw.2).2
  have hFy := hW σ hv0 x (oCube_subset _ hvx)
  have hyY : y ∈ 𝔇.Y := hFy.1
  have hUy : MvPolynomial.eval y 𝔇.U = σ := hFy.2
  have htan : ∀ u i, polyD (𝔇.eqs i) y (L u) = 0 := fun u i =>
    tangent_of_eventually_mem 𝔇 (hd p) hY u i
  have hdU : ∀ u, polyD 𝔇.U y (L u) = u.1 := fun u => by
    have := fderiv_eval_comp 𝔇.U (hd p) u
    rw [hU.fderiv_eq, fderiv_fst] at this
    exact this.symm
  obtain ⟨a, ha⟩ := tangent_factor 𝔇 hyY (fun l => MvPolynomial.eval y (MvPolynomial.pderiv l 𝔇.U))
  have haU : ∀ w, (∀ i, polyD (𝔇.eqs i) y w = 0) →
      polyD 𝔇.U y w = ∑ k, a k * w (Fin.castAdd 𝔇.k k) := fun w hw => by
    rw [polyD_apply]; exact ha w hw
  set A : Fin (𝔇.q + 1) → ℂ := fun k => L (1, 0) (Fin.castAdd 𝔇.k k) with hA
  set B : Fin (𝔇.q + 1) → ℂ := fun k => L (Complex.I, 0) (Fin.castAdd 𝔇.k k) with hB
  set X : Fin 𝔇.q → Fin (𝔇.q + 1) → ℂ :=
    fun j k => L (0, Pi.single j 1) (Fin.castAdd 𝔇.k k) with hX
  -- `∂_{Im s}Ψ - i ∂_{Re s}Ψ` is tangent to the fibre, so `det[B - iA | X] = 0`
  have ha0 : a ≠ 0 := by
    intro h0
    have := haU (L (1, 0)) (htan _)
    rw [hdU, h0] at this
    simp at this
  have hBA : (colMat ((1 : ℂ) • B + (-Complex.I) • A) X).det = 0 := by
    refine det_eq_zero_of_vecMul _ a ha0 fun j => ?_
    refine Fin.cases ?_ (fun j => ?_) j
    · have hw : ∀ i, polyD (𝔇.eqs i) y (L (Complex.I, 0) - Complex.I • L (1, 0)) = 0 := fun i => by
        rw [map_sub, map_smul, htan, htan, smul_zero, sub_zero]
      have := haU _ hw
      rw [map_sub, map_smul, hdU, hdU] at this
      simp only [smul_eq_mul, mul_one, sub_self, Pi.sub_apply, Pi.smul_apply] at this
      simp only [colMat, Matrix.of_apply, Fin.cases_zero, Pi.add_apply, Pi.smul_apply, hA, hB,
        smul_eq_mul, one_mul]
      rw [this]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    · have := haU _ (htan (0, Pi.single j 1))
      rw [hdU] at this
      simp only [colMat, Matrix.of_apply, Fin.cases_succ, hX]
      exact this.symm
  have hdetB : (colMat B X).det = Complex.I * (colMat A X).det := by
    have := det_colMat_linear B A X 1 (-Complex.I)
    rw [hBA] at this
    linear_combination -this
  -- the columns of the tube cube
  have hT := hasFDerivAt_tubeMap 𝔇.q s' ε v
  have hmat : (Matrix.of fun i j : Fin (𝔇.q + 1) =>
      fderiv ℝ (fun x' => 𝔇.z (tubeCube 𝔇 Ψ s' ε x') i) v (Pi.single j 1)) =
      colMat (((circD ε (v 0)).re : ℂ) • A + ((circD ε (v 0)).im : ℂ) • B) X := by
    ext k j
    have hc := fun u => fderiv_z_comp (𝔇 := 𝔇) (Ψ := Ψ) hT (hd _) k u
    refine Fin.cases ?_ (fun j => ?_) j
    · simp only [Matrix.of_apply, colMat, Fin.cases_zero]
      have h1 := hc (Pi.single 0 1)
      rw [tubeD_zero] at h1
      refine h1.trans ?_
      have hsplit : ((circD ε (v 0)), (0 : Fin 𝔇.q → ℝ)) =
          (circD ε (v 0)).re • ((1 : ℂ), (0 : Fin 𝔇.q → ℝ)) +
            (circD ε (v 0)).im • (Complex.I, (0 : Fin 𝔇.q → ℝ)) := by
        ext
        · simp [Complex.real_smul, Complex.re_add_im]
        · simp
      rw [hsplit, map_add, map_smul, map_smul]
      simp [hA, hB, Complex.real_smul]
      rfl
    · simp only [Matrix.of_apply, colMat, Fin.cases_succ]
      have h1 := hc (Pi.single j.succ 1)
      rw [tubeD_succ] at h1
      exact h1
  -- assemble
  unfold CubeDatum.perDens
  rw [hmat, det_colMat_linear, hdetB, fibDens_eq hd]
  show MvPolynomial.eval y 𝔇.b / (s' - MvPolynomial.eval y 𝔇.U) *
      (((circD ε (v 0)).re : ℂ) * (colMat A X).det +
        ((circD ε (v 0)).im : ℂ) * (Complex.I * (colMat A X).det)) =
    -(2 * Real.pi * Complex.I) * (MvPolynomial.eval y 𝔇.b * (colMat A X).det)
  have hre : ((circD ε (v 0)).re : ℂ) + ((circD ε (v 0)).im : ℂ) * Complex.I = circD ε (v 0) :=
    Complex.re_add_im _
  have hsσ : s' - MvPolynomial.eval y 𝔇.U =
      -((ε : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (v 0 : ℝ))) := by
    rw [hUy, hσ, circ]; ring
  have hne : (ε : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (v 0 : ℝ)) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.2 hε) (Complex.exp_ne_zero _)
  have : ((circD ε (v 0)).re : ℂ) * (colMat A X).det +
      ((circD ε (v 0)).im : ℂ) * (Complex.I * (colMat A X).det) =
      circD ε (v 0) * (colMat A X).det := by
    conv_rhs => rw [← hre]
    ring
  have hε' : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε
  rw [this, hsσ, circD]
  field_simp

/-! ## Continuity of fibre periods -/

theorem continuous_fibDens {Ψ : ℂ → Cub 𝔇.q 𝔇.N} (hΨ : ContDiff ℝ (⊤ : ℕ∞) (hat Ψ)) :
    Continuous fun w : ℂ × (Fin 𝔇.q → ℝ) => 𝔇.fibDens Ψ w.1 w.2 := by
  have hd : Differentiable ℝ (hat Ψ) := hΨ.differentiable (by simp)
  have hfd : Continuous (fderiv ℝ (hat Ψ)) := hΨ.continuous_fderiv (by simp)
  simp_rw [fibDens_eq hd]
  refine Continuous.mul ?_ (Continuous.matrix_det ?_)
  · exact (MvPolynomial.continuous_eval _).comp hΨ.continuous
  · refine continuous_pi fun k => continuous_pi fun j => ?_
    refine Fin.cases ?_ (fun j => ?_) j
    · simp only [colMat, Matrix.of_apply, Fin.cases_zero]
      exact (continuous_apply _).comp (hfd.clm_apply continuous_const)
    · simp only [colMat, Matrix.of_apply, Fin.cases_succ]
      exact (continuous_apply _).comp (hfd.clm_apply continuous_const)

theorem continuous_fibPer {s₀ : ℂ} (Φ : 𝔇.FibFam s₀) : Continuous (𝔇.fibPer Φ) := by
  unfold CubeDatum.fibPer
  refine continuous_finsetSum _ fun j _ => continuous_const.mul ?_
  exact continuous_parametric_integral_of_continuous (μ := volume)
    (continuous_fibDens (Φ.smooth j)) (isCompact_Icc : IsCompact (cube 𝔇.q))

/-! ## Fubini on the cube -/

theorem integral_cube_succ {q : ℕ} (g : ℝ → (Fin q → ℝ) → ℂ)
    (hg : Continuous fun p : ℝ × (Fin q → ℝ) => g p.1 p.2) :
    ∫ v in cube (q + 1), g (v 0) (Fin.tail v) =
      ∫ θ in Icc (0 : ℝ) 1, ∫ x in cube q, g θ x := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (q + 1) => ℝ) 0 with he
  have hmp : MeasurePreserving e volume ((volume : Measure ℝ).prod (volume : Measure (Fin q → ℝ))) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (q + 1) => ℝ) 0
  have hev : ∀ v, e v = (v 0, Fin.tail v) := fun v => by
    simp [he, MeasurableEquiv.piFinSuccAbove_apply]
  set S : Set (ℝ × (Fin q → ℝ)) := Icc (0 : ℝ) 1 ×ˢ cube q with hS
  have hpre : cube (q + 1) = e ⁻¹' S := by
    ext v
    simp only [cube, mem_preimage, hev, hS, mem_prod, mem_Icc, Pi.le_def, Fin.forall_fin_succ,
      Pi.zero_apply, Pi.one_apply, Fin.tail]
    tauto
  have h1 := hmp.setIntegral_preimage_emb e.measurableEmbedding (fun p => g p.1 p.2) S
  simp only [hev] at h1
  rw [hpre, h1, hS, setIntegral_prod]
  exact hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

/-! ## The period of the tube -/

theorem setIntegral_cube_congr {n : ℕ} {f g : (Fin n → ℝ) → ℂ}
    (h : ∀ v ∈ oCube n, f v = g v) : ∫ v in cube n, f v = ∫ v in cube n, g v := by
  have hae : oCube n =ᵐ[volume] (Icc (0 : Fin n → ℝ) 1) := by
    have := Measure.univ_pi_Ioo_ae_eq_Icc (μ := fun _ : Fin n => (volume : Measure ℝ))
      (f := 0) (g := 1)
    simpa [oCube, ← volume_pi] using this
  rw [cube, ← setIntegral_congr_set hae, ← setIntegral_congr_set hae]
  exact setIntegral_congr_fun (isOpen_oCube n).measurableSet h

theorem tail_mem_oCube {q : ℕ} {v : Fin (q + 1) → ℝ} (hv : v ∈ oCube (q + 1)) :
    Fin.tail v ∈ oCube q := fun i _ => hv i.succ (mem_univ _)

theorem integral_perDens_tubeCube {Ψ : ℂ → Cub 𝔇.q 𝔇.N} (hsm : ContDiff ℝ (⊤ : ℕ∞) (hat Ψ))
    {W : Set ℂ} (hWo : IsOpen W) (hW : ∀ s'' ∈ W, ∀ x ∈ cube 𝔇.q, Ψ s'' x ∈ 𝔇.F s'')
    {s' : ℂ} {ε : ℝ} (hε : ε ≠ 0) (hcirc : ∀ θ : ℝ, circ s' ε θ ∈ W) :
    ∫ v in cube (𝔇.q + 1), 𝔇.perDens (tubeCube 𝔇 Ψ s' ε) s' v =
      -(2 * Real.pi * Complex.I) *
        ∫ θ in Icc (0 : ℝ) 1, ∫ x in cube 𝔇.q, 𝔇.fibDens Ψ (circ s' ε θ) x := by
  have h1 : ∫ v in cube (𝔇.q + 1), 𝔇.perDens (tubeCube 𝔇 Ψ s' ε) s' v =
      ∫ v in cube (𝔇.q + 1), -(2 * Real.pi * Complex.I) *
        𝔇.fibDens Ψ (circ s' ε (v 0)) (Fin.tail v) :=
    setIntegral_cube_congr fun v hv =>
      perDens_tubeCube hsm hWo hW hε (hcirc _) (tail_mem_oCube hv)
  have hc : Continuous fun p : ℝ × (Fin 𝔇.q → ℝ) => (circ s' ε p.1, p.2) :=
    ((continuous_circ s').comp (continuous_const.prodMk continuous_fst)).prodMk continuous_snd
  have hcont : Continuous fun p : ℝ × (Fin 𝔇.q → ℝ) =>
      𝔇.fibDens Ψ (circ s' ε p.1) p.2 :=
    Continuous.comp (g := fun w : ℂ × (Fin 𝔇.q → ℝ) => 𝔇.fibDens Ψ w.1 w.2)
      (f := fun p : ℝ × (Fin 𝔇.q → ℝ) => (circ s' ε p.1, p.2)) (continuous_fibDens hsm) hc
  have h2 : ∫ v in cube (𝔇.q + 1), 𝔇.fibDens Ψ (circ s' ε (v 0)) (Fin.tail v) =
      ∫ θ in Icc (0 : ℝ) 1, ∫ x in cube 𝔇.q, 𝔇.fibDens Ψ (circ s' ε θ) x :=
    integral_cube_succ (fun θ x => 𝔇.fibDens Ψ (circ s' ε θ) x) hcont
  rw [h1, ← h2]
  exact integral_const_mul _ _

/-- **The period of the tube**: `per (tube Φ s' ε) s' = -2πi ∫_0^1 fibPer Φ (s' + ε e^{2πiθ}) dθ`. -/
theorem per_tube {s₀ : ℂ} (Φ : 𝔇.FibFam s₀) {W : Set ℂ} (hWo : IsOpen W)
    (hW : ∀ s'' ∈ W, ∀ j, ∀ x ∈ cube 𝔇.q, Φ.Ψ j s'' x ∈ 𝔇.F s'')
    {s' : ℂ} {ε : ℝ} (hε : ε ≠ 0) (hcirc : ∀ θ : ℝ, circ s' ε θ ∈ W) :
    𝔇.per (tube 𝔇 Φ s' ε) s' =
      -(2 * Real.pi * Complex.I) * ∫ θ in Icc (0 : ℝ) 1, 𝔇.fibPer Φ (circ s' ε θ) := by
  have hj : ∀ j, ∫ v in cube (𝔇.q + 1), 𝔇.perDens (tubeCube 𝔇 (Φ.Ψ j) s' ε) s' v =
      -(2 * Real.pi * Complex.I) *
        ∫ θ in Icc (0 : ℝ) 1, ∫ x in cube 𝔇.q, 𝔇.fibDens (Φ.Ψ j) (circ s' ε θ) x := fun j =>
    integral_perDens_tubeCube (Φ.smooth j) hWo (fun s'' hs'' x hx => hW s'' hs'' j x hx) hε hcirc
  rw [tube, LerayCalc.per_sum]
  have hj' : ∀ j, 𝔇.per (Φ.coef j • Finsupp.single (tubeCube 𝔇 (Φ.Ψ j) s' ε) 1) s' =
      (Φ.coef j : ℂ) * (-(2 * Real.pi * Complex.I) *
        ∫ θ in Icc (0 : ℝ) 1, ∫ x in cube 𝔇.q, 𝔇.fibDens (Φ.Ψ j) (circ s' ε θ) x) := fun j => by
    rw [LerayCalc.per_zsmul, LerayCalc.per_single, hj, Int.cast_one, one_mul]
  rw [Finset.sum_congr rfl fun j _ => hj' j]
  unfold CubeDatum.fibPer
  rw [integral_finsetSum]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul]; ring
  · intro j _
    refine Continuous.integrableOn_Icc (continuous_const.mul ?_)
    exact (continuous_parametric_integral_of_continuous (μ := volume)
      (continuous_fibDens (Φ.smooth j)) (isCompact_Icc : IsCompact (cube 𝔇.q))).comp
      ((continuous_circ s').comp (continuous_const.prodMk continuous_id))

/-! ## Shrinking the tube -/

/-- The average of the fibre period over the circle of radius `ε`. -/
def tubeAvg {s₀ : ℂ} (Φ : 𝔇.FibFam s₀) (s' : ℂ) (ε : ℝ) : ℂ :=
  ∫ θ in Icc (0 : ℝ) 1, 𝔇.fibPer Φ (circ s' ε θ)

theorem continuous_tubeAvg {s₀ : ℂ} (Φ : 𝔇.FibFam s₀) (s' : ℂ) :
    Continuous (tubeAvg Φ s') :=
  continuous_parametric_integral_of_continuous (μ := volume)
    (f := fun ε θ => 𝔇.fibPer Φ (circ s' ε θ))
    ((continuous_fibPer Φ).comp (continuous_circ s')) isCompact_Icc

theorem tubeAvg_zero {s₀ : ℂ} (Φ : 𝔇.FibFam s₀) (s' : ℂ) : tubeAvg Φ s' 0 = 𝔇.fibPer Φ s' := by
  simp [tubeAvg, circ]

end LerayTube

end SemialgMoments.ArithVar.VarN
