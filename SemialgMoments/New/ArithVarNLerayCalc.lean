module

public import SemialgMoments.New.ArithVarNDefs

/-!
# Calculus on a cube datum (for `LerayHyp`)

Basic tools for the proof of `LerayHyp` from the topological tube hypothesis
(`New/ArithVarNLerayHyp.lean`):

* `per_add`, `per_single`, …: the period is additive in the chain.
* `hasFDerivAt_eval`: the (complex) derivative of a polynomial, `polyD P y w = Σ_l ∂_l P(y) w_l`.
* `tangent_factor`: on the tangent space `T_y Y = ker dP` of `Y` at `y ∈ Y` (`z` étale), every
  `ℂ`-linear functional is a combination `Σ_k a_k dz_k` of the étale coordinates.
* `fderiv_eval_comp`: the chain rule for `y ↦ P(y)` along a real-differentiable map.
* `tangent_of_eventually_mem`: derivatives of maps into `Y` are tangent to `Y`.
* `det_eq_zero_of_vecMul`: a square matrix whose columns are killed by a nonzero functional is
  singular.
-/

@[expose] public section
noncomputable section

open Filter Topology Metric Set MeasureTheory

namespace SemialgMoments.ArithVar.VarN

namespace LerayCalc

/-! ## The period is additive -/

section per

variable (𝔇 : CubeDatum)

theorem per_add (Z Z' : Chain (𝔇.q + 1) 𝔇.N) (s : ℂ) :
    𝔇.per (Z + Z') s = 𝔇.per Z s + 𝔇.per Z' s := by
  unfold CubeDatum.per
  rw [Finsupp.sum_add_index']
  · intro c; simp
  · intro c n₁ n₂; push_cast; ring

theorem per_zero (s : ℂ) : 𝔇.per 0 s = 0 := by
  simp [CubeDatum.per]

theorem per_single (c : Cub (𝔇.q + 1) 𝔇.N) (n : ℤ) (s : ℂ) :
    𝔇.per (Finsupp.single c n) s = n * ∫ x in cube (𝔇.q + 1), 𝔇.perDens c s x := by
  unfold CubeDatum.per
  rw [Finsupp.sum_single_index]
  simp

theorem per_neg (Z : Chain (𝔇.q + 1) 𝔇.N) (s : ℂ) : 𝔇.per (-Z) s = - 𝔇.per Z s := by
  have := per_add 𝔇 Z (-Z) s
  rw [add_neg_cancel, per_zero] at this
  linear_combination -this

theorem per_zsmul (n : ℤ) (Z : Chain (𝔇.q + 1) 𝔇.N) (s : ℂ) :
    𝔇.per (n • Z) s = n * 𝔇.per Z s := by
  unfold CubeDatum.per
  rw [Finsupp.sum_smul_index']
  · rw [Finsupp.sum, Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [smul_eq_mul, Int.cast_mul]; ring
  · intro c; simp

theorem per_sum {ι : Type*} (S : Finset ι) (Z : ι → Chain (𝔇.q + 1) 𝔇.N) (s : ℂ) :
    𝔇.per (∑ i ∈ S, Z i) s = ∑ i ∈ S, 𝔇.per (Z i) s := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [per_zero]
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, per_add, ih]

/-- A chain is a sum of its cubes. -/
theorem per_eq_sum (Z : Chain (𝔇.q + 1) 𝔇.N) (s : ℂ) :
    𝔇.per Z s = ∑ c ∈ Z.support, (Z c : ℂ) * ∫ x in cube (𝔇.q + 1), 𝔇.perDens c s x := rfl

end per

/-! ## Derivatives of polynomials -/

section poly

variable {n : ℕ}

/-- The derivative of a polynomial at `y`. -/
def polyD (P : MvPolynomial (Fin n) ℂ) (y : Fin n → ℂ) : (Fin n → ℂ) →L[ℂ] ℂ :=
  ∑ l, MvPolynomial.eval y (MvPolynomial.pderiv l P) • ContinuousLinearMap.proj l

theorem polyD_apply (P : MvPolynomial (Fin n) ℂ) (y w : Fin n → ℂ) :
    polyD P y w = ∑ l, MvPolynomial.eval y (MvPolynomial.pderiv l P) * w l := by
  simp [polyD]

theorem hasFDerivAt_eval (P : MvPolynomial (Fin n) ℂ) (y : Fin n → ℂ) :
    HasFDerivAt (fun y => MvPolynomial.eval y P) (polyD P y) y := by
  induction P using MvPolynomial.induction_on generalizing y with
  | C a =>
    have : polyD (MvPolynomial.C a) y = 0 := by
      ext w; simp [polyD]
    rw [this]
    simpa using hasFDerivAt_const a y
  | add p q hp hq =>
    have : polyD (p + q) y = polyD p y + polyD q y := by
      ext w; simp [polyD_apply, Finset.sum_add_distrib, add_mul]
    rw [this]
    convert (hp y).add (hq y) using 1
    funext y; simp
  | mul_X p l hp =>
    have hX : HasFDerivAt (fun y : Fin n → ℂ => y l) (ContinuousLinearMap.proj l) y :=
      hasFDerivAt_apply (𝕜 := ℂ) l y
    have := (hp y).mul hX
    convert this using 1
    · funext y; simp
    · ext w
      simp only [polyD_apply, Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, map_add,
        map_mul, MvPolynomial.eval_X, add_mul, Finset.sum_add_distrib, add_apply, smul_apply,
        ContinuousLinearMap.proj_apply, Pi.single_apply]
      rw [Finset.mul_sum]
      congr 1
      · simp [apply_ite (MvPolynomial.eval y)]
      · refine Finset.sum_congr rfl fun j _ => ?_; ring

theorem hasFDerivAt_eval_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : MvPolynomial (Fin n) ℂ) {c : E → Fin n → ℂ} {x : E} {c' : E →L[ℝ] (Fin n → ℂ)}
    (hc : HasFDerivAt c c' x) :
    HasFDerivAt (fun x' => MvPolynomial.eval (c x') P)
      (((polyD P (c x)).restrictScalars ℝ).comp c') x :=
  ((hasFDerivAt_eval P (c x)).restrictScalars ℝ).comp x hc

/-- The chain rule for a polynomial along a real-differentiable map. -/
theorem fderiv_eval_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : MvPolynomial (Fin n) ℂ) {c : E → Fin n → ℂ} {x : E} (hc : DifferentiableAt ℝ c x)
    (v : E) : fderiv ℝ (fun x' => MvPolynomial.eval (c x') P) x v = polyD P (c x) (fderiv ℝ c x v) :=
  by rw [(hasFDerivAt_eval_comp P hc.hasFDerivAt).fderiv]; rfl

/-- The derivative of a coordinate. -/
theorem fderiv_coord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : E → Fin n → ℂ} {x : E} (hc : DifferentiableAt ℝ c x) (l : Fin n) (v : E) :
    fderiv ℝ (fun x' => c x' l) x v = fderiv ℝ c x v l := by
  rw [fderiv_apply hc l]; rfl

end poly

/-! ## Tangent vectors of `Y` -/

section tangent

variable (𝔇 : CubeDatum)

/-- **The étale coordinates span the cotangent space**: on `ker dP`, every linear functional
`Σ λ_l w_l` is a combination `Σ_k a_k w_{z_k}` of the `z`-coordinates. -/
theorem tangent_factor {y : Fin 𝔇.N → ℂ} (hy : y ∈ 𝔇.Y) (lam : Fin 𝔇.N → ℂ) :
    ∃ a : Fin (𝔇.q + 1) → ℂ, ∀ w : Fin 𝔇.N → ℂ, (∀ i, polyD (𝔇.eqs i) y w = 0) →
      ∑ l, lam l * w l = ∑ k, a k * w (Fin.castAdd 𝔇.k k) := by
  set J : Matrix (Fin 𝔇.k) (Fin 𝔇.N) ℂ :=
    Matrix.of fun i l => MvPolynomial.eval y (MvPolynomial.pderiv l (𝔇.eqs i)) with hJ
  set JL : Matrix (Fin 𝔇.k) (Fin 𝔇.k) ℂ :=
    Matrix.of fun i j => J i (Fin.natAdd (𝔇.q + 1) j) with hJL
  have hdet : IsUnit JL.det := isUnit_iff_ne_zero.2 (𝔇.etale y hy.1 hy.2)
  set μ : Fin 𝔇.k → ℂ := Matrix.vecMul (fun j => lam (Fin.natAdd (𝔇.q + 1) j)) JL⁻¹ with hμ
  have hμJ : Matrix.vecMul μ JL = fun j => lam (Fin.natAdd (𝔇.q + 1) j) := by
    rw [hμ, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hdet, Matrix.vecMul_one]
  refine ⟨fun k => lam (Fin.castAdd 𝔇.k k) - ∑ i, μ i * J i (Fin.castAdd 𝔇.k k), fun w hw => ?_⟩
  have hJw : ∀ i, ∑ l, J i l * w l = 0 := fun i => by
    rw [← hw i, polyD_apply]; rfl
  have h1 : ∑ l, lam l * w l = ∑ l, (lam l - ∑ i, μ i * J i l) * w l := by
    have : ∑ l, (∑ i, μ i * J i l) * w l = 0 := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      simp_rw [mul_assoc, ← Finset.mul_sum, hJw i, mul_zero]
    simp_rw [sub_mul, Finset.sum_sub_distrib, this, sub_zero]
  rw [h1, Fin.sum_univ_add]
  have h2 : ∀ j : Fin 𝔇.k, lam (Fin.natAdd (𝔇.q + 1) j) - ∑ i, μ i * J i (Fin.natAdd (𝔇.q + 1) j)
      = 0 := fun j => by
    have := congrFun hμJ j
    simp only [Matrix.vecMul, dotProduct, hJL, Matrix.of_apply] at this
    rw [this, sub_self]
  simp only [h2, zero_mul, Finset.sum_const_zero, add_zero]

/-- Derivatives of maps into `Y` are tangent to `Y`. -/
theorem tangent_of_eventually_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : E → Fin 𝔇.N → ℂ} {x : E} (hc : DifferentiableAt ℝ c x)
    (hY : ∀ᶠ x' in 𝓝 x, c x' ∈ 𝔇.Y) (v : E) (i : Fin 𝔇.k) :
    polyD (𝔇.eqs i) (c x) (fderiv ℝ c x v) = 0 := by
  rw [← fderiv_eval_comp _ hc]
  have : (fun x' => MvPolynomial.eval (c x') (𝔇.eqs i)) =ᶠ[𝓝 x] fun _ => 0 :=
    hY.mono fun x' hx' => hx'.1 i
  rw [this.fderiv_eq]
  simp

end tangent

/-- A square matrix whose columns are all killed by a nonzero functional is singular. -/
theorem det_eq_zero_of_vecMul {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) (a : Fin m → ℂ)
    (ha : a ≠ 0) (h : ∀ j, ∑ i, a i * M i j = 0) : M.det = 0 :=
  Matrix.exists_vecMul_eq_zero_iff.1 ⟨a, ha, funext fun j => by
    simpa [Matrix.vecMul, dotProduct] using h j⟩


end LerayCalc

end SemialgMoments.ArithVar.VarN
