module

public import SemialgMoments.Families.Main

/-!
# The explicit lift of `∂/∂u`, and `CtrlLiftHyp` from a Malgrange-type inequality

For a cube datum, `z` is étale on `Y`. With `y = (z, w)` and the Jacobians
`J_w = (∂ eqs_i / ∂ w_j)`, `J_z = (∂ eqs_i / ∂ z_j)`, a tangent vector to `Y` is determined by its
`z`-part. The lift of `v ∈ ℂ^{q+1}` is

`lift v = (v, -M v)`, with `M = det(J_w)⁻¹ adj(J_w) J_z` (Cramer's rule).

This is tangent to every level set of the equations (`polyD_eqs_liftv`), on the open set where
`det J_w ≠ 0`. Along `Y` the derivative of `U` is `DU(lift v) = Σ_m v_m ∇_m U`, where `∇U` is the
étale gradient (`grad`). With the face weights `c_j = z_j (z_j - 1)` and
`Φ = Σ_j |c_j ∇_j U|²`, the field

`ξ = lift (c_j · conj(c_j ∇_j U) / Φ)_j`

has `DU(ξ) = 1`, is tangent to the faces, and is smooth where `h ≠ 0`, `det J_w ≠ 0` and `Φ ≠ 0`.
`Φ(y) ≠ 0` says exactly that `y` is not a critical point of `U` on its stratum
`Y ∩ {z_i ∈ {0,1}, i ∈ I}`.

`MalgrangeHyp 𝔇` asks that off a finite set of values `s₀`, over a closed disc `B̄(s₀, 3r)`:
* `Φ ≠ 0` on `Y`, i.e. there are no stratified critical points;
* the explicit field `ξ` satisfies the growth bound of `CtrlLift`.

It is a statement about explicit semialgebraic functions of `y`.
`ctrlLiftHyp_of_malgrange : MalgrangeHyp 𝔇 → CtrlLiftHyp 𝔇`, so `LocTrivHyp` and `LocSysHyp`
follow from `MalgrangeHyp`.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric Matrix ComplexConjugate
open scoped ContDiff

namespace SemialgMoments.ArithVar.VarN

open CubeDatum LerayCalc SemialgMoments.Families CtrlIso

namespace ExplLift

variable (𝔇 : CubeDatum)

abbrev zi (j : Fin (𝔇.q + 1)) : Fin 𝔇.N := Fin.castAdd 𝔇.k j
abbrev wi (j : Fin 𝔇.k) : Fin 𝔇.N := Fin.natAdd (𝔇.q + 1) j

/-- The Jacobian in the `w` variables, as polynomials. -/
def JwP : Matrix (Fin 𝔇.k) (Fin 𝔇.k) (MvPolynomial (Fin 𝔇.N) ℂ) :=
  Matrix.of fun i j => MvPolynomial.pderiv (wi 𝔇 j) (𝔇.eqs i)

/-- The Jacobian in the `z` variables, as polynomials. -/
def JzP : Matrix (Fin 𝔇.k) (Fin (𝔇.q + 1)) (MvPolynomial (Fin 𝔇.N) ℂ) :=
  Matrix.of fun i j => MvPolynomial.pderiv (zi 𝔇 j) (𝔇.eqs i)

/-- `det J_w` at `y`. -/
def dJ (y : Fin 𝔇.N → ℂ) : ℂ := MvPolynomial.eval y (JwP 𝔇).det

/-- `adj(J_w) J_z`, as polynomials. -/
def QP : Matrix (Fin 𝔇.k) (Fin (𝔇.q + 1)) (MvPolynomial (Fin 𝔇.N) ℂ) := (JwP 𝔇).adjugate * JzP 𝔇

/-- `M = det(J_w)⁻¹ adj(J_w) J_z` at `y`. -/
def Mz (y : Fin 𝔇.N → ℂ) : Matrix (Fin 𝔇.k) (Fin (𝔇.q + 1)) ℂ :=
  Matrix.of fun j m => (dJ 𝔇 y)⁻¹ * MvPolynomial.eval y (QP 𝔇 j m)

/-- The lift of a `z`-vector. -/
def liftv (y : Fin 𝔇.N → ℂ) (v : Fin (𝔇.q + 1) → ℂ) : Fin 𝔇.N → ℂ :=
  Fin.append v (-(Mz 𝔇 y *ᵥ v))

/-- The étale gradient of `U`. -/
def grad (y : Fin 𝔇.N → ℂ) (m : Fin (𝔇.q + 1)) : ℂ :=
  MvPolynomial.eval y (MvPolynomial.pderiv (zi 𝔇 m) 𝔇.U) -
    ∑ j, MvPolynomial.eval y (MvPolynomial.pderiv (wi 𝔇 j) 𝔇.U) * Mz 𝔇 y j m

/-- The face weights `z_j (z_j - 1)`. -/
def wt (y : Fin 𝔇.N → ℂ) (j : Fin (𝔇.q + 1)) : ℂ := 𝔇.z y j * (𝔇.z y j - 1)

/-- `Φ = Σ_j |c_j ∇_j U|²`. -/
def Φ (y : Fin 𝔇.N → ℂ) : ℝ := ∑ j, ‖wt 𝔇 y j * grad 𝔇 y j‖ ^ 2

/-- The coefficient `b_j = conj(c_j ∇_j U) / Φ`. -/
def bco (j : Fin (𝔇.q + 1)) (y : Fin 𝔇.N → ℂ) : ℂ :=
  conj (wt 𝔇 y j * grad 𝔇 y j) / (Φ 𝔇 y : ℂ)

/-- The explicit field. -/
def ξ (y : Fin 𝔇.N → ℂ) : Fin 𝔇.N → ℂ := liftv 𝔇 y fun j => wt 𝔇 y j * bco 𝔇 j y

/-- The open set where everything is defined. -/
def G₀ : Set (Fin 𝔇.N → ℂ) :=
  {y | MvPolynomial.eval y 𝔇.h ≠ 0 ∧ dJ 𝔇 y ≠ 0 ∧ Φ 𝔇 y ≠ 0}

/-! ## Algebra -/

theorem polyD_liftv (P : MvPolynomial (Fin 𝔇.N) ℂ) (y : Fin 𝔇.N → ℂ) (v : Fin (𝔇.q + 1) → ℂ) :
    polyD P y (liftv 𝔇 y v) =
      ∑ m, MvPolynomial.eval y (MvPolynomial.pderiv (zi 𝔇 m) P) * v m -
        ∑ j, MvPolynomial.eval y (MvPolynomial.pderiv (wi 𝔇 j) P) * (Mz 𝔇 y *ᵥ v) j := by
  rw [polyD_apply, Fin.sum_univ_add]
  simp only [liftv, Fin.append_left, Fin.append_right, Pi.neg_apply, mul_neg,
    Finset.sum_neg_distrib, sub_eq_add_neg]

theorem eval_JwP (y : Fin 𝔇.N → ℂ) (i j : Fin 𝔇.k) :
    ((JwP 𝔇).map (MvPolynomial.eval y)) i j =
      MvPolynomial.eval y (MvPolynomial.pderiv (wi 𝔇 j) (𝔇.eqs i)) := rfl

theorem dJ_eq (y : Fin 𝔇.N → ℂ) : dJ 𝔇 y = ((JwP 𝔇).map (MvPolynomial.eval y)).det := by
  rw [dJ, RingHom.map_det]; rfl

/-- **The lift is tangent to the level sets of the equations.** -/
theorem polyD_eqs_liftv {y : Fin 𝔇.N → ℂ} (hd : dJ 𝔇 y ≠ 0) (i : Fin 𝔇.k)
    (v : Fin (𝔇.q + 1) → ℂ) : polyD (𝔇.eqs i) y (liftv 𝔇 y v) = 0 := by
  rw [polyD_liftv]
  set A := (JwP 𝔇).map (MvPolynomial.eval y) with hA
  set B := (JzP 𝔇).map (MvPolynomial.eval y) with hB
  have hM : Mz 𝔇 y = (dJ 𝔇 y)⁻¹ • (A.adjugate * B) := by
    have hadj : A.adjugate = ((JwP 𝔇).adjugate).map (MvPolynomial.eval y) := by
      rw [hA]; exact (RingHom.map_adjugate (MvPolynomial.eval y) (JwP 𝔇)).symm
    ext j m
    rw [Matrix.smul_apply, smul_eq_mul, hadj, hB, ← Matrix.map_mul]; rfl
  have hAM : A * Mz 𝔇 y = B := by
    rw [hM, Matrix.mul_smul, ← Matrix.mul_assoc, Matrix.mul_adjugate, ← dJ_eq, Matrix.smul_mul,
      Matrix.one_mul, smul_smul, inv_mul_cancel₀ hd, one_smul]
  have h1 : ∑ j, MvPolynomial.eval y (MvPolynomial.pderiv (wi 𝔇 j) (𝔇.eqs i)) *
      (Mz 𝔇 y *ᵥ v) j = (A *ᵥ (Mz 𝔇 y *ᵥ v)) i := by
    simp only [mulVec, dotProduct]; rfl
  have h2 : ∑ m, MvPolynomial.eval y (MvPolynomial.pderiv (zi 𝔇 m) (𝔇.eqs i)) * v m =
      (B *ᵥ v) i := by
    simp only [mulVec, dotProduct]; rfl
  rw [h1, h2, mulVec_mulVec, hAM, sub_self]

/-- **`DU` of a lift is the étale gradient applied to the `z`-part.** -/
theorem polyD_U_liftv (y : Fin 𝔇.N → ℂ) (v : Fin (𝔇.q + 1) → ℂ) :
    polyD 𝔇.U y (liftv 𝔇 y v) = ∑ m, v m * grad 𝔇 y m := by
  rw [polyD_liftv]
  simp only [grad, mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun m _ => mul_comm _ _
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => by ring

theorem lift_one {y : Fin 𝔇.N → ℂ} (hΦ : Φ 𝔇 y ≠ 0) : polyD 𝔇.U y (ξ 𝔇 y) = 1 := by
  rw [ξ, polyD_U_liftv]
  have : ∀ m, wt 𝔇 y m * bco 𝔇 m y * grad 𝔇 y m =
      ((‖wt 𝔇 y m * grad 𝔇 y m‖ ^ 2 : ℝ) : ℂ) / (Φ 𝔇 y : ℂ) := fun m => by
    rw [bco, Complex.ofReal_pow, ← Complex.conj_mul']; ring
  simp only [this, ← Finset.sum_div]
  rw [← Complex.ofReal_sum, ← Φ, div_self (Complex.ofReal_ne_zero.2 hΦ)]

theorem face_eq (y : Fin 𝔇.N → ℂ) (j : Fin (𝔇.q + 1)) :
    ξ 𝔇 y (Fin.castAdd 𝔇.k j) = 𝔇.z y j * (𝔇.z y j - 1) * bco 𝔇 j y := by
  simp only [ξ, liftv, Fin.append_left, wt]

/-! ## Smoothness -/

/-- Where `det J_w ≠ 0`. -/
def Bd : Set (Fin 𝔇.N → ℂ) := {y | dJ 𝔇 y ≠ 0}

theorem hev (P : MvPolynomial (Fin 𝔇.N) ℂ) :
    ContDiff ℝ ∞ fun y : Fin 𝔇.N → ℂ => MvPolynomial.eval y P :=
  (contDiff_mvEval P).restrict_scalars ℝ

theorem isOpen_Bd : IsOpen (Bd 𝔇) := isOpen_ne_fun (hev 𝔇 _).continuous continuous_const

theorem contDiffOn_Mz (j : Fin 𝔇.k) (m : Fin (𝔇.q + 1)) :
    ContDiffOn ℝ ∞ (fun y => Mz 𝔇 y j m) (Bd 𝔇) := by
  simp only [Mz, of_apply]
  exact ((hev 𝔇 _).contDiffOn.inv fun y hy => hy).mul (hev 𝔇 _).contDiffOn

theorem contDiffOn_grad (m : Fin (𝔇.q + 1)) :
    ContDiffOn ℝ ∞ (fun y => grad 𝔇 y m) (Bd 𝔇) := by
  simp only [grad]
  exact (hev 𝔇 _).contDiffOn.sub
    (ContDiffOn.sum fun j _ => (hev 𝔇 _).contDiffOn.mul (contDiffOn_Mz 𝔇 j m))

theorem contDiff_wt (j : Fin (𝔇.q + 1)) : ContDiff ℝ ∞ fun y => wt 𝔇 y j := by
  show ContDiff ℝ ∞ fun y : Fin 𝔇.N → ℂ => y (Fin.castAdd 𝔇.k j) * (y (Fin.castAdd 𝔇.k j) - 1)
  exact (contDiff_apply ℝ ℂ _).mul ((contDiff_apply ℝ ℂ _).sub contDiff_const)

theorem contDiffOn_Φ : ContDiffOn ℝ ∞ (Φ 𝔇) (Bd 𝔇) := by
  unfold Φ
  exact ContDiffOn.sum fun j _ =>
    (contDiff_norm_sq ℝ).comp_contDiffOn ((contDiff_wt 𝔇 j).contDiffOn.mul (contDiffOn_grad 𝔇 j))

theorem G₀_eq : G₀ 𝔇 = {y | MvPolynomial.eval y 𝔇.h ≠ 0} ∩ (Bd 𝔇 ∩ Φ 𝔇 ⁻¹' {0}ᶜ) := by
  ext y; simp [G₀, Bd]

theorem isOpen_G₀ : IsOpen (G₀ 𝔇) := by
  rw [G₀_eq]
  exact (isOpen_ne_fun (hev 𝔇 _).continuous continuous_const).inter
    ((contDiffOn_Φ 𝔇).continuousOn.isOpen_inter_preimage (isOpen_Bd 𝔇) isOpen_compl_singleton)

theorem G₀_sub_Bd : G₀ 𝔇 ⊆ Bd 𝔇 := fun _ hy => hy.2.1

theorem contDiffOn_bco (j : Fin (𝔇.q + 1)) : ContDiffOn ℝ ∞ (bco 𝔇 j) (G₀ 𝔇) := by
  have h1 : ContDiffOn ℝ ∞ (fun y => conj (wt 𝔇 y j * grad 𝔇 y j)) (G₀ 𝔇) :=
    Complex.conjCLE.contDiff.comp_contDiffOn
      (((contDiff_wt 𝔇 j).contDiffOn.mul (contDiffOn_grad 𝔇 j)).mono (G₀_sub_Bd 𝔇))
  have h2 : ContDiffOn ℝ ∞ (fun y => (Φ 𝔇 y : ℂ)) (G₀ 𝔇) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn ((contDiffOn_Φ 𝔇).mono (G₀_sub_Bd 𝔇))
  have h3 := h1.mul (h2.inv fun y hy => Complex.ofReal_ne_zero.2 hy.2.2)
  refine h3.congr fun y _ => ?_
  simp [bco, div_eq_mul_inv]

theorem contDiffOn_ξ : ContDiffOn ℝ ∞ (ξ 𝔇) (G₀ 𝔇) := by
  refine contDiffOn_pi.2 fun l => ?_
  refine Fin.addCases (fun j => ?_) (fun j => ?_) l
  · simp only [ξ, liftv, Fin.append_left]
    exact (contDiff_wt 𝔇 j).contDiffOn.mul (contDiffOn_bco 𝔇 j)
  · simp only [ξ, liftv, Fin.append_right, Pi.neg_apply, mulVec, dotProduct]
    exact (ContDiffOn.sum fun m _ => ((contDiffOn_Mz 𝔇 j m).mono (G₀_sub_Bd 𝔇)).mul
      ((contDiff_wt 𝔇 m).contDiffOn.mul (contDiffOn_bco 𝔇 m))).neg

theorem dJ_ne_of_mem_Y {y : Fin 𝔇.N → ℂ} (hy : y ∈ 𝔇.Y) : dJ 𝔇 y ≠ 0 := by
  rw [dJ_eq]
  exact 𝔇.etale y hy.1 hy.2

end ExplLift

open ExplLift in
/-- **The Malgrange-type hypothesis**, for the explicit field: off a finite set of values `s₀`,
over a closed disc `B̄(s₀, 3r)`, `U` has no critical points on the strata of `(Y, D)` (`Φ ≠ 0`),
and the explicit lift satisfies the growth bound. -/
def MalgrangeHyp (𝔇 : CubeDatum) : Prop :=
  ∃ E : Set ℂ, E.Finite ∧ ∀ s₀ ∉ E, ∃ r > 0, ∃ C : ℝ, ∀ y ∈ 𝔇.Y,
    dist (MvPolynomial.eval y 𝔇.U) s₀ ≤ 3 * r → Φ 𝔇 y ≠ 0 ∧
      ‖ξ 𝔇 y‖ + ‖(MvPolynomial.eval y 𝔇.h)⁻¹‖ ^ 2 * ‖polyD 𝔇.h y (ξ 𝔇 y)‖ ≤
        C * (1 + ‖y‖ + ‖(MvPolynomial.eval y 𝔇.h)⁻¹‖)

open ExplLift in
/-- **`CtrlLiftHyp` from the Malgrange-type inequality**, via the explicit lift. -/
theorem ctrlLiftHyp_of_malgrange {𝔇 : CubeDatum} (h : MalgrangeHyp 𝔇) : CtrlLiftHyp 𝔇 := by
  obtain ⟨E, hE, hM⟩ := h
  refine ⟨E, hE, fun s₀ hs₀ => ?_⟩
  obtain ⟨r, hr, C, hC⟩ := hM s₀ hs₀
  exact ⟨r, hr, ⟨
    { G₀ := G₀ 𝔇
      ξ := ξ 𝔇
      b := bco 𝔇
      C := C
      isOpen := isOpen_G₀ 𝔇
      smooth := contDiffOn_ξ 𝔇
      cont_b := fun j => (contDiffOn_bco 𝔇 j).continuousOn
      h_ne := fun y hy => hy.1
      cover := fun y hy hd => ⟨hy.2, dJ_ne_of_mem_Y 𝔇 hy, (hC y hy hd).1⟩
      tangent := fun y hy i => polyD_eqs_liftv 𝔇 hy.2.1 i _
      lift := fun y hy => lift_one 𝔇 hy.2.2
      face := fun y _ j => face_eq 𝔇 y j
      growth := fun y hy hd => (hC y hy hd).2 }⟩⟩

/-- **`LocTrivHyp` from the Malgrange-type inequality.** -/
theorem locTrivHyp_of_malgrange {𝔇 : CubeDatum} (h : MalgrangeHyp 𝔇) : LocTrivHyp 𝔇 :=
  locTrivHyp_of_ctrlLift (ctrlLiftHyp_of_malgrange h)

/-- **`∀ n, VarInclusion n` with the Malgrange-type inequality in place of the isotopy.** -/
theorem varInclusion_all_malgrange (hL : ∀ n, LiftHyp n) (hM : ∀ 𝔇 : CubeDatum, MalgrangeHyp 𝔇)
    (hTube : ∀ 𝔇 : CubeDatum, TubeHypAt 𝔇)
    (hP : ∀ 𝔇 : CubeDatum, 𝔇.q = 1 → RayOne.PlaneRepHyp 𝔇)
    (hRF : ∀ 𝔇 : CubeDatum, 2 ≤ 𝔇.q → RayFibHyp 𝔇) : ∀ n, VarInclusion n :=
  varInclusion_all_ctrl hL (fun 𝔇 => ctrlLiftHyp_of_malgrange (hM 𝔇)) hTube hP hRF

end SemialgMoments.ArithVar.VarN
