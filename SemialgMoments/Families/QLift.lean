module

public import SemialgMoments.Families.QLinAlg

/-!
# The weighted least-norm lift, and `CtrlLiftHyp` from a weighted Malgrange condition

`GrowthHyp` (growth of the explicit étale lift) is false in general (`not_growthHyp_cex`): the étale
lift ignores the `w`-directions. Here the lift is the least-norm lift of `∂/∂u` for the weighted
quadratic form on `z`-vectors `v`

`Q(v) = Σ_j |v_j|² / |c'_j|² + ‖M v‖² + |h⁻² Dh(lift v)|²`, `c'_j = z_j (z_j - 1) / (1 + |z_j|²)`,

written without division as `ξ_z = c' ⊙ x / NQ`, `x = S⁻¹ u`, `u = conj(c' ⊙ ∇U)`, with
`S = 1 + diag(c̄') (Mᴴ M + ℓ̄ ℓᵀ) diag(c')` (`QLinAlg`). It is tangent to `Y`, lifts `∂/∂u`, is a
multiple of `z_j (z_j - 1)` in the `z_j`-direction, is smooth where `h ≠ 0`, `det J_w ≠ 0`,
`NQ > 0`, and `‖ξ‖ + |h|⁻² |Dh ξ| ≤ (7/2) / √NQ` (`growth_le`).

* `WMalgrangeHyp 𝔇`: off a finite set of `s₀`, near the fibres over `B̄(s₀, 3r)`,
  `√NQ · (1 + ‖y‖ + |h|⁻¹) ≥ δ > 0` (a weighted Malgrange condition: `√NQ` is the norm of `dU`
  on `T_y Y` for the dual of `Q`).
* **`ctrlLiftHyp_of_wmalgrange : WMalgrangeHyp 𝔇 → CtrlLiftHyp 𝔇`**, so `LocTrivHyp` and
  `LocSysHyp` follow.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric Matrix ComplexConjugate
open scoped ContDiff

namespace SemialgMoments.ArithVar.VarN

open CubeDatum LerayCalc SemialgMoments.Families CtrlIso ExplLift QLin

namespace MatCD

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- Entrywise smoothness of a matrix-valued function. -/
def CD {α β : Type} (F : E → Matrix α β ℂ) (s : Set E) : Prop :=
  ∀ i j, ContDiffOn ℝ ∞ (fun y => F y i j) s

theorem cd_mul {α β γ : Type} [Fintype β] {A : E → Matrix α β ℂ} {B : E → Matrix β γ ℂ}
    (hA : CD A s) (hB : CD B s) : CD (fun y => A y * B y) s := fun i j => by
  simp only [mul_apply]
  exact ContDiffOn.sum fun k _ => (hA i k).mul (hB k j)

theorem cd_add {α β : Type} {A B : E → Matrix α β ℂ} (hA : CD A s) (hB : CD B s) :
    CD (fun y => A y + B y) s := fun i j => by simpa using (hA i j).add (hB i j)

theorem cd_one : CD (fun _ : E => (1 : Matrix ι ι ℂ)) s := fun i j => contDiffOn_const

theorem cd_diag {w : E → ι → ℂ} (hw : ∀ i, ContDiffOn ℝ ∞ (fun y => w y i) s) :
    CD (fun y => diagonal (w y)) s := fun i j => by
  by_cases h : i = j
  · subst h; simpa using hw i
  · simpa [diagonal_apply_ne _ h] using contDiffOn_const

theorem cd_conjT {α β : Type} {A : E → Matrix α β ℂ} (hA : CD A s) : CD (fun y => (A y)ᴴ) s :=
  fun i j => by
    simp only [conjTranspose_apply, Complex.star_def]
    exact Complex.conjCLE.contDiff.comp_contDiffOn (hA j i)

theorem cd_vecMulVec {a b : E → ι → ℂ} (ha : ∀ i, ContDiffOn ℝ ∞ (fun y => a y i) s)
    (hb : ∀ i, ContDiffOn ℝ ∞ (fun y => b y i) s) : CD (fun y => vecMulVec (a y) (b y)) s :=
  fun i j => by simpa [vecMulVec_apply] using (ha i).mul (hb j)

theorem cd_star {a : E → ι → ℂ} (ha : ∀ i, ContDiffOn ℝ ∞ (fun y => a y i) s) :
    ∀ i, ContDiffOn ℝ ∞ (fun y => star (a y) i) s := fun i => by
  simp only [Pi.star_apply, Complex.star_def]
  exact Complex.conjCLE.contDiff.comp_contDiffOn (ha i)

theorem cd_det {A : E → Matrix ι ι ℂ} (hA : CD A s) : ContDiffOn ℝ ∞ (fun y => (A y).det) s := by
  simp only [det_apply]
  refine ContDiffOn.sum fun σ _ => ?_
  have : ContDiffOn ℝ ∞ (fun y => ∏ i, A y (σ i) i) s := contDiffOn_prod fun i _ => hA _ _
  refine (contDiffOn_const (c := ((Equiv.Perm.sign σ : ℤ) : ℂ)).mul this).congr fun y _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]

theorem cd_inv {A : E → Matrix ι ι ℂ} (hA : CD A s) (hd : ∀ y ∈ s, (A y).det ≠ 0) :
    CD (fun y => (A y)⁻¹) s := fun i j => by
  have hadj : ContDiffOn ℝ ∞ (fun y => (A y).adjugate i j) s := by
    simp only [adjugate_apply]
    refine cd_det (fun a b => ?_)
    simp only [updateRow_apply]
    split_ifs
    · exact contDiffOn_const
    · exact hA a b
  refine (((cd_det hA).inv hd).mul hadj).congr fun y hy => ?_
  show ((A y)⁻¹) i j = ((A y).det)⁻¹ * (A y).adjugate i j
  rw [inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]

theorem cd_mulVec {α β : Type} [Fintype β] {A : E → Matrix α β ℂ} {v : E → β → ℂ}
    (hA : CD A s) (hv : ∀ j, ContDiffOn ℝ ∞ (fun y => v y j) s) :
    ∀ i, ContDiffOn ℝ ∞ (fun y => (A y *ᵥ v y) i) s := fun i => by
  simp only [mulVec, dotProduct]
  exact ContDiffOn.sum fun j _ => (hA i j).mul (hv j)

theorem cd_sq2 {α : Type} [Fintype α] {v : E → α → ℂ} (hv : ∀ j, ContDiffOn ℝ ∞ (fun y => v y j) s) :
    ContDiffOn ℝ ∞ (fun y => sq2 (v y)) s := by
  simp only [sq2]
  exact ContDiffOn.sum fun j _ => (contDiff_norm_sq ℝ).comp_contDiffOn (hv j)

end MatCD

namespace QLift

variable (𝔇 : CubeDatum)

/-- The étale gradient of any polynomial. -/
def gradP (P : MvPolynomial (Fin 𝔇.N) ℂ) (y : Fin 𝔇.N → ℂ) (m : Fin (𝔇.q + 1)) : ℂ :=
  MvPolynomial.eval y (MvPolynomial.pderiv (zi 𝔇 m) P) -
    ∑ j, MvPolynomial.eval y (MvPolynomial.pderiv (wi 𝔇 j) P) * Mz 𝔇 y j m

theorem polyD_liftv_gradP (P : MvPolynomial (Fin 𝔇.N) ℂ) (y : Fin 𝔇.N → ℂ)
    (v : Fin (𝔇.q + 1) → ℂ) : polyD P y (liftv 𝔇 y v) = ∑ m, gradP 𝔇 P y m * v m := by
  rw [polyD_liftv]
  simp only [gradP, mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul,
    Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => by ring

theorem gradP_U : gradP 𝔇 𝔇.U = grad 𝔇 := rfl

/-- The bounded face weights `c'_j`. -/
def cw (y : Fin 𝔇.N → ℂ) (j : Fin (𝔇.q + 1)) : ℂ :=
  wt 𝔇 y j * (((1 + ‖𝔇.z y j‖ ^ 2 : ℝ) : ℂ))⁻¹

/-- `ℓ_m = h⁻² Dh(lift e_m)`. -/
def ℓv (y : Fin 𝔇.N → ℂ) (m : Fin (𝔇.q + 1)) : ℂ :=
  (MvPolynomial.eval y 𝔇.h)⁻¹ ^ 2 * gradP 𝔇 𝔇.h y m

/-- `u = conj(c' ⊙ ∇U)`. -/
def uv (y : Fin 𝔇.N → ℂ) (j : Fin (𝔇.q + 1)) : ℂ := conj (cw 𝔇 y j * grad 𝔇 y j)

/-- `x = S⁻¹ u`. -/
def xv (y : Fin 𝔇.N → ℂ) : Fin (𝔇.q + 1) → ℂ := solx (cw 𝔇 y) (Mz 𝔇 y) (ℓv 𝔇 y) (uv 𝔇 y)

/-- `NQ = |dU|²_{Q*}`. -/
def NQy (y : Fin 𝔇.N → ℂ) : ℝ := NQ (cw 𝔇 y) (Mz 𝔇 y) (ℓv 𝔇 y) (uv 𝔇 y)

/-- The coefficient `b_j` with `ξ_{z_j} = z_j (z_j - 1) b_j`. -/
def bQ (j : Fin (𝔇.q + 1)) (y : Fin 𝔇.N → ℂ) : ℂ :=
  (((1 + ‖𝔇.z y j‖ ^ 2 : ℝ) : ℂ))⁻¹ * xv 𝔇 y j / (NQy 𝔇 y : ℂ)

/-- The `z`-part of the lift. -/
def vQ (y : Fin 𝔇.N → ℂ) (j : Fin (𝔇.q + 1)) : ℂ := cw 𝔇 y j * xv 𝔇 y j / (NQy 𝔇 y : ℂ)

/-- **The weighted least-norm lift.** -/
def ξQ (y : Fin 𝔇.N → ℂ) : Fin 𝔇.N → ℂ := liftv 𝔇 y (vQ 𝔇 y)

/-! ## Algebra -/

theorem vQ_eq_wx (y : Fin 𝔇.N → ℂ) :
    vQ 𝔇 y = (NQy 𝔇 y : ℂ)⁻¹ • wx (cw 𝔇 y) (xv 𝔇 y) := by
  ext j; simp [vQ, wx, div_eq_mul_inv, mul_comm]

theorem lift_one {y : Fin 𝔇.N → ℂ} (hN : NQy 𝔇 y ≠ 0) : polyD 𝔇.U y (ξQ 𝔇 y) = 1 := by
  rw [ξQ, polyD_liftv_gradP, gradP_U]
  have h := star_u_dot_solx (cw 𝔇 y) (Mz 𝔇 y) (ℓv 𝔇 y) (uv 𝔇 y)
  have e : ∑ m, grad 𝔇 y m * vQ 𝔇 y m =
      (star (uv 𝔇 y) ⬝ᵥ xv 𝔇 y) / (NQy 𝔇 y : ℂ) := by
    simp only [dotProduct, Finset.sum_div, vQ, uv, Pi.star_apply, Complex.star_def,
      Complex.conj_conj]
    exact Finset.sum_congr rfl fun m _ => by ring
  rw [e]
  change star (uv 𝔇 y) ⬝ᵥ xv 𝔇 y = (NQy 𝔇 y : ℂ) at h
  rw [h, div_self (Complex.ofReal_ne_zero.2 hN)]

theorem face_eq (y : Fin 𝔇.N → ℂ) (j : Fin (𝔇.q + 1)) :
    ξQ 𝔇 y (Fin.castAdd 𝔇.k j) = 𝔇.z y j * (𝔇.z y j - 1) * bQ 𝔇 j y := by
  simp only [ξQ, liftv, Fin.append_left, vQ, bQ, cw, wt]
  ring

theorem tangent {y : Fin 𝔇.N → ℂ} (hd : dJ 𝔇 y ≠ 0) (i : Fin 𝔇.k) :
    polyD (𝔇.eqs i) y (ξQ 𝔇 y) = 0 := polyD_eqs_liftv 𝔇 hd i _

/-! ## The growth bound -/

theorem norm_cw_le (y : Fin 𝔇.N → ℂ) (j : Fin (𝔇.q + 1)) : ‖cw 𝔇 y j‖ ≤ 3 / 2 := by
  set a := ‖𝔇.z y j‖
  have ha : 0 ≤ a := norm_nonneg _
  have hpos : (0 : ℝ) < 1 + a ^ 2 := by positivity
  have hw : ‖wt 𝔇 y j‖ ≤ a ^ 2 + a := by
    rw [wt, norm_mul]
    have := norm_sub_le (𝔇.z y j) 1
    rw [norm_one] at this
    nlinarith
  rw [cw, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos,
    ← div_eq_mul_inv, div_le_iff₀ hpos]
  nlinarith [sq_nonneg (a - 1)]

theorem norm_le_sqrt_sq2 {α : Type} [Fintype α] (v : α → ℂ) (i : α) {N : ℝ} (h : sq2 v ≤ N) :
    ‖v i‖ ≤ Real.sqrt N := by
  rw [← Real.sqrt_sq (norm_nonneg (v i))]
  exact Real.sqrt_le_sqrt ((norm_le_sq2 v i).trans h)

theorem norm_le_sqrt_of_sq {a N : ℝ} (ha : 0 ≤ a) (h : a ^ 2 ≤ N) : a ≤ Real.sqrt N := by
  rw [← Real.sqrt_sq ha]; exact Real.sqrt_le_sqrt h

/-- **Growth of the weighted lift.** -/
theorem growth_le {y : Fin 𝔇.N → ℂ} (hN : 0 < NQy 𝔇 y) :
    ‖ξQ 𝔇 y‖ + ‖(MvPolynomial.eval y 𝔇.h)⁻¹‖ ^ 2 * ‖polyD 𝔇.h y (ξQ 𝔇 y)‖ ≤
      3 / Real.sqrt (NQy 𝔇 y) := by
  set N := NQy 𝔇 y
  set x := xv 𝔇 y
  obtain ⟨b1, b2, b3⟩ := bounds (cw 𝔇 y) (Mz 𝔇 y) (ℓv 𝔇 y) (uv 𝔇 y)
  change sq2 x ≤ N at b1
  change sq2 (Mz 𝔇 y *ᵥ wx (cw 𝔇 y) x) ≤ N at b2
  change ‖ℓv 𝔇 y ⬝ᵥ wx (cw 𝔇 y) x‖ ^ 2 ≤ N at b3
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.2 hN
  have hNs : N = Real.sqrt N * Real.sqrt N := (Real.mul_self_sqrt hN.le).symm
  have hNc : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hN.ne'
  have hinv : ‖((N : ℂ))⁻¹‖ = N⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hN]
  have key : ∀ a : ℝ, 0 ≤ a → a ≤ Real.sqrt N → N⁻¹ * a ≤ 1 / Real.sqrt N := by
    intro a _ ha
    have hN' : N⁻¹ = (Real.sqrt N)⁻¹ * (Real.sqrt N)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hN.le]
    rw [hN', one_div]
    calc (Real.sqrt N)⁻¹ * (Real.sqrt N)⁻¹ * a ≤ (Real.sqrt N)⁻¹ * (Real.sqrt N)⁻¹ * Real.sqrt N :=
          mul_le_mul_of_nonneg_left ha (by positivity)
      _ = (Real.sqrt N)⁻¹ := by field_simp
  -- the vector part
  have hξ : ‖ξQ 𝔇 y‖ ≤ (3 / 2) / Real.sqrt N := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l => ?_
    refine Fin.addCases (fun j => ?_) (fun j => ?_) l
    · simp only [ξQ, liftv, Fin.append_left, vQ]
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hN]
      have h1 := norm_le_sqrt_sq2 x j b1
      have h2 := norm_cw_le 𝔇 y j
      have h3 : ‖cw 𝔇 y j‖ * ‖x j‖ ≤ 3 / 2 * Real.sqrt N :=
        mul_le_mul h2 h1 (norm_nonneg _) (by norm_num)
      have := key (2 / 3 * (‖cw 𝔇 y j‖ * ‖x j‖)) (by positivity) (by linarith)
      rw [div_eq_mul_inv, mul_comm]
      calc N⁻¹ * (‖cw 𝔇 y j‖ * ‖x j‖) = 3 / 2 * (N⁻¹ * (2 / 3 * (‖cw 𝔇 y j‖ * ‖x j‖))) := by ring
        _ ≤ 3 / 2 * (1 / Real.sqrt N) := by gcongr
        _ = 3 / 2 / Real.sqrt N := by ring
    · simp only [ξQ, liftv, Fin.append_right, Pi.neg_apply, norm_neg]
      rw [vQ_eq_wx, mulVec_smul, Pi.smul_apply, smul_eq_mul, norm_mul, hinv]
      have h1 := norm_le_sqrt_sq2 _ j b2
      have := key _ (norm_nonneg _) h1
      calc N⁻¹ * ‖(Mz 𝔇 y *ᵥ wx (cw 𝔇 y) x) j‖ ≤ 1 / Real.sqrt N := this
        _ ≤ 3 / 2 / Real.sqrt N := by gcongr; norm_num
  -- the `h` part
  have hh : ‖(MvPolynomial.eval y 𝔇.h)⁻¹‖ ^ 2 * ‖polyD 𝔇.h y (ξQ 𝔇 y)‖ ≤ 1 / Real.sqrt N := by
    have e : (MvPolynomial.eval y 𝔇.h)⁻¹ ^ 2 * polyD 𝔇.h y (ξQ 𝔇 y) =
        (N : ℂ)⁻¹ * (ℓv 𝔇 y ⬝ᵥ wx (cw 𝔇 y) x) := by
      rw [ξQ, polyD_liftv_gradP, vQ_eq_wx]
      simp only [dotProduct, ℓv, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by ring
    rw [← norm_pow, ← norm_mul, e, norm_mul, hinv]
    exact key _ (norm_nonneg _) (norm_le_sqrt_of_sq (norm_nonneg _) b3)
  calc _ ≤ (3 / 2) / Real.sqrt N + 1 / Real.sqrt N := add_le_add hξ hh
    _ ≤ 3 / Real.sqrt N := by rw [← add_div]; gcongr; norm_num

/-! ## Smoothness -/

open MatCD

/-- Where `h ≠ 0` and `det J_w ≠ 0`. -/
def O : Set (Fin 𝔇.N → ℂ) := {y | MvPolynomial.eval y 𝔇.h ≠ 0} ∩ Bd 𝔇

theorem isOpen_O : IsOpen (O 𝔇) :=
  (isOpen_ne_fun (hev 𝔇 _).continuous continuous_const).inter (isOpen_Bd 𝔇)

theorem O_sub_Bd : O 𝔇 ⊆ Bd 𝔇 := fun _ hy => hy.2

theorem contDiff_cw (j : Fin (𝔇.q + 1)) : ContDiff ℝ ∞ fun y => cw 𝔇 y j := by
  have hz : ContDiff ℝ ∞ fun y : Fin 𝔇.N → ℂ => 𝔇.z y j := contDiff_apply ℝ ℂ _
  have h1 : ContDiff ℝ ∞ fun y : Fin 𝔇.N → ℂ => (((1 + ‖𝔇.z y j‖ ^ 2 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.add ((contDiff_norm_sq ℝ).comp hz))
  exact (contDiff_wt 𝔇 j).mul (h1.inv fun y => Complex.ofReal_ne_zero.2 (by positivity))

theorem contDiffOn_gradP (P : MvPolynomial (Fin 𝔇.N) ℂ) (m : Fin (𝔇.q + 1)) :
    ContDiffOn ℝ ∞ (fun y => gradP 𝔇 P y m) (Bd 𝔇) := by
  simp only [gradP]
  exact (hev 𝔇 _).contDiffOn.sub
    (ContDiffOn.sum fun j _ => (hev 𝔇 _).contDiffOn.mul (contDiffOn_Mz 𝔇 j m))

theorem contDiffOn_ℓv (m : Fin (𝔇.q + 1)) : ContDiffOn ℝ ∞ (fun y => ℓv 𝔇 y m) (O 𝔇) := by
  simp only [ℓv]
  exact (((hev 𝔇 _).contDiffOn.inv fun y hy => hy.1).pow 2).mul
    ((contDiffOn_gradP 𝔇 _ m).mono (O_sub_Bd 𝔇))

theorem contDiffOn_uv (j : Fin (𝔇.q + 1)) : ContDiffOn ℝ ∞ (fun y => uv 𝔇 y j) (O 𝔇) := by
  simp only [uv]
  exact Complex.conjCLE.contDiff.comp_contDiffOn
    (((contDiff_cw 𝔇 j).contDiffOn.mul (contDiffOn_grad 𝔇 j)).mono (O_sub_Bd 𝔇))

theorem cd_Mz : CD (fun y => Mz 𝔇 y) (O 𝔇) := fun i j => (contDiffOn_Mz 𝔇 i j).mono (O_sub_Bd 𝔇)

theorem cd_Smat : CD (fun y => Smat (cw 𝔇 y) (Mz 𝔇 y) (ℓv 𝔇 y)) (O 𝔇) := by
  unfold Smat
  have hw : ∀ i, ContDiffOn ℝ ∞ (fun y => cw 𝔇 y i) (O 𝔇) := fun i => (contDiff_cw 𝔇 i).contDiffOn
  exact cd_add cd_one (cd_mul (cd_mul (cd_diag (cd_star hw))
    (cd_add (cd_mul (cd_conjT (cd_Mz 𝔇)) (cd_Mz 𝔇))
      (cd_vecMulVec (cd_star (contDiffOn_ℓv 𝔇)) (contDiffOn_ℓv 𝔇)))) (cd_diag hw))

theorem contDiffOn_xv (j : Fin (𝔇.q + 1)) : ContDiffOn ℝ ∞ (fun y => xv 𝔇 y j) (O 𝔇) :=
  cd_mulVec (cd_inv (cd_Smat 𝔇) fun y _ => det_S_ne _ _ _) (contDiffOn_uv 𝔇) j

theorem contDiffOn_wx (j : Fin (𝔇.q + 1)) :
    ContDiffOn ℝ ∞ (fun y => wx (cw 𝔇 y) (xv 𝔇 y) j) (O 𝔇) :=
  (contDiff_cw 𝔇 j).contDiffOn.mul (contDiffOn_xv 𝔇 j)

theorem contDiffOn_NQy : ContDiffOn ℝ ∞ (NQy 𝔇) (O 𝔇) := by
  have h1 := cd_sq2 (contDiffOn_xv 𝔇)
  have h2 := cd_sq2 (cd_mulVec (cd_Mz 𝔇) (contDiffOn_wx 𝔇))
  have h3 : ContDiffOn ℝ ∞ (fun y => ‖ℓv 𝔇 y ⬝ᵥ wx (cw 𝔇 y) (xv 𝔇 y)‖ ^ 2) (O 𝔇) := by
    simp only [dotProduct]
    exact (contDiff_norm_sq ℝ).comp_contDiffOn
      (ContDiffOn.sum fun j _ => (contDiffOn_ℓv 𝔇 j).mul (contDiffOn_wx 𝔇 j))
  exact (h1.add h2).add h3

/-- The open set of the lift. -/
def GQ : Set (Fin 𝔇.N → ℂ) := O 𝔇 ∩ NQy 𝔇 ⁻¹' Ioi 0

theorem isOpen_GQ : IsOpen (GQ 𝔇) :=
  (contDiffOn_NQy 𝔇).continuousOn.isOpen_inter_preimage (isOpen_O 𝔇) isOpen_Ioi

theorem GQ_sub_O : GQ 𝔇 ⊆ O 𝔇 := fun _ hy => hy.1

theorem contDiffOn_NQc : ContDiffOn ℝ ∞ (fun y => ((NQy 𝔇 y : ℂ))⁻¹) (GQ 𝔇) :=
  (Complex.ofRealCLM.contDiff.comp_contDiffOn ((contDiffOn_NQy 𝔇).mono (GQ_sub_O 𝔇))).inv
    fun y hy => Complex.ofReal_ne_zero.2 (ne_of_gt hy.2)

theorem contDiffOn_vQ (j : Fin (𝔇.q + 1)) : ContDiffOn ℝ ∞ (fun y => vQ 𝔇 y j) (GQ 𝔇) := by
  refine (((contDiffOn_wx 𝔇 j).mono (GQ_sub_O 𝔇)).mul (contDiffOn_NQc 𝔇)).congr fun y _ => ?_
  simp [vQ, wx, div_eq_mul_inv]

theorem contDiffOn_bQ (j : Fin (𝔇.q + 1)) : ContDiffOn ℝ ∞ (bQ 𝔇 j) (GQ 𝔇) := by
  have hz : ContDiff ℝ ∞ fun y : Fin 𝔇.N → ℂ => 𝔇.z y j := contDiff_apply ℝ ℂ _
  have hp : ∀ y : Fin 𝔇.N → ℂ, ((1 : ℝ) + ‖𝔇.z y j‖ ^ 2) ≠ 0 := fun y => by positivity
  have h1 : ContDiff ℝ ∞ fun y : Fin 𝔇.N → ℂ => (((1 + ‖𝔇.z y j‖ ^ 2 : ℝ) : ℂ))⁻¹ :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_const.add ((contDiff_norm_sq ℝ).comp hz))).inv
      fun y => Complex.ofReal_ne_zero.2 (hp y)
  refine ((h1.contDiffOn.mul ((contDiffOn_xv 𝔇 j).mono (GQ_sub_O 𝔇))).mul
    (contDiffOn_NQc 𝔇)).congr fun y _ => ?_
  simp [bQ, div_eq_mul_inv]

theorem contDiffOn_ξQ : ContDiffOn ℝ ∞ (ξQ 𝔇) (GQ 𝔇) := by
  refine contDiffOn_pi.2 fun l => ?_
  refine Fin.addCases (fun j => ?_) (fun j => ?_) l
  · simp only [ξQ, liftv, Fin.append_left]
    exact contDiffOn_vQ 𝔇 j
  · simp only [ξQ, liftv, Fin.append_right, Pi.neg_apply, mulVec, dotProduct]
    exact (ContDiffOn.sum fun m _ => ((contDiffOn_Mz 𝔇 j m).mono
      ((GQ_sub_O 𝔇).trans (O_sub_Bd 𝔇))).mul (contDiffOn_vQ 𝔇 m)).neg

end QLift

open QLift

/-- **Weighted Malgrange condition.** Off a finite set of values `s₀`, over `B̄(s₀, 3r)`, the
`Q*`-norm `√NQ` of `dU|_{T_y Y}` satisfies `√NQ · (1 + ‖y‖ + |h(y)|⁻¹) ≥ δ > 0`. -/
def WMalgrangeHyp (𝔇 : CubeDatum) : Prop :=
  ∃ E : Set ℂ, E.Finite ∧ ∀ s₀ ∉ E, ∃ r > 0, ∃ δ > 0, ∀ y ∈ 𝔇.Y,
    dist (MvPolynomial.eval y 𝔇.U) s₀ ≤ 3 * r →
      δ ≤ Real.sqrt (NQy 𝔇 y) * (1 + ‖y‖ + ‖(MvPolynomial.eval y 𝔇.h)⁻¹‖)

/-- **`CtrlLiftHyp` from the weighted Malgrange condition**, via the weighted least-norm lift. -/
theorem ctrlLiftHyp_of_wmalgrange {𝔇 : CubeDatum} (h : WMalgrangeHyp 𝔇) : CtrlLiftHyp 𝔇 := by
  obtain ⟨E, hE, hM⟩ := h
  refine ⟨E, hE, fun s₀ hs₀ => ?_⟩
  obtain ⟨r, hr, δ, hδ, hC⟩ := hM s₀ hs₀
  have hpos : ∀ y ∈ 𝔇.Y, dist (MvPolynomial.eval y 𝔇.U) s₀ ≤ 3 * r → 0 < NQy 𝔇 y := by
    intro y hy hd
    have h1 := hC y hy hd
    have h2 : 0 < Real.sqrt (NQy 𝔇 y) := by
      by_contra h0
      have : Real.sqrt (NQy 𝔇 y) = 0 := le_antisymm (not_lt.1 h0) (Real.sqrt_nonneg _)
      rw [this, zero_mul] at h1; linarith
    exact Real.sqrt_pos.1 h2
  exact ⟨r, hr, ⟨
    { G₀ := GQ 𝔇
      ξ := ξQ 𝔇
      b := bQ 𝔇
      C := 3 / δ
      isOpen := isOpen_GQ 𝔇
      smooth := contDiffOn_ξQ 𝔇
      cont_b := fun j => (contDiffOn_bQ 𝔇 j).continuousOn
      h_ne := fun y hy => hy.1.1
      cover := fun y hy hd => ⟨⟨hy.2, dJ_ne_of_mem_Y 𝔇 hy⟩, hpos y hy hd⟩
      tangent := fun y hy i => QLift.tangent 𝔇 hy.1.2 i
      lift := fun y hy => QLift.lift_one 𝔇 (ne_of_gt hy.2)
      face := fun y _ j => QLift.face_eq 𝔇 y j
      growth := fun y hy hd => by
        have hN := hpos y hy hd
        have hs := Real.sqrt_pos.2 hN
        refine (growth_le 𝔇 hN).trans ?_
        have h1 := hC y hy hd
        rw [div_le_iff₀ hs]
        calc (3 : ℝ) = 3 / δ * δ := by field_simp
          _ ≤ 3 / δ * (Real.sqrt (NQy 𝔇 y) * (1 + ‖y‖ + ‖(MvPolynomial.eval y 𝔇.h)⁻¹‖)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = _ := by ring }⟩⟩

/-- **`LocTrivHyp` from the weighted Malgrange condition.** -/
theorem locTrivHyp_of_wmalgrange {𝔇 : CubeDatum} (h : WMalgrangeHyp 𝔇) : LocTrivHyp 𝔇 :=
  locTrivHyp_of_ctrlLift (ctrlLiftHyp_of_wmalgrange h)

/-- **`∀ n, VarInclusion n` with the weighted Malgrange condition.** -/
theorem varInclusion_all_wmalgrange (hL : ∀ n, LiftHyp n) (hM : ∀ 𝔇 : CubeDatum, WMalgrangeHyp 𝔇)
    (hTube : ∀ 𝔇 : CubeDatum, TubeHypAt 𝔇)
    (hP : ∀ 𝔇 : CubeDatum, 𝔇.q = 1 → RayOne.PlaneRepHyp 𝔇)
    (hRF : ∀ 𝔇 : CubeDatum, 2 ≤ 𝔇.q → RayFibHyp 𝔇) : ∀ n, VarInclusion n :=
  varInclusion_all_ctrl hL (fun 𝔇 => ctrlLiftHyp_of_wmalgrange (hM 𝔇)) hTube hP hRF

/-! ## Non-vacuity: the line datum -/

instance : IsEmpty (Fin lineDatum.k) := inferInstanceAs (IsEmpty (Fin 0))

theorem line_sum_k (f : Fin lineDatum.k → ℂ) : ∑ j, f j = 0 := by
  simp [Finset.univ_eq_empty]

theorem line_NQy (y : Fin lineDatum.N → ℂ) :
    NQy lineDatum y = ‖cw lineDatum y 0‖ ^ 2 := by
  have hg : ∀ m, grad lineDatum y m = 1 := fun m => by
    simp only [grad, line_sum_k, sub_zero]
    have : m = 0 := Fin.fin_one_eq_zero m
    subst this
    show MvPolynomial.eval y (MvPolynomial.pderiv 0 (MvPolynomial.X 0)) = 1
    simp
  have hℓ : ℓv lineDatum y = 0 := by
    ext m
    simp only [ℓv, gradP, line_sum_k, sub_zero, Pi.zero_apply]
    have h1 : lineDatum.h = 1 := rfl
    rw [h1, Derivation.map_one_eq_zero, map_zero, mul_zero]
  have hM : Mz lineDatum y = 0 := by ext i; exact isEmptyElim i
  have hS : Smat (cw lineDatum y) (Mz lineDatum y) (ℓv lineDatum y) = 1 := by
    rw [hℓ, hM]
    simp [Smat]
  have hx : xv lineDatum y = uv lineDatum y := by
    simp only [xv, solx, hS, inv_one, one_mulVec]
  simp only [NQy, NQ]
  change sq2 (xv lineDatum y) + sq2 (Mz lineDatum y *ᵥ wx (cw lineDatum y) (xv lineDatum y)) +
    ‖ℓv lineDatum y ⬝ᵥ wx (cw lineDatum y) (xv lineDatum y)‖ ^ 2 = _
  rw [hx, hℓ]
  have h0 : sq2 (Mz lineDatum y *ᵥ wx (cw lineDatum y) (uv lineDatum y)) = 0 := by
    simp [sq2]
  rw [h0, zero_dotProduct, norm_zero]
  simp only [sq2, uv, hg, mul_one, Complex.norm_conj]
  have : ∀ f : Fin (lineDatum.q + 1) → ℝ, ∑ x, f x = f 0 := fun f => Fin.sum_univ_one f
  rw [this]; ring

/-- The weighted Malgrange condition holds for the line datum (with `E = {0, 1}`). -/
theorem wmalgrangeHyp_line : WMalgrangeHyp lineDatum := by
  refine ⟨{0, 1}, Set.toFinite _, fun s₀ hs₀ => ?_⟩
  have ha : 0 < ‖s₀‖ := norm_pos_iff.2 fun h => hs₀ (by simp [h])
  have hb : 0 < ‖s₀ - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h => hs₀ (by simp [h]))
  set r := min (min ‖s₀‖ ‖s₀ - 1‖) 1 / 6 with hr
  have hr0 : 0 < r := by positivity
  have hr1 : 6 * r ≤ ‖s₀‖ := by
    rw [hr]; have := min_le_left (min ‖s₀‖ ‖s₀ - 1‖) 1; have := min_le_left ‖s₀‖ ‖s₀ - 1‖; linarith
  have hr2 : 6 * r ≤ ‖s₀ - 1‖ := by
    rw [hr]; have := min_le_left (min ‖s₀‖ ‖s₀ - 1‖) 1; have := min_le_right ‖s₀‖ ‖s₀ - 1‖; linarith
  have hr3 : 6 * r ≤ 1 := by rw [hr]; have := min_le_right (min ‖s₀‖ ‖s₀ - 1‖) 1; linarith
  set D : ℝ := 1 + (‖s₀‖ + 1) ^ 2
  refine ⟨r, hr0, ‖s₀‖ * ‖s₀ - 1‖ / 4 / D, by positivity, fun y _ hd => ?_⟩
  rw [line_NQy, Real.sqrt_sq (norm_nonneg _)]
  have hU : MvPolynomial.eval y lineDatum.U = y 0 := MvPolynomial.eval_X _
  rw [hU, dist_eq_norm] at hd
  have hz : lineDatum.z y 0 = y 0 := rfl
  have h1 : ‖s₀‖ / 2 ≤ ‖y 0‖ := by
    have := norm_sub_norm_le s₀ (s₀ - y 0); rw [sub_sub_cancel] at this
    rw [norm_sub_rev] at hd; linarith
  have h2 : ‖s₀ - 1‖ / 2 ≤ ‖y 0 - 1‖ := by
    have := norm_sub_norm_le (s₀ - 1) (s₀ - y 0)
    rw [show s₀ - 1 - (s₀ - y 0) = y 0 - 1 by ring] at this
    rw [norm_sub_rev] at hd; linarith
  have h3 : ‖y 0‖ ≤ ‖s₀‖ + 1 := by
    have : ‖y 0‖ ≤ ‖s₀‖ + ‖y 0 - s₀‖ := by
      calc ‖y 0‖ = ‖s₀ + (y 0 - s₀)‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
    linarith
  have hD : 0 < 1 + ‖y 0‖ ^ 2 := by positivity
  have hcw : ‖s₀‖ * ‖s₀ - 1‖ / 4 / D ≤ ‖cw lineDatum y 0‖ := by
    rw [cw, wt, hz, norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hD]
    have hDle : 1 + ‖y 0‖ ^ 2 ≤ D := by
      have := norm_nonneg (y 0); nlinarith
    have hnum : ‖s₀‖ * ‖s₀ - 1‖ / 4 ≤ ‖y 0‖ * ‖y 0 - 1‖ := by
      have := mul_le_mul h1 h2 (by positivity) (norm_nonneg _); linarith
    calc ‖s₀‖ * ‖s₀ - 1‖ / 4 / D ≤ ‖y 0‖ * ‖y 0 - 1‖ / D :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ ‖y 0‖ * ‖y 0 - 1‖ / (1 + ‖y 0‖ ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) hD hDle
      _ = _ := by ring
  have hge : 1 ≤ 1 + ‖y‖ + ‖(MvPolynomial.eval y lineDatum.h)⁻¹‖ := by
    have := norm_nonneg y; have := norm_nonneg (MvPolynomial.eval y lineDatum.h)⁻¹; linarith
  calc ‖s₀‖ * ‖s₀ - 1‖ / 4 / D ≤ ‖cw lineDatum y 0‖ := hcw
    _ ≤ ‖cw lineDatum y 0‖ * (1 + ‖y‖ + ‖(MvPolynomial.eval y lineDatum.h)⁻¹‖) :=
      le_mul_of_one_le_right (norm_nonneg _) hge

end SemialgMoments.ArithVar.VarN
