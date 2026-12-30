module

public import SemialgMoments.Families.FibStokesAlg

/-!
# The residue form on the fibre is closed

The smooth `q`-form `α_y = b(y) · ι_{v(y)}(dz₀ ∧ ⋯ ∧ dz_q)` on `{dJ ≠ 0, ∇_z U ≠ 0}`, with
`v = conj(∇_z U)/|∇_z U|²`, restricts to the residue form on each fibre `F_s`. Its pull-back
along any map into `F_s` has density `resDens`.

**`extDeriv_α_eq_zero`**: `dα` vanishes on tangent vectors of `F_s` at points of `Y`.

Proof. `dα(w) = Σ_i (-1)^i det(dh(w_i) | dz(w_{≠ i}))` with `h = b v`. The columns `dz(w_j)` lie in
`∇U^⊥`, so `det(dh(w_i) | ·) = (∇U · dh(w_i)) det(v | ·)` (`det_cases_scale`). Differentiating
`∇U · h = b` gives `∇U · dh = db - Σ_m h_m d(∇_m U)`, a complex-linear functional. On `T Y` it
factors through `dz` (`tangent_factor`), and `sum_alt_det_eq_zero` applies.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Matrix ComplexConjugate
open scoped ContDiff

namespace SemialgMoments.ArithVar.VarN

namespace FibStokes

open CubeDatum LerayCalc ExplLift

variable (𝔇 : CubeDatum)

/-- The embedding of the `z`-coordinates. -/
def ιz : (Fin (𝔇.q + 1) → ℂ) →L[ℝ] (Fin 𝔇.N → ℂ) :=
  LinearMap.toContinuousLinearMap (LinearMap.pi fun l : Fin 𝔇.N =>
    if h : (l : ℕ) < 𝔇.q + 1 then (LinearMap.proj (⟨l, h⟩ : Fin (𝔇.q + 1)) :
      (Fin (𝔇.q + 1) → ℂ) →ₗ[ℝ] ℂ) else 0)

theorem ιz_castAdd (v : Fin (𝔇.q + 1) → ℂ) (m : Fin (𝔇.q + 1)) :
    ιz 𝔇 v (Fin.castAdd 𝔇.k m) = v m := by
  simp [ιz, Fin.val_castAdd, Nat.le_of_lt_succ m.2]

/-- The coefficient vector `h = b · v`. -/
def hvec (y : Fin 𝔇.N → ℂ) : Fin (𝔇.q + 1) → ℂ := fun m => MvPolynomial.eval y 𝔇.b * vres 𝔇 y m

/-- The form `α_y = ι_{h(y)} (dz₀ ∧ ⋯ ∧ dz_q)`. -/
def α (y : Fin 𝔇.N → ℂ) : (Fin 𝔇.N → ℂ) [⋀^Fin 𝔇.q]→L[ℝ] ℂ :=
  (LerayStokes.Ω₀ 𝔇).curryLeft (ιz 𝔇 (hvec 𝔇 y))

theorem curry_apply (v : Fin (𝔇.q + 1) → ℂ) (u : Fin 𝔇.q → Fin 𝔇.N → ℂ) :
    (LerayStokes.Ω₀ 𝔇).curryLeft (ιz 𝔇 v) u =
      (Matrix.of fun k : Fin (𝔇.q + 1) => Fin.cases (v k) (fun j => u j (Fin.castAdd 𝔇.k k))).det := by
  rw [ContinuousAlternatingMap.curryLeft_apply_apply, LerayStokes.Ω₀_apply]
  congr 1
  ext k j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [ιz_castAdd]
  · simp

theorem α_apply (y : Fin 𝔇.N → ℂ) (u : Fin 𝔇.q → Fin 𝔇.N → ℂ) :
    α 𝔇 y u = (Matrix.of fun k : Fin (𝔇.q + 1) =>
      Fin.cases (hvec 𝔇 y k) (fun j => u j (Fin.castAdd 𝔇.k k))).det :=
  curry_apply 𝔇 _ u

/-- The open set where everything is defined. -/
def G : Set (Fin 𝔇.N → ℂ) := {y | dJ 𝔇 y ≠ 0 ∧ gradSq 𝔇 y ≠ 0}

theorem continuousOn_gradSq : ContinuousOn (gradSq 𝔇) (Bd 𝔇) := by
  unfold gradSq
  exact continuousOn_finsetSum _ fun m _ => ((contDiffOn_grad 𝔇 m).continuousOn.norm).pow 2

theorem isOpen_G : IsOpen (G 𝔇) := by
  have : G 𝔇 = Bd 𝔇 ∩ gradSq 𝔇 ⁻¹' {0}ᶜ := by ext y; rfl
  rw [this]
  exact (continuousOn_gradSq 𝔇).isOpen_inter_preimage (isOpen_Bd 𝔇) isOpen_compl_singleton

theorem G_sub_Bd : G 𝔇 ⊆ Bd 𝔇 := fun _ hy => hy.1

theorem contDiffOn_vres (m : Fin (𝔇.q + 1)) : ContDiffOn ℝ ∞ (fun y => vres 𝔇 y m) (G 𝔇) := by
  have hg := (contDiffOn_grad 𝔇 m).mono (G_sub_Bd 𝔇)
  have hgs : ContDiffOn ℝ ∞ (fun y => gradSq 𝔇 y) (G 𝔇) := by
    show ContDiffOn ℝ ∞ (fun y => ∑ m', ‖grad 𝔇 y m'‖ ^ 2) (G 𝔇)
    exact ContDiffOn.sum fun m' _ =>
      (contDiff_norm_sq ℝ).comp_contDiffOn ((contDiffOn_grad 𝔇 m').mono (G_sub_Bd 𝔇))
  have hinv : ContDiffOn ℝ ∞ (fun y => (((gradSq 𝔇 y)⁻¹ : ℝ) : ℂ)) (G 𝔇) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (hgs.inv fun y hy => hy.2)
  have e : (fun y => vres 𝔇 y m) = fun y => conj (grad 𝔇 y m) * (((gradSq 𝔇 y)⁻¹ : ℝ) : ℂ) := by
    funext y; rw [vres, div_eq_mul_inv, Complex.ofReal_inv]
  rw [e]
  exact (Complex.conjCLE.contDiff.comp_contDiffOn hg).mul hinv

theorem contDiffOn_hvec : ContDiffOn ℝ ∞ (hvec 𝔇) (G 𝔇) := by
  refine contDiffOn_pi.2 fun m => ?_
  exact (hev 𝔇 _).contDiffOn.mul (contDiffOn_vres 𝔇 m)

theorem contDiffOn_α : ContDiffOn ℝ ∞ (α 𝔇) (G 𝔇) :=
  ((LerayStokes.Ω₀ 𝔇).curryLeft.comp (ιz 𝔇)).contDiff.comp_contDiffOn (contDiffOn_hvec 𝔇)

theorem differentiableAt_α {y : Fin 𝔇.N → ℂ} (hy : y ∈ G 𝔇) : DifferentiableAt ℝ (α 𝔇) y :=
  ((contDiffOn_α 𝔇).contDiffAt ((isOpen_G 𝔇).mem_nhds hy)).differentiableAt (by simp)

theorem differentiableAt_hvec {y : Fin 𝔇.N → ℂ} (hy : y ∈ G 𝔇) :
    DifferentiableAt ℝ (hvec 𝔇) y :=
  ((contDiffOn_hvec 𝔇).contDiffAt ((isOpen_G 𝔇).mem_nhds hy)).differentiableAt (by simp)

/-- `∇_m U` is complex differentiable where `dJ ≠ 0`. -/
theorem differentiableAt_grad {y : Fin 𝔇.N → ℂ} (hd : dJ 𝔇 y ≠ 0) (m : Fin (𝔇.q + 1)) :
    DifferentiableAt ℂ (fun y => grad 𝔇 y m) y := by
  have hP : ∀ P : MvPolynomial (Fin 𝔇.N) ℂ, DifferentiableAt ℂ (fun y => MvPolynomial.eval y P) y :=
    fun P => (hasFDerivAt_eval P y).differentiableAt
  simp only [grad, Mz, Matrix.of_apply]
  exact (hP _).sub (DifferentiableAt.fun_sum fun j _ => (hP _).mul (((hP _).inv hd).mul (hP _)))

theorem sum_grad_hvec {y : Fin 𝔇.N → ℂ} (hy : y ∈ G 𝔇) :
    ∑ m, grad 𝔇 y m * hvec 𝔇 y m = MvPolynomial.eval y 𝔇.b := by
  have := sum_grad_vres 𝔇 hy.2
  simp only [hvec]
  rw [show ∑ m, grad 𝔇 y m * (MvPolynomial.eval y 𝔇.b * vres 𝔇 y m) =
    MvPolynomial.eval y 𝔇.b * ∑ m, grad 𝔇 y m * vres 𝔇 y m by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by ring, this, mul_one]

/-- **`∇U · dh` is complex linear**: it is `db - Σ_m h_m d(∇_m U)`. -/
theorem grad_dot_dhvec {y : Fin 𝔇.N → ℂ} (hy : y ∈ G 𝔇) :
    ∃ L : (Fin 𝔇.N → ℂ) →L[ℂ] ℂ, ∀ w, ∑ m, grad 𝔇 y m * fderiv ℝ (hvec 𝔇) y w m = L w := by
  choose Gm hGm using fun m => (⟨_, (differentiableAt_grad 𝔇 hy.1 m).hasFDerivAt⟩ :
    ∃ G : (Fin 𝔇.N → ℂ) →L[ℂ] ℂ, HasFDerivAt (fun y => grad 𝔇 y m) G y)
  refine ⟨polyD 𝔇.b y - ∑ m, hvec 𝔇 y m • Gm m, fun w => ?_⟩
  have hh := (differentiableAt_hvec 𝔇 hy).hasFDerivAt
  have hhm : ∀ m, HasFDerivAt (fun y => hvec 𝔇 y m)
      ((ContinuousLinearMap.proj m).comp (fderiv ℝ (hvec 𝔇) y)) y := fun m =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (𝔇.q + 1) => ℂ) m).hasFDerivAt.comp y hh
  have hL : HasFDerivAt (fun y => ∑ m, grad 𝔇 y m * hvec 𝔇 y m)
      (∑ m, (grad 𝔇 y m • (ContinuousLinearMap.proj m).comp (fderiv ℝ (hvec 𝔇) y) +
        hvec 𝔇 y m • ((Gm m).restrictScalars ℝ))) y :=
    HasFDerivAt.fun_sum fun m _ => ((hGm m).restrictScalars ℝ).mul (hhm m)
  have hR : HasFDerivAt (fun y => ∑ m, grad 𝔇 y m * hvec 𝔇 y m)
      ((polyD 𝔇.b y).restrictScalars ℝ) y := by
    refine ((hasFDerivAt_eval 𝔇.b y).restrictScalars ℝ).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_G 𝔇).mem_nhds hy] with y' hy' using sum_grad_hvec 𝔇 hy'
  have := congrArg (fun L => L w) (hL.unique hR)
  simp only [FunLike.coe_sum, Finset.sum_apply, _root_.add_apply,
    _root_.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, ContinuousLinearMap.coe_restrictScalars', Finset.sum_add_distrib] at this
  simp only [_root_.sub_apply, FunLike.coe_sum, Finset.sum_apply,
    _root_.smul_apply, smul_eq_mul, ← this]
  ring

/-- **`dα = 0` on tangent vectors of the fibre.** -/
theorem extDeriv_α_eq_zero {y : Fin 𝔇.N → ℂ} (hY : y ∈ 𝔇.Y) (hy : y ∈ G 𝔇)
    (w : Fin (𝔇.q + 1) → Fin 𝔇.N → ℂ) (hwY : ∀ j i, polyD (𝔇.eqs i) y (w j) = 0)
    (hwU : ∀ j, polyD 𝔇.U y (w j) = 0) : extDeriv (α 𝔇) y w = 0 := by
  obtain ⟨L, hL⟩ := grad_dot_dhvec 𝔇 hy
  set lam : Fin 𝔇.N → ℂ := fun l => L (fun j => if l = j then 1 else 0)
  obtain ⟨a, ha⟩ := tangent_factor 𝔇 hY lam
  have hLw : ∀ v : Fin 𝔇.N → ℂ, L v = ∑ l, lam l * v l := fun v => by
    have := LinearMap.pi_apply_eq_sum_univ (L : (Fin 𝔇.N → ℂ) →ₗ[ℂ] ℂ) v
    simp only [ContinuousLinearMap.coe_coe, smul_eq_mul] at this
    rw [this]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  have hgz : ∀ j, ∑ k, grad 𝔇 y k * w j (Fin.castAdd 𝔇.k k) = 0 := fun j => by
    have h1 := hwU j
    rw [tangent_eq_liftv 𝔇 hy.1 (hwY j), polyD_U_liftv] at h1
    rw [tangent_eq_liftv 𝔇 hy.1 (hwY j)]
    simpa [liftv, Fin.append_left, mul_comm] using h1
  have hterm : ∀ i : Fin (𝔇.q + 1), fderiv ℝ (fun y' => α 𝔇 y' (Fin.removeNth i w)) y (w i) =
      (Matrix.of fun k : Fin (𝔇.q + 1) => Fin.cases (fderiv ℝ (hvec 𝔇) y (w i) k)
        (fun j => Fin.removeNth i w j (Fin.castAdd 𝔇.k k))).det := by
    intro i
    set Λ : (Fin (𝔇.q + 1) → ℂ) →L[ℝ] ℂ :=
      (ContinuousAlternatingMap.apply ℝ (Fin 𝔇.N → ℂ) ℂ (Fin.removeNth i w)).comp
        ((LerayStokes.Ω₀ 𝔇).curryLeft.comp (ιz 𝔇))
    have e : (fun y' => α 𝔇 y' (Fin.removeNth i w)) = Λ ∘ hvec 𝔇 := rfl
    rw [e, fderiv_comp y Λ.differentiableAt (differentiableAt_hvec 𝔇 hy), Λ.fderiv]
    exact curry_apply 𝔇 _ _
  rw [extDeriv_apply (differentiableAt_α 𝔇 hy)]
  simp_rw [hterm]
  have hg0 : grad 𝔇 y ≠ 0 := (grad_ne_zero_iff 𝔇 y).2 hy.2
  have hscale : ∀ i : Fin (𝔇.q + 1), (Matrix.of fun k : Fin (𝔇.q + 1) =>
      Fin.cases (fderiv ℝ (hvec 𝔇) y (w i) k) (fun j => Fin.removeNth i w j (Fin.castAdd 𝔇.k k))).det
      = (∑ k, a k * w i (Fin.castAdd 𝔇.k k)) * (Matrix.of fun k : Fin (𝔇.q + 1) =>
        Fin.cases (vres 𝔇 y k) (fun j => w (i.succAbove j) (Fin.castAdd 𝔇.k k))).det := by
    intro i
    rw [det_cases_scale (grad 𝔇 y) hg0 _ (vres 𝔇 y) _ (sum_grad_vres 𝔇 hy.2)
      (fun j => by simpa [Fin.removeNth] using hgz (i.succAbove j)), hL, hLw, ha _ (hwY i)]
    rfl
  simp_rw [hscale, zsmul_eq_mul]
  have := sum_alt_det_eq_zero (grad 𝔇 y) a (vres 𝔇 y) (fun j => ∑ k, a k * w j (Fin.castAdd 𝔇.k k))
    (fun j k => w j (Fin.castAdd 𝔇.k k)) (sum_grad_vres 𝔇 hy.2) hgz (fun j => rfl)
  rw [← this]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  ring

end FibStokes

end SemialgMoments.ArithVar.VarN
