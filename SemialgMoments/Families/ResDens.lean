module

public import SemialgMoments.Families.RayRep
public import SemialgMoments.Families.CritValues

/-!
# The residue density of an arbitrary map into a fibre

Milestone 4 towards `RayFibHyp`. The pull-back of the residue form `Res ω` on `F_s` along a map
`φ : ℝ^q → F_s` does not need a family in `s`: it is `ι_v ω` for any transversal `v` with
`dU(v) = 1`. We take, in the étale coordinates `z`, `v = conj(∇_z U) / |∇_z U|²`:

* `vres`, `resDens`: the transversal vector and the density
  `b(φ x) · det(v, ∂₁(z ∘ φ), …, ∂_q(z ∘ φ))`;
* `det_cases_eq`: the determinant does not depend on the transversal column;
* **`fibDens_eq_resDens`**: for a smooth family of maps into the fibres, `fibDens` (which uses
  `∂_{Re s} Ψ` as the transversal) equals `resDens` of the map at fixed `s`.
-/

@[expose] public section
noncomputable section

open Set Topology Filter Matrix

namespace SemialgMoments.ArithVar.VarN

open CubeDatum LerayCalc ExplLift ComplexConjugate

/-- **The determinant does not depend on the transversal column.** -/
theorem det_cases_eq {q : ℕ} (g : Fin (q + 1) → ℂ) (hg : g ≠ 0) (a b : Fin (q + 1) → ℂ)
    (C : Fin (q + 1) → Fin q → ℂ) (ha : ∑ i, g i * a i = 1) (hb : ∑ i, g i * b i = 1)
    (hC : ∀ j, ∑ i, g i * C i j = 0) :
    (Matrix.of fun i : Fin (q + 1) => Fin.cases (a i) (C i)).det =
      (Matrix.of fun i : Fin (q + 1) => Fin.cases (b i) (C i)).det := by
  set M : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ :=
    Matrix.of fun i : Fin (q + 1) => Fin.cases (a i - b i) (C i)
  have hM : M.det = 0 := by
    refine (Matrix.exists_vecMul_eq_zero_iff (M := M)).1 ⟨g, hg, ?_⟩
    funext c
    refine Fin.cases ?_ (fun j => ?_) c
    · simp only [vecMul, dotProduct, M, of_apply, Fin.cases_zero, Pi.zero_apply, mul_sub,
        Finset.sum_sub_distrib, ha, hb, sub_self]
    · simp only [vecMul, dotProduct, M, of_apply, Fin.cases_succ, Pi.zero_apply, hC j]
  have hu : ∀ w : Fin (q + 1) → ℂ, updateCol M 0 w = Matrix.of fun i => Fin.cases (w i) (C i) :=
    fun w => by
      ext i c
      refine Fin.cases ?_ (fun j => ?_) c
      · simp [updateCol_apply]
      · simp [updateCol_apply, M, Fin.succ_ne_zero]
  have hMM : updateCol M 0 (a - b) = M := by rw [hu]; rfl
  calc (Matrix.of fun i : Fin (q + 1) => Fin.cases (a i) (C i)).det
      = (updateCol M 0 (b + (a - b))).det := by rw [add_sub_cancel, hu]
    _ = (updateCol M 0 b).det + (updateCol M 0 (a - b)).det := det_updateCol_add _ _ _ _
    _ = _ := by rw [hMM, hM, add_zero, hu]

variable (𝔇 : CubeDatum)

/-- `|∇_z U|²`. -/
def gradSq (y : Fin 𝔇.N → ℂ) : ℝ := ∑ m, ‖grad 𝔇 y m‖ ^ 2

/-- The transversal `conj(∇_z U) / |∇_z U|²` in the `z` coordinates. -/
def vres (y : Fin 𝔇.N → ℂ) (m : Fin (𝔇.q + 1)) : ℂ := conj (grad 𝔇 y m) / (gradSq 𝔇 y : ℂ)

/-- **The residue density** of `φ : ℝ^q → F_s` at `x`. -/
def resDens (φ : Cub 𝔇.q 𝔇.N) (x : Fin 𝔇.q → ℝ) : ℂ :=
  MvPolynomial.eval (φ x) 𝔇.b *
    (Matrix.of fun i : Fin (𝔇.q + 1) => Fin.cases (vres 𝔇 (φ x) i)
      (fun j : Fin 𝔇.q => fderiv ℝ (fun x' => 𝔇.z (φ x') i) x (Pi.single j 1))).det

theorem grad_ne_zero_iff (y : Fin 𝔇.N → ℂ) : grad 𝔇 y ≠ 0 ↔ gradSq 𝔇 y ≠ 0 := by
  constructor
  · intro h h0
    apply h; funext m
    have hle : ‖grad 𝔇 y m‖ ^ 2 ≤ gradSq 𝔇 y :=
      Finset.single_le_sum (f := fun m => ‖grad 𝔇 y m‖ ^ 2) (fun _ _ => by positivity)
        (Finset.mem_univ m)
    rw [h0] at hle
    have : ‖grad 𝔇 y m‖ = 0 := by nlinarith [norm_nonneg (grad 𝔇 y m)]
    simpa using this
  · intro h h0; apply h; simp [gradSq, h0]

theorem sum_grad_vres {y : Fin 𝔇.N → ℂ} (h : gradSq 𝔇 y ≠ 0) :
    ∑ m, grad 𝔇 y m * vres 𝔇 y m = 1 := by
  have : ∀ m, grad 𝔇 y m * vres 𝔇 y m = ((‖grad 𝔇 y m‖ ^ 2 : ℝ) : ℂ) / (gradSq 𝔇 y : ℂ) :=
    fun m => by rw [vres, Complex.ofReal_pow, ← Complex.mul_conj']; ring
  simp only [this, ← Finset.sum_div]
  rw [← Complex.ofReal_sum, ← gradSq, div_self (Complex.ofReal_ne_zero.2 h)]

/-- Along a differentiable map which stays in `Y`, `dU = ∇_z U · dz`. -/
theorem polyD_U_of_mem_Y {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : E → Fin 𝔇.N → ℂ} {x : E} (hc : DifferentiableAt ℝ c x) (hY : ∀ᶠ x' in 𝓝 x, c x' ∈ 𝔇.Y)
    (v : E) : polyD 𝔇.U (c x) (fderiv ℝ c x v) =
      ∑ m, fderiv ℝ c x v (Fin.castAdd 𝔇.k m) * grad 𝔇 (c x) m := by
  have hd : dJ 𝔇 (c x) ≠ 0 := dJ_ne_of_mem_Y 𝔇 hY.self_of_nhds
  have ht : ∀ i, polyD (𝔇.eqs i) (c x) (fderiv ℝ c x v) = 0 := fun i => by
    rw [← fderiv_eval_comp (𝔇.eqs i) hc v]
    have h0 : (fun x' => MvPolynomial.eval (c x') (𝔇.eqs i)) =ᶠ[𝓝 x] fun _ => (0 : ℂ) :=
      hY.mono fun x' hx' => hx'.1 i
    rw [h0.fderiv_eq]; simp
  rw [tangent_eq_liftv 𝔇 hd ht, polyD_U_liftv]
  simp [liftv, Fin.append_left]

/-- **`fibDens` is the residue density of the map at fixed `s`.** -/
theorem fibDens_eq_resDens {Ψ : ℂ → Cub 𝔇.q 𝔇.N} {s : ℂ} {x : Fin 𝔇.q → ℝ}
    (hs : DifferentiableAt ℝ (fun s' => Ψ s' x) s) (hx : DifferentiableAt ℝ (Ψ s) x)
    (hms : ∀ᶠ s' in 𝓝 s, Ψ s' x ∈ 𝔇.F s') (hmx : ∀ᶠ x' in 𝓝 x, Ψ s x' ∈ 𝔇.F s)
    (hg : gradSq 𝔇 (Ψ s x) ≠ 0) : 𝔇.fibDens Ψ s x = resDens 𝔇 (Ψ s) x := by
  unfold fibDens resDens
  congr 1
  have hgne : grad 𝔇 (Ψ s x) ≠ 0 := (grad_ne_zero_iff 𝔇 _).2 hg
  refine det_cases_eq (grad 𝔇 (Ψ s x)) hgne _ _ _ ?_ (sum_grad_vres 𝔇 hg) fun j => ?_
  · -- `U (Ψ s' x) = s'`
    have h1 := polyD_U_of_mem_Y 𝔇 hs (hms.mono fun s' h => h.1) 1
    have hU : (fun s' => MvPolynomial.eval (Ψ s' x) 𝔇.U) =ᶠ[𝓝 s] fun s' => s' :=
      hms.mono fun s' h => h.2
    have key : polyD 𝔇.U (Ψ s x) (fderiv ℝ (fun s' => Ψ s' x) s 1) = 1 := by
      rw [← fderiv_eval_comp 𝔇.U hs 1, hU.fderiv_eq, fderiv_fun_id]; rfl
    rw [h1] at key
    have e : ∀ i, fderiv ℝ (fun s' => 𝔇.z (Ψ s' x) i) s 1 =
        fderiv ℝ (fun s' => Ψ s' x) s 1 (Fin.castAdd 𝔇.k i) := fun i => fderiv_coord hs _ 1
    simp_rw [e]
    exact (Finset.sum_congr rfl fun m _ => mul_comm _ _).trans key
  · have h1 := polyD_U_of_mem_Y 𝔇 hx (hmx.mono fun x' h => h.1) (Pi.single j 1)
    have hU : (fun x' => MvPolynomial.eval (Ψ s x') 𝔇.U) =ᶠ[𝓝 x] fun _ => s :=
      hmx.mono fun x' h => h.2
    have key : polyD 𝔇.U (Ψ s x) (fderiv ℝ (Ψ s) x (Pi.single j 1)) = 0 := by
      rw [← fderiv_eval_comp 𝔇.U hx, hU.fderiv_eq]; simp
    rw [h1] at key
    have e : ∀ i, fderiv ℝ (fun x' => 𝔇.z (Ψ s x') i) x (Pi.single j 1) =
        fderiv ℝ (Ψ s) x (Pi.single j 1) (Fin.castAdd 𝔇.k i) := fun i => fderiv_coord hx _ _
    simp_rw [e]
    exact (Finset.sum_congr rfl fun m _ => mul_comm _ _).trans key

end SemialgMoments.ArithVar.VarN
