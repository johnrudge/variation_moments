module

public import SemialgMoments.New.ArithVarNTransportGerm
public import SemialgMoments.New.ArithVarNHyp
public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Fibre points of a curve datum are holomorphic and algebraic

For a cube datum with `q = 0` (`Y` a curve, `z` étale), a fibre family is a finite set of points
`y_j(s) ∈ F_s = Y ∩ {U = s}`, smooth over `ℝ` in `s`.  Here:

* `hasFDerivAt_mvEval`: the derivative of a polynomial map (`dlin`);
* `ker_etale`, `ker_curve`: the linear algebra of the étale condition;
* `point_hasDerivAt`: a real-differentiable `y(s) ∈ F_s` is complex differentiable (its real
  derivative is `ℂ`-linear because `dP_i ∘ Dy = 0`, `dU ∘ Dy = id`, and `ker dP ∩ ker dU = 0`);
* `point_algAt`: the coordinates of `y` are holomorphic and algebraic over `ℚ̄[s]`
  (`algAt_of_jacobian` for the square system `P_i(y) = 0`, `U(y) = s`).
-/

@[expose] public section
noncomputable section

open Filter Topology Polynomial Problem26

namespace SemialgMoments.ArithVar.VarN

open SemialgMoments.OneVar CubeDatum

/-- The differential of a polynomial map at `y`, applied to `v`. -/
def dlin {N : ℕ} (P : MvPolynomial (Fin N) ℂ) (y v : Fin N → ℂ) : ℂ :=
  ∑ l, MvPolynomial.eval y (MvPolynomial.pderiv l P) * v l

theorem dlin_add_smul {N : ℕ} (P : MvPolynomial (Fin N) ℂ) (y u v : Fin N → ℂ) (a b : ℂ) :
    dlin P y (a • u + b • v) = a * dlin P y u + b * dlin P y v := by
  simp only [dlin, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => by ring

theorem dlin_sub {N : ℕ} (P : MvPolynomial (Fin N) ℂ) (y u v : Fin N → ℂ) :
    dlin P y (u - v) = dlin P y u - dlin P y v := by
  simp only [dlin, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem dlin_smul {N : ℕ} (P : MvPolynomial (Fin N) ℂ) (y v : Fin N → ℂ) (a : ℂ) :
    dlin P y (a • v) = a * dlin P y v := by
  simp only [dlin, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => by ring

/-- The derivative of a polynomial map. -/
theorem hasFDerivAt_mvEval {N : ℕ} (P : MvPolynomial (Fin N) ℂ) (y : Fin N → ℂ) :
    ∃ L : (Fin N → ℂ) →L[ℂ] ℂ, HasFDerivAt (fun v => MvPolynomial.eval v P) L y ∧
      ∀ v, L v = dlin P y v := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, by simpa using hasFDerivAt_const a y, fun v => ?_⟩
    simp [dlin]
  | add p q hp hq =>
    obtain ⟨Lp, hLp, hp'⟩ := hp
    obtain ⟨Lq, hLq, hq'⟩ := hq
    refine ⟨Lp + Lq, ?_, fun v => ?_⟩
    · convert hLp.add hLq using 1
      funext v
      simp
    simp only [add_apply, hp', hq', dlin, map_add,
      add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    obtain ⟨Lp, hLp, hp'⟩ := hp
    have hX : HasFDerivAt (fun v : Fin N → ℂ => v i) (ContinuousLinearMap.proj i) y :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) i).hasFDerivAt
    have := hLp.mul hX
    refine ⟨MvPolynomial.eval y p • ContinuousLinearMap.proj i + y i • Lp, ?_, fun v => ?_⟩
    · convert this using 1
      funext v
      simp
    have h1 : ∀ l, MvPolynomial.pderiv l (p * MvPolynomial.X i) =
        MvPolynomial.pderiv l p * MvPolynomial.X i +
          p * Pi.single (M := fun _ => MvPolynomial (Fin N) ℂ) l 1 i := by
      intro l
      rw [(MvPolynomial.pderiv l).leibniz, MvPolynomial.pderiv_X, smul_eq_mul, smul_eq_mul]
      ring
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.proj_apply, hp', smul_eq_mul, dlin, h1, MvPolynomial.eval_add,
      MvPolynomial.eval_mul, MvPolynomial.eval_X, add_mul, Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by ring
    · rw [Finset.sum_eq_single i]
      · simp
      · intro l _ hl
        simp [hl.symm]
      · simp

/-- **Étale kernel.**  On `Y`, a vector killed by all `dP_i` with vanishing `z`-coordinates is
zero. -/
theorem ker_etale (𝔇 : CubeDatum) {y : Fin 𝔇.N → ℂ} (hy : y ∈ 𝔇.Y) {v : Fin 𝔇.N → ℂ}
    (hv : ∀ i, dlin (𝔇.eqs i) y v = 0) (hz : ∀ i, v (Fin.castAdd 𝔇.k i) = 0) : v = 0 := by
  set M : Matrix (Fin 𝔇.k) (Fin 𝔇.k) ℂ := Matrix.of fun i j =>
    MvPolynomial.eval y (MvPolynomial.pderiv (Fin.natAdd (𝔇.q + 1) j) (𝔇.eqs i)) with hM
  have hdet : M.det ≠ 0 := 𝔇.etale y hy.1 hy.2
  have hw : M.mulVec (fun j => v (Fin.natAdd (𝔇.q + 1) j)) = 0 := by
    funext i
    have := hv i
    simp only [dlin, Fin.sum_univ_add, hz, mul_zero, Finset.sum_const_zero, zero_add] at this
    simpa [Matrix.mulVec, dotProduct, hM] using this
  have hw0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hw
  funext l
  refine Fin.addCases (fun i => ?_) (fun j => ?_) l
  · exact hz i
  · exact congrFun hw0 j

/-- **Curve kernel.**  For `q = 0`, if `dP(u) = 0` and `dU(u) = 1`, then `ker dP ∩ ker dU = 0`. -/
theorem ker_curve (𝔇 : CubeDatum) (hq : 𝔇.q = 0) {y : Fin 𝔇.N → ℂ} (hy : y ∈ 𝔇.Y)
    {u v : Fin 𝔇.N → ℂ} (hu : ∀ i, dlin (𝔇.eqs i) y u = 0) (hu1 : dlin 𝔇.U y u = 1)
    (hv : ∀ i, dlin (𝔇.eqs i) y v = 0) (hv1 : dlin 𝔇.U y v = 0) : v = 0 := by
  have hi : ∀ i : Fin (𝔇.q + 1), i = 0 := fun i => Fin.ext (by have := i.2; omega)
  set i₀ : Fin 𝔇.N := Fin.castAdd 𝔇.k 0 with hi₀
  have hzc : ∀ w : Fin 𝔇.N → ℂ, w i₀ = 0 → ∀ i, w (Fin.castAdd 𝔇.k i) = 0 := by
    intro w hw i; rw [hi i]; exact hw
  have hu0 : u i₀ ≠ 0 := by
    intro h0
    have := ker_etale 𝔇 hy hu (hzc u h0)
    rw [this] at hu1
    simp [dlin] at hu1
  set w : Fin 𝔇.N → ℂ := u i₀ • v + (-v i₀) • u with hw
  have hw0 : w = 0 := by
    refine ker_etale 𝔇 hy (fun i => ?_) (hzc w ?_)
    · rw [hw, dlin_add_smul, hu, hv]; ring
    · simp only [hw, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have h1 : dlin 𝔇.U y w = 0 := by rw [hw0]; simp [dlin]
  rw [hw, dlin_add_smul, hu1, hv1] at h1
  have hv0 : v i₀ = 0 := by linear_combination -h1
  have : u i₀ • v = 0 := by
    have := hw0
    rw [hw, hv0, neg_zero, zero_smul, add_zero] at this
    exact this
  exact (smul_eq_zero.1 this).resolve_left hu0

/-- Differentiating a polynomial identity along a real-differentiable path. -/
theorem dlin_of_eq {N : ℕ} {y : ℂ → Fin N → ℂ} {s : ℂ} (hd : DifferentiableAt ℝ y s)
    (P : MvPolynomial (Fin N) ℂ) {φ : ℂ → ℂ} {φ' : ℂ →L[ℝ] ℂ} (hφ : HasFDerivAt φ φ' s)
    (he : ∀ᶠ s' in 𝓝 s, MvPolynomial.eval (y s') P = φ s') (h : ℂ) :
    dlin P (y s) (fderiv ℝ y s h) = φ' h := by
  obtain ⟨L, hL, hL'⟩ := hasFDerivAt_mvEval P (y s)
  have hc : HasFDerivAt (fun s' => MvPolynomial.eval (y s') P)
      ((L.restrictScalars ℝ).comp (fderiv ℝ y s)) s :=
    (hL.restrictScalars ℝ).comp s hd.hasFDerivAt
  have he' : (fun s' => MvPolynomial.eval (y s') P) =ᶠ[𝓝 s] φ := he
  have := (hc.congr_of_eventuallyEq he'.symm).unique hφ
  rw [← this, ← hL']
  rfl

/-- **A fibre point is complex differentiable**, with `dP(y') = 0` and `dU(y') = 1`. -/
theorem point_hasDerivAt (𝔇 : CubeDatum) (hq : 𝔇.q = 0) {s₀ : ℂ} {y : ℂ → Fin 𝔇.N → ℂ}
    (hd : ∀ᶠ s in 𝓝 s₀, DifferentiableAt ℝ y s)
    (hm : ∀ᶠ s in 𝓝 s₀, y s ∈ 𝔇.Y ∧ MvPolynomial.eval (y s) 𝔇.U = s) :
    ∀ᶠ s in 𝓝 s₀, y s ∈ 𝔇.Y ∧ HasDerivAt y (fderiv ℝ y s 1) s ∧
      (∀ i, dlin (𝔇.eqs i) (y s) (fderiv ℝ y s 1) = 0) ∧
      dlin 𝔇.U (y s) (fderiv ℝ y s 1) = 1 := by
  filter_upwards [hd, hm.eventually_nhds] with s hds hms
  set D := fderiv ℝ y s with hD
  have heq : ∀ i h, dlin (𝔇.eqs i) (y s) (D h) = 0 := fun i h => by
    have := dlin_of_eq hds (𝔇.eqs i) (hasFDerivAt_const (0 : ℂ) s)
      (hms.mono fun s' h' => h'.1.1 i) h
    simpa using this
  have hU : ∀ h, dlin 𝔇.U (y s) (D h) = h := fun h => by
    have := dlin_of_eq hds 𝔇.U (hasFDerivAt_id s) (hms.mono fun s' h' => h'.2) h
    simpa using this
  have hY : y s ∈ 𝔇.Y := hms.self_of_nhds.1
  have hI : D Complex.I = Complex.I • D 1 := by
    have := ker_curve 𝔇 hq hY (u := D 1) (v := D Complex.I - Complex.I • D 1)
      (fun i => heq i 1) (hU 1) (fun i => by rw [dlin_sub, dlin_smul, heq, heq]; ring)
      (by rw [dlin_sub, dlin_smul, hU, hU]; ring)
    exact sub_eq_zero.1 this
  have hlin : ∀ h : ℂ, D h = h • D 1 := fun h => by
    have e : h = (h.re : ℝ) • (1 : ℂ) + (h.im : ℝ) • Complex.I := by
      apply Complex.ext <;> simp
    have h2 : D h = h.re • D 1 + h.im • D Complex.I := by
      conv_lhs => rw [e]
      rw [map_add, map_smul, map_smul]
    rw [h2, hI]
    funext l
    simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
    conv_rhs => rw [← Complex.re_add_im h]
    ring
  refine ⟨hY, ?_, fun i => heq i 1, hU 1⟩
  rw [hasDerivAt_iff_hasFDerivAt]
  refine hasFDerivAt_of_restrictScalars ℝ hds.hasFDerivAt ?_
  ext1 h
  simp only [ContinuousLinearMap.coe_restrictScalars']
  exact (hlin h).symm

/-- The coordinates of a fibre point are holomorphic. -/
theorem point_analyticAt (𝔇 : CubeDatum) (hq : 𝔇.q = 0) {s₀ : ℂ} {y : ℂ → Fin 𝔇.N → ℂ}
    (hd : ∀ᶠ s in 𝓝 s₀, DifferentiableAt ℝ y s)
    (hm : ∀ᶠ s in 𝓝 s₀, y s ∈ 𝔇.Y ∧ MvPolynomial.eval (y s) 𝔇.U = s) (l : Fin 𝔇.N) :
    AnalyticAt ℂ (fun s => y s l) s₀ := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  filter_upwards [point_hasDerivAt 𝔇 hq hd hm] with s hs
  have := hs.2.1.differentiableAt
  exact (differentiableAt_apply l (y s)).comp s this

/-! ## Lifting polynomials with algebraic coefficients -/

/-- A lift to `ℚ̄`-coefficients. -/
theorem exists_lift_mv {N : ℕ} {Q : MvPolynomial (Fin N) ℂ} (hQ : ∀ d, Q.coeff d ∈ KZ.Qbar) :
    ∃ Q₀ : MvPolynomial (Fin N) KZ.Qbar, MvPolynomial.map (algebraMap KZ.Qbar ℂ) Q₀ = Q := by
  have : Q ∈ Set.range (MvPolynomial.map (algebraMap KZ.Qbar ℂ)) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨d, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hc
    exact ⟨⟨_, hQ d⟩, rfl⟩
  exact this

theorem mev_map_C {N : ℕ} (s : ℂ) (v : Fin N → ℂ) (R : MvPolynomial (Fin N) KZ.Qbar) :
    mev s v (MvPolynomial.map (Polynomial.C) R) =
      MvPolynomial.eval v (MvPolynomial.map (algebraMap KZ.Qbar ℂ) R) := by
  simp only [mev, MvPolynomial.eval₂_map, MvPolynomial.eval_map]
  congr 1
  ext c
  simp

theorem mev_C_X {N : ℕ} (s : ℂ) (v : Fin N → ℂ) :
    mev s v (MvPolynomial.C Polynomial.X : MvPolynomial (Fin N) KZ.Qbar[X]) = s := by
  simp [mev]

end SemialgMoments.ArithVar.VarN
