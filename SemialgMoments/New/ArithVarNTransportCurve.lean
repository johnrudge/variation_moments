module

public import SemialgMoments.New.ArithVarNTransportPoint
public import SemialgMoments.New.ArithVarNLineTransport

/-!
# Fibre periods of curve data are algebraic

For a cube datum with `q = 0`:

* `point_algAt`: the coordinates of a fibre point `y(s) ∈ F_s` (real-differentiable in `s`) are
  algebraic over `ℚ̄[s]` (the square system `P_i(y) = 0`, `U(y) - s = 0` has non-zero Jacobian
  by `ker_curve`);
* `algAt_mvEval`: polynomials over `ℚ̄` in algebraic germs are algebraic;
* `fibPer_algAt`: every fibre period `fibPer Φ` is an algebraic germ: it is
  `Σ_j n_j b(y_j(s)) (z ∘ y_j)'(s)`.
-/

@[expose] public section
noncomputable section

open Filter Topology Polynomial Problem26 Set MeasureTheory

namespace SemialgMoments.ArithVar.VarN

open SemialgMoments.OneVar CubeDatum

theorem mev_pderiv_map_C {N : ℕ} (s : ℂ) (v : Fin N → ℂ) (Q₀ : MvPolynomial (Fin N) KZ.Qbar)
    (l : Fin N) :
    mev s v (MvPolynomial.pderiv l (MvPolynomial.map Polynomial.C Q₀)) =
      MvPolynomial.eval v (MvPolynomial.pderiv l (MvPolynomial.map (algebraMap KZ.Qbar ℂ) Q₀)) := by
  rw [MvPolynomial.pderiv_map, mev_map_C, MvPolynomial.pderiv_map]

theorem mev_sub {N : ℕ} (s : ℂ) (v : Fin N → ℂ) (a b : MvPolynomial (Fin N) KZ.Qbar[X]) :
    mev s v (a - b) = mev s v a - mev s v b := by
  simp [mev, MvPolynomial.eval₂_sub]

/-- **Fibre points are algebraic** (curve data). -/
theorem point_algAt (𝔇 : CubeDatum) (h𝔇 : 𝔇.Alg) (hq : 𝔇.q = 0) {s₀ : ℂ} {y : ℂ → Fin 𝔇.N → ℂ}
    (hd : ∀ᶠ s in 𝓝 s₀, DifferentiableAt ℝ y s)
    (hm : ∀ᶠ s in 𝓝 s₀, y s ∈ 𝔇.Y ∧ MvPolynomial.eval (y s) 𝔇.U = s) (l : Fin 𝔇.N) :
    AlgAt s₀ (fun s => y s l) := by
  classical
  choose E₀ hE₀ using fun i => exists_lift_mv (h𝔇.qbar_eqs i)
  obtain ⟨U₀, hU₀⟩ := exists_lift_mv h𝔇.qbar_U
  set P : Fin 𝔇.N → MvPolynomial (Fin 𝔇.N) KZ.Qbar[X] := fun i =>
    if h : (i : ℕ) < 𝔇.k then MvPolynomial.map Polynomial.C (E₀ ⟨i, h⟩)
    else MvPolynomial.map Polynomial.C U₀ - MvPolynomial.C Polynomial.X with hP
  have hPev : ∀ s, y s ∈ 𝔇.Y → MvPolynomial.eval (y s) 𝔇.U = s →
      ∀ i, mev s (fun l => y s l) (P i) = 0 := by
    intro s hY hU i
    simp only [hP]
    split_ifs with h
    · rw [mev_map_C, hE₀]
      exact hY.1 _
    · rw [mev_sub, mev_map_C, hU₀, mev_C_X, hU, sub_self]
  have hJ : (Matrix.of fun i l => mev s₀ (fun l => y s₀ l)
      (MvPolynomial.pderiv l (P i))).det ≠ 0 := by
    intro h0
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    obtain ⟨hY, -, hu, hu1⟩ := (point_hasDerivAt 𝔇 hq hd hm).self_of_nhds
    have hkN : 𝔇.k < 𝔇.N := by show 𝔇.k < 𝔇.q + 1 + 𝔇.k; omega
    apply hv0
    refine ker_curve 𝔇 hq hY hu hu1 (fun j => ?_) ?_
    · have := congrFun hv ⟨j, lt_trans j.2 hkN⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, hP,
        show ((⟨j, lt_trans j.2 hkN⟩ : Fin 𝔇.N) : ℕ) < 𝔇.k from j.2, dite_true] at this
      simp only [mev_pderiv_map_C, hE₀] at this
      exact this
    · have := congrFun hv ⟨𝔇.k, hkN⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, hP, lt_irrefl,
        dite_false, map_sub, MvPolynomial.pderiv_C] at this
      simp only [mev_sub, mev_pderiv_map_C, hU₀] at this
      simpa [mev, dlin] using this
  exact algAt_of_jacobian (fun l s => y s l) (point_analyticAt 𝔇 hq hd hm) P
    (fun i => hm.mono fun s hs => hPev s hs.1 hs.2 i) hJ l

/-- Polynomials with algebraic coefficients in algebraic germs are algebraic. -/
theorem algAt_mvEval {N : ℕ} {s₀ : ℂ} {y : ℂ → Fin N → ℂ} (hy : ∀ l, AlgAt s₀ (fun s => y s l))
    {Q : MvPolynomial (Fin N) ℂ} (hQ : ∀ d, Q.coeff d ∈ KZ.Qbar) :
    AlgAt s₀ (fun s => MvPolynomial.eval (y s) Q) := by
  simp only [MvPolynomial.eval_eq]
  refine AlgAt.fun_sum _ fun d _ => (algAt_const s₀ (hQ d)).fun_mul ?_
  exact AlgAt.fun_prod _ fun l _ => (hy l).fun_pow _

theorem setIntegral_cube_of_eq_zero {q : ℕ} (hq : q = 0) (f : (Fin q → ℝ) → ℂ) :
    ∫ x in cube q, f x = f 0 := by
  subst hq
  exact setIntegral_cube_zero f

theorem det_of_eq_zero {q : ℕ} (hq : q = 0) (M : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ) :
    M.det = M 0 0 := by
  subst hq
  exact Matrix.det_fin_one M

/-- **Fibre periods of curve data are algebraic.** -/
theorem fibPer_algAt (𝔇 : CubeDatum) (h𝔇 : 𝔇.Alg) (hq : 𝔇.q = 0) {s₀ : ℂ} (Φ : 𝔇.FibFam s₀) :
    AlgAt s₀ (𝔇.fibPer Φ) := by
  have hx0 : (0 : Fin 𝔇.q → ℝ) ∈ cube 𝔇.q := ⟨le_rfl, fun i => by exact absurd i.2 (by omega)⟩
  have key : ∀ j, AlgAt s₀ (fun s => ∫ x in cube 𝔇.q, 𝔇.fibDens (Φ.Ψ j) s x) := by
    intro j
    set y : ℂ → Fin 𝔇.N → ℂ := fun s => Φ.Ψ j s 0 with hy
    have hd : ∀ᶠ s in 𝓝 s₀, DifferentiableAt ℝ y s := by
      refine Eventually.of_forall fun s => ?_
      have h1 : ContDiff ℝ (⊤ : ℕ∞) fun s : ℂ => ((s, (0 : Fin 𝔇.q → ℝ)) : ℂ × (Fin 𝔇.q → ℝ)) :=
        contDiff_id.prodMk contDiff_const
      exact ((Φ.smooth j).comp h1).differentiable (by simp) s
    have hm : ∀ᶠ s in 𝓝 s₀, y s ∈ 𝔇.Y ∧ MvPolynomial.eval (y s) 𝔇.U = s := by
      filter_upwards [Φ.mem] with s hs
      exact hs j 0 hx0
    have hq0 : 𝔇.q = 0 := hq
    set i₀ : Fin 𝔇.N := Fin.castAdd 𝔇.k 0 with hi₀
    have hpt := point_hasDerivAt 𝔇 hq0 hd hm
    have hdens : ∀ᶠ s in 𝓝 s₀, (∫ x in cube 𝔇.q, 𝔇.fibDens (Φ.Ψ j) s x) =
        MvPolynomial.eval (y s) 𝔇.b * deriv (fun s' => y s' i₀) s := by
      filter_upwards [hpt] with s hs
      rw [setIntegral_cube_of_eq_zero hq]
      have hc : HasDerivAt (fun s' => y s' i₀) (fderiv ℝ y s 1 i₀) s :=
        (hasDerivAt_pi.1 hs.2.1) i₀
      have hf : fderiv ℝ (fun s' : ℂ => 𝔇.z (Φ.Ψ j s' 0) 0) s 1 = deriv (fun s' => y s' i₀) s := by
        have e : (fun s' : ℂ => 𝔇.z (Φ.Ψ j s' 0) 0) = fun s' => y s' i₀ := rfl
        rw [e, hc.deriv, (hc.hasFDerivAt.restrictScalars ℝ).fderiv]
        simp
      have hdet : ∀ M : Matrix (Fin (𝔇.q + 1)) (Fin (𝔇.q + 1)) ℂ, M.det = M 0 0 :=
        det_of_eq_zero hq
      rw [CubeDatum.fibDens, hdet]
      simp only [Matrix.of_apply, Fin.cases_zero]
      rw [hf]
    refine AlgAt.congr ?_ (nhdsWithin_le_nhds (EventuallyEq.symm hdens))
    have hcoord : ∀ l, AlgAt s₀ (fun s => y s l) := point_algAt 𝔇 h𝔇 hq0 hd hm
    refine (algAt_mvEval hcoord h𝔇.qbar_b).fun_mul ?_
    exact (hcoord i₀).deriv (point_analyticAt 𝔇 hq0 hd hm i₀)
  have e : 𝔇.fibPer Φ = fun s => ∑ j, (Φ.coef j : ℂ) * ∫ x in cube 𝔇.q, 𝔇.fibDens (Φ.Ψ j) s x :=
    rfl
  rw [e]
  refine AlgAt.fun_sum _ fun j _ => ?_
  have hc : ((Φ.coef j : ℤ) : ℂ) ∈ KZ.Qbar := by
    have := ratCast_mem_qbar (Φ.coef j : ℚ)
    simpa using this
  exact (algAt_const s₀ hc).fun_mul (key j)

end SemialgMoments.ArithVar.VarN
