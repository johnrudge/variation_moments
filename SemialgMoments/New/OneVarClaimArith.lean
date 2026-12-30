module

public import SemialgMoments.New.OneVarClaimAbs
public import SemialgMoments.New.BranchClaimVar
public import SemialgMoments.New.CurveContour

/-!
# The arithmetic step for algebraic acquired terms (Hankel congruence, `π ∉ ℚ̄`)

Steps 4–5 of `notes/var_proof.md` §3, for a power series `Y = Σ M_m t^m` with algebraic
coefficients whose branches are `Y + 2πi Σ_i n_i A_i`, the `A_i` being finitely many germs
permuted by the loops.

* `exists_rational_app` — **the Hankel step.**  Let `D` be an operator over `ℚ̄[t]` and `a` a
  function such that `D(Y + 2πi a)` is, near the base point `t₀ > 0`, a rational function `A/B`
  without poles on `(0, t₀]`.  If the Laurent coefficients at `0` of `D a` (continued along the
  ray) are algebraic, then `D Y` is a rational function.  Proof: the Taylor coefficients of
  `t^K D Y` are algebraic and congruent modulo `πℚ̄` to those of `A/B₁`
  (`HankelCongr.eventualLinRec_of_congr`, which uses `1/π ∉ 𝒫`).
* `appGerm_branch_eq` — if `D Y` is rational, every branch `h` of `Y` has `D h = D Y`.
* `diffSpace_le_of_hyps` — **rigidity.**  For `Z = Y + 2πi Σ_i q_i A_i`, `q_i ∈ ℚ`: given an
  operator over `ℚ̄[t]` whose kernel on `span {A_i}` is the span `U` of the branch differences
  of `Z`, the regularity statement (a loop-invariant `D Z` is rational without poles on
  `(0, t₀]`) and the algebraicity of the Laurent coefficients of `D Σ q_i A_i`, the branch
  differences of `Y` lie in `U`.
-/

@[expose] public section
noncomputable section

open Filter Topology unitInterval Problem26

namespace SemialgMoments.OneVar

open Monodromy Submodule BranchSpace BranchArith BranchClaim RatRec HankelCongr

section Hankel

variable {M : ℕ → ℂ} {r : ℝ} {t₀ : ℝ}

theorem twoPiI_ne_zero : twoPiI ≠ 0 := by
  simp [twoPiI, Real.pi_ne_zero]

/-- **The Hankel step.**  See the file header. -/
theorem exists_rational_app (hr : 0 < r)
    (hs : ∀ t : ℂ, ‖t‖ < r → Summable fun m => M m * t ^ m)
    (hM : ∀ m, M m ∈ KZ.Qbar) (ht₀ : 0 < t₀) (htr : t₀ < r) (D : DiffOp) (hD : D.IsAlg)
    (aF : ℂ → ℂ) (A B : Polynomial ℂ)
    (hB : ∀ t : ℝ, 0 < t → t ≤ t₀ → B.eval (t : ℂ) ≠ 0)
    (hAB : ∀ᶠ z in 𝓝 (t₀ : ℂ),
      B.eval z * (D.app (seriesSum M) z + twoPiI * D.app aF z) = A.eval z)
    (hQ : ∀ (H : ℂ → ℂ) (K : ℕ) (g : ℂ → ℂ),
      RayExt t₀ ((D.app aF : ℂ → ℂ) : GermAt (t₀ : ℂ)) H → AnalyticAt ℂ g 0 →
      (∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), g (t : ℂ) = (t : ℂ) ^ K * H (t : ℂ)) →
      ∀ m, taylorCoeff g m ∈ KZ.Qbar) :
    ∃ P Q : Polynomial ℂ, Q ≠ 0 ∧
      ∀ᶠ z in 𝓝 (t₀ : ℂ), Q.eval z * D.app (seriesSum M) z = P.eval z := by
  have hnorm : ‖(t₀ : ℂ)‖ < r := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht₀]; exact htr
  have hYan : AnalyticOnNhd ℂ (seriesSum M) (Metric.ball 0 r) := analyticOnNhd_seriesSum hr hs
  set f : ℂ → ℂ := D.app (seriesSum M) with hf
  have hfan : AnalyticOnNhd ℂ f (Metric.ball 0 r) := fun z hz => D.analyticAt_app (hYan z hz)
  have hreal : ∀ t : ℝ, 0 < t → t ≤ t₀ → (t : ℂ) ∈ Metric.ball (0 : ℂ) r := fun t ht ht' => by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]; linarith
  have hf0 : AnalyticAt ℂ f 0 := hfan 0 (Metric.mem_ball_self hr)
  have hB0 : B ≠ 0 := fun h => hB t₀ ht₀ le_rfl (by simp [h])
  have h2pi := twoPiI_ne_zero
  obtain ⟨B₁, hBeq, hnd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd B hB0 0
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = B.rootMultiplicity 0 := ⟨_, rfl⟩
  rw [← hK] at hBeq
  have hB₁ : B₁.eval 0 ≠ 0 := fun h0 => hnd (Polynomial.dvd_iff_isRoot.2 h0)
  have hev : ∀ z : ℂ, B.eval z = z ^ K * B₁.eval z := fun z => by
    rw [hBeq]
    simp
  -- the continuation of `D a` along the ray
  set H : ℂ → ℂ := fun z => (A.eval z / B.eval z - f z) / twoPiI with hH
  have hHray : RayExt t₀ ((D.app aF : ℂ → ℂ) : GermAt (t₀ : ℂ)) H := by
    refine ⟨fun t ht ht' => ?_, Germ.coe_eq.2 ?_⟩
    · exact (((DiffOp.analyticAt_eval A _).div (DiffOp.analyticAt_eval B _) (hB t ht ht')).sub
        (hfan _ (hreal t ht ht'))).div analyticAt_const h2pi
    · have hBne : ∀ᶠ z in 𝓝 (t₀ : ℂ), B.eval z ≠ 0 :=
        B.continuous.continuousAt.eventually_ne (hB t₀ ht₀ le_rfl)
      filter_upwards [hAB, hBne] with z hz hz'
      simp only [hH]
      rw [← hz]
      field_simp
      ring
  set g : ℂ → ℂ := fun z => (A.eval z / B₁.eval z - z ^ K * f z) / twoPiI with hg
  have hRT := hasTaylor_of_analyticAt (analyticAt_polynomial_div A B₁ hB₁)
  have hfT := hasTaylor_of_analyticAt hf0
  set y : ℕ → ℂ := fun m => if K ≤ m then taylorCoeff f (m - K) else 0 with hy
  have hgT : HasTaylor g (fun m => twoPiI⁻¹ *
      (taylorCoeff (fun z => A.eval z / B₁.eval z) m + (-1) * y m)) := by
    have := (hRT.add ((hfT.pow_mul K).const_mul (-1))).const_mul twoPiI⁻¹
    refine this.congr (Eventually.of_forall fun z => ?_)
    simp only [hg]
    ring
  have hgq : ∀ m, taylorCoeff g m ∈ KZ.Qbar := by
    refine hQ H K g hHray hgT.analyticAt ?_
    filter_upwards [Ioo_mem_nhdsGT ht₀] with t ht
    have hBt := hB t ht.1 ht.2.le
    rw [hev] at hBt
    have ht0 : (t : ℂ) ^ K ≠ 0 := left_ne_zero_of_mul hBt
    have hB1t : B₁.eval (t : ℂ) ≠ 0 := right_ne_zero_of_mul hBt
    simp only [hg, hH, hev]
    field_simp
  have hyq : ∀ m, y m ∈ KZ.Qbar := fun m => by
    simp only [hy]
    split_ifs
    · exact D.iteratedDeriv_app_seriesSum_div_mem hr hs hD hM _
    · exact zero_mem _
  have hrrec := eventualLinRec_taylorCoeff_div A B₁ hB₁
  have hcongr : ∀ m, piP (taylorCoeff (fun z => A.eval z / B₁.eval z) m - y m) := fun m => by
    have h1 := hgT.taylorCoeff_eq m
    have h2 : taylorCoeff (fun z => A.eval z / B₁.eval z) m - y m = twoPiI * taylorCoeff g m := by
      rw [h1]
      field_simp
      ring
    rw [h2]
    exact ⟨2 * Complex.I * taylorCoeff g m,
      qbar_mem_periodRing (mul_mem KZ.two_I_mem_Qbar (hgq m)), by simp only [twoPiI]; ring⟩
  have hyrec := eventualLinRec_of_congr hyq hrrec hcongr
  obtain ⟨p, q, hq, hpq⟩ := rational_of_eventualLinRec hyrec
  set a : ℕ → ℂ := fun n => iteratedDeriv n f 0 / (n.factorial : ℂ) with ha
  have hmk : PowerSeries.mk y = (PowerSeries.X : PowerSeries ℂ) ^ K * PowerSeries.mk a := by
    ext m
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul']
    by_cases hKm : K ≤ m
    · simp only [hy, hKm, ite_true, PowerSeries.coeff_mk, taylorCoeff, ha]
    · simp only [hy, hKm, ite_false]
  set Q : Polynomial ℂ := q * Polynomial.X ^ K with hQdef
  have hQ : Q ≠ 0 := mul_ne_zero hq (pow_ne_zero _ Polynomial.X_ne_zero)
  have hQa : (Q : PowerSeries ℂ) * PowerSeries.mk a = p := by
    rw [← hpq, hmk, hQdef]
    push_cast
    ring
  obtain ⟨ρ₀, hρ₀, habs, hevf⟩ := taylor_represents hf0
  have hzero0 : (fun z => Q.eval z * f z - p.eval z) =ᶠ[𝓝 0] 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hρ₀] with z hz
    have hz' : ‖z‖ ≤ ρ₀ := (mem_ball_zero_iff.1 hz).le
    have h1 := PSEval.eval_mul hρ₀.le (PSEval.AbsConv.polynomial hρ₀.le Q) habs hz'
    rw [hQa, PSEval.eval_polynomial hρ₀.le p hz', PSEval.eval_polynomial hρ₀.le Q hz',
      hevf z hz'] at h1
    simp [h1]
  have hzero : (fun z => Q.eval z * f z - p.eval z) =ᶠ[𝓝 (t₀ : ℂ)] 0 :=
    eventually_eq_zero_of_ball
      (fun z hz => ((DiffOp.analyticAt_eval Q z).mul (hfan z hz)).sub
        (DiffOp.analyticAt_eval p z))
      hzero0 (mem_ball_zero_iff.2 hnorm)
  refine ⟨p, Q, hQ, ?_⟩
  filter_upwards [hzero] with z hz
  simpa [sub_eq_zero] using hz

end Hankel

section Branch

variable {S : Set ℂ} {t₀ : ℂ}

/-- If `D f` is a rational function near `t₀`, every continuation `h` of `f` along a loop has
`D h = D f`. -/
theorem appGerm_branch_eq {f : ℂ → ℂ} (hfan : AnalyticAt ℂ f t₀) (D : DiffOp)
    {P Q : Polynomial ℂ} (hQ : Q ≠ 0)
    (hPQ : ∀ᶠ z in 𝓝 t₀, Q.eval z * D.app f z = P.eval z) {γ : Path t₀ t₀} {h : GermAt t₀}
    (hγ : Cont γ ((f : ℂ → ℂ) : GermAt t₀) h) :
    D.appGerm h = D.appGerm ((f : ℂ → ℂ) : GermAt t₀) := by
  obtain ⟨β, hβ, rfl⟩ : ∃ β : ℂ → ℂ, AnalyticAt ℂ β t₀ ∧ ((β : ℂ → ℂ) : GermAt t₀) = h := by
    obtain ⟨F, hF, -, rfl⟩ := hγ
    refine ⟨F 1, ?_, rfl⟩
    have := hF.analyticAt 1
    rwa [γ.target] at this
  have h1 : Cont γ ((D.mulLeft Q).appGerm (f : GermAt t₀) - ((fun z => P.eval z : ℂ → ℂ) : GermAt _))
      ((D.mulLeft Q).appGerm (β : GermAt t₀) - ((fun z => P.eval z : ℂ → ℂ) : GermAt _)) :=
    (hγ.diffOp (D.mulLeft Q)).sub (Cont.of_analytic γ fun _ => DiffOp.analyticAt_eval P _)
  have h2 : (D.mulLeft Q).appGerm (f : GermAt t₀) -
      ((fun z => P.eval z : ℂ → ℂ) : GermAt t₀) = 0 := by
    rw [DiffOp.appGerm_coe]
    refine Germ.coe_eq.2 ?_
    filter_upwards [hPQ] with z hz
    simp [DiffOp.app_mulLeft, hz]
  rw [h2] at h1
  have h3 := h1.unique (Cont.zero γ)
  rw [DiffOp.appGerm_coe] at h3
  have h4 : (fun z => Q.eval z * (D.app β z - D.app f z)) =ᶠ[𝓝 t₀] 0 := by
    have h5 : (fun z => (D.mulLeft Q).app β z - P.eval z) =ᶠ[𝓝 t₀] 0 := Germ.coe_eq.1 h3
    filter_upwards [h5, hPQ] with z hz hz'
    simp only [DiffOp.app_mulLeft, Pi.zero_apply] at hz ⊢
    linear_combination hz - hz'
  have h6 := eq_zero_of_mul_poly_germ ((D.analyticAt_app hβ).sub (D.analyticAt_app hfan)) hQ h4
  rw [DiffOp.appGerm_coe, DiffOp.appGerm_coe]
  refine Germ.coe_eq.2 ?_
  filter_upwards [h6] with z hz
  simpa [sub_eq_zero] using hz

end Branch

section Rigid

variable {M : ℕ → ℂ} {r : ℝ} {S : Set ℂ} {t₀ : ℝ} {ι : Type} [Fintype ι]

/-- The combination `Σ_i q_i A_i` of the acquired terms. -/
def comboFun (AF : ι → ℂ → ℂ) (q : ι → ℚ) : ℂ → ℂ := fun z => ∑ i, ((q i : ℚ) : ℂ) * AF i z

/-- `Z = Y + 2πi Σ_i q_i A_i`. -/
def avgFun (M : ℕ → ℂ) (AF : ι → ℂ → ℂ) (q : ι → ℚ) : ℂ → ℂ :=
  fun z => seriesSum M z + twoPiI * comboFun AF q z

theorem analyticAt_comboFun {AF : ι → ℂ → ℂ} {z : ℂ} (hAF : ∀ i, AnalyticAt ℂ (AF i) z)
    (q : ι → ℚ) : AnalyticAt ℂ (comboFun AF q) z :=
  Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul (hAF i)

theorem germ_comboFun (AF : ι → ℂ → ℂ) (q : ι → ℚ) (z : ℂ) :
    ((comboFun AF q : ℂ → ℂ) : GermAt z) = ∑ i, ((q i : ℚ) : ℂ) • ((AF i : ℂ → ℂ) : GermAt z) := by
  have e1 : comboFun AF q = fun z => ∑ i, (((q i : ℚ) : ℂ) • AF i) z := by
    funext z
    simp [comboFun, smul_eq_mul]
  rw [e1, BranchClaim.germ_finsetSum]
  rfl

theorem germ_avgFun (M : ℕ → ℂ) (AF : ι → ℂ → ℂ) (q : ι → ℚ) (z : ℂ) :
    ((avgFun M AF q : ℂ → ℂ) : GermAt z) = ((seriesSum M : ℂ → ℂ) : GermAt z) +
      twoPiI • ∑ i, ((q i : ℚ) : ℂ) • ((AF i : ℂ → ℂ) : GermAt z) := by
  have e1 : avgFun M AF q = seriesSum M + twoPiI • comboFun AF q := by
    funext z
    simp [avgFun, smul_eq_mul]
  rw [e1, Germ.coe_add, Germ.coe_smul, germ_comboFun]

/-- **Rigidity from the three analytic inputs.**  See the file header. -/
theorem diffSpace_le_of_hyps (hr : 0 < r)
    (hs : ∀ t : ℂ, ‖t‖ < r → Summable fun m => M m * t ^ m)
    (hM : ∀ m, M m ∈ KZ.Qbar) (ht₀ : 0 < t₀) (htr : t₀ < r)
    (AF : ι → ℂ → ℂ) (hAF : ∀ i, AnalyticAt ℂ (AF i) (t₀ : ℂ))
    (hbr : ∀ γ : Loop S (t₀ : ℂ), ∃ (π : Equiv.Perm ι) (n : ι → ℤ),
      Cont γ.1 ((seriesSum M : ℂ → ℂ) : GermAt (t₀ : ℂ))
        (((seriesSum M : ℂ → ℂ) : GermAt (t₀ : ℂ)) +
          twoPiI • ∑ i, (n i : ℂ) • ((AF i : ℂ → ℂ) : GermAt (t₀ : ℂ))) ∧
      ∀ i, Cont γ.1 ((AF i : ℂ → ℂ) : GermAt (t₀ : ℂ)) ((AF (π i) : ℂ → ℂ) : GermAt (t₀ : ℂ)))
    (q : ι → ℚ)
    (hW : ∃ D : DiffOp, D.IsAlg ∧
      ∀ v ∈ span ℂ (Set.range fun i => ((AF i : ℂ → ℂ) : GermAt (t₀ : ℂ))),
        (D.appGerm v = 0 ↔
          v ∈ diffSpace S (t₀ : ℂ) ((avgFun M AF q : ℂ → ℂ) : GermAt (t₀ : ℂ))))
    (hR : ∀ D : DiffOp, D.IsAlg →
      (∀ γ : Loop S (t₀ : ℂ), Cont γ.1 ((D.app (avgFun M AF q) : ℂ → ℂ) : GermAt (t₀ : ℂ))
        ((D.app (avgFun M AF q) : ℂ → ℂ) : GermAt (t₀ : ℂ))) →
      ∃ A B : Polynomial ℂ, (∀ t : ℝ, 0 < t → t ≤ t₀ → B.eval (t : ℂ) ≠ 0) ∧
        ∀ᶠ z in 𝓝 (t₀ : ℂ), B.eval z * D.app (avgFun M AF q) z = A.eval z)
    (hQ : ∀ D : DiffOp, D.IsAlg → ∀ (H : ℂ → ℂ) (K : ℕ) (g : ℂ → ℂ),
      RayExt t₀ ((D.app (comboFun AF q) : ℂ → ℂ) : GermAt (t₀ : ℂ)) H → AnalyticAt ℂ g 0 →
      (∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), g (t : ℂ) = (t : ℂ) ^ K * H (t : ℂ)) →
      ∀ m, taylorCoeff g m ∈ KZ.Qbar) :
    diffSpace S (t₀ : ℂ) ((seriesSum M : ℂ → ℂ) : GermAt (t₀ : ℂ)) ≤
      diffSpace S (t₀ : ℂ) ((avgFun M AF q : ℂ → ℂ) : GermAt (t₀ : ℂ)) := by
  classical
  have hnorm : ‖(t₀ : ℂ)‖ < r := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht₀]; exact htr
  have hYt : AnalyticAt ℂ (seriesSum M) (t₀ : ℂ) :=
    analyticOnNhd_seriesSum hr hs _ (mem_ball_zero_iff.2 hnorm)
  have haF : AnalyticAt ℂ (comboFun AF q) (t₀ : ℂ) := analyticAt_comboFun hAF q
  have hZan : AnalyticAt ℂ (avgFun M AF q) (t₀ : ℂ) := hYt.add (analyticAt_const.mul haF)
  set A : ι → GermAt (t₀ : ℂ) := fun i => ((AF i : ℂ → ℂ) : GermAt (t₀ : ℂ)) with hA
  set Y : GermAt (t₀ : ℂ) := ((seriesSum M : ℂ → ℂ) : GermAt (t₀ : ℂ)) with hY
  set Z : GermAt (t₀ : ℂ) := ((avgFun M AF q : ℂ → ℂ) : GermAt (t₀ : ℂ)) with hZ
  have hZe : Z = Y + twoPiI • ∑ i, ((q i : ℚ) : ℂ) • A i := germ_avgFun M AF q _
  obtain ⟨D, hD, hker⟩ := hW
  -- `D Z` is fixed by every loop
  have hfix : ∀ γ : Loop S (t₀ : ℂ), Cont γ.1 ((D.app (avgFun M AF q) : ℂ → ℂ) : GermAt (t₀ : ℂ))
      ((D.app (avgFun M AF q) : ℂ → ℂ) : GermAt (t₀ : ℂ)) := by
    intro γ
    obtain ⟨π, n, hYc, hAc⟩ := hbr γ
    have hc : Cont γ.1 Z ((Y + twoPiI • ∑ i, (n i : ℂ) • A i) +
        twoPiI • ∑ i, ((q i : ℚ) : ℂ) • A (π i)) := by
      rw [hZe]
      exact hYc.add ((Cont.finsetSum _ fun i _ => (hAc i).smul _).smul _)
    set Z' : GermAt (t₀ : ℂ) := (Y + twoPiI • ∑ i, (n i : ℂ) • A i) +
        twoPiI • ∑ i, ((q i : ℚ) : ℂ) • A (π i) with hZ'
    have hmem : Z' - Z ∈ diffSpace S (t₀ : ℂ) Z := subset_span ⟨Z', ⟨γ, hc⟩, rfl⟩
    have hspan : Z' - Z ∈ span ℂ (Set.range A) := by
      have e : Z' - Z = twoPiI • ∑ i, (n i : ℂ) • A i +
          (twoPiI • ∑ i, ((q i : ℚ) : ℂ) • A (π i) - twoPiI • ∑ i, ((q i : ℚ) : ℂ) • A i) := by
        rw [hZ', hZe]; abel
      rw [e]
      exact add_mem (smul_mem _ _ (sum_mem fun i _ => smul_mem _ _ (subset_span ⟨i, rfl⟩)))
        (sub_mem (smul_mem _ _ (sum_mem fun i _ => smul_mem _ _ (subset_span ⟨π i, rfl⟩)))
          (smul_mem _ _ (sum_mem fun i _ => smul_mem _ _ (subset_span ⟨i, rfl⟩))))
    have h0 := (hker _ hspan).2 hmem
    obtain ⟨β, hβ, hβe⟩ : ∃ β : ℂ → ℂ, AnalyticAt ℂ β (t₀ : ℂ) ∧
        ((β : ℂ → ℂ) : GermAt (t₀ : ℂ)) = Z' := by
      obtain ⟨F, hF, -, e1⟩ := hc
      refine ⟨F 1, ?_, e1⟩
      have := hF.analyticAt 1
      rwa [γ.1.target] at this
    have h1 := hc.diffOp D
    rw [← hβe, hZ, D.appGerm_sub hβ hZan, sub_eq_zero] at h0
    rw [← hβe, h0] at h1
    exact h1
  obtain ⟨Ap, Bp, hB, hAB⟩ := hR D hD hfix
  have hAB' : ∀ᶠ z in 𝓝 (t₀ : ℂ),
      Bp.eval z * (D.app (seriesSum M) z + twoPiI * D.app (comboFun AF q) z) = Ap.eval z := by
    have e1 : avgFun M AF q = seriesSum M + twoPiI • comboFun AF q := by
      funext z
      simp [avgFun, smul_eq_mul]
    have h1 := D.app_add hYt (haF.const_smul (c := twoPiI))
    have h2 := D.app_smul twoPiI haF
    filter_upwards [hAB, h1, h2] with z hz hz1 hz2
    rw [← hz, e1, hz1, Pi.add_apply, hz2, Pi.smul_apply, smul_eq_mul]
  obtain ⟨P, Q, hQ0, hPQ⟩ := exists_rational_app hr hs hM ht₀ htr D hD (comboFun AF q) Ap Bp hB
    hAB' (hQ D hD)
  -- conclusion
  rw [diffSpace, span_le]
  rintro _ ⟨b, ⟨γ, hγ⟩, rfl⟩
  obtain ⟨π, n, hYc, -⟩ := hbr γ
  have hb := appGerm_branch_eq hYt D hQ0 hPQ hγ
  have hbe := hγ.unique hYc
  have hspan : b - Y ∈ span ℂ (Set.range A) := by
    rw [hbe, add_sub_cancel_left]
    exact smul_mem _ _ (sum_mem fun i _ => smul_mem _ _ (subset_span ⟨i, rfl⟩))
  refine (hker _ hspan).1 ?_
  obtain ⟨β, hβ, hβe⟩ : ∃ β : ℂ → ℂ, AnalyticAt ℂ β (t₀ : ℂ) ∧
      ((β : ℂ → ℂ) : GermAt (t₀ : ℂ)) = b := by
    obtain ⟨F, hF, -, e1⟩ := hγ
    refine ⟨F 1, ?_, e1⟩
    have := hF.analyticAt 1
    rwa [γ.1.target] at this
  rw [← hβe, hY, D.appGerm_sub hβ hYt, sub_eq_zero, hβe]
  exact hb

end Rigid

end SemialgMoments.OneVar

end
end

#print axioms SemialgMoments.OneVar.exists_rational_app
#print axioms SemialgMoments.OneVar.diffSpace_le_of_hyps
