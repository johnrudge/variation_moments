module

public import SemialgMoments.New.BranchClaimStatement
public import SemialgMoments.New.PowerSeriesEval
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# Differential operators with polynomial coefficients on holomorphic germs

An interface for the branch-space claim (`New/BranchClaimStatement.lean`).

* `DiffOp` — `D = Σ_{k ≤ n} a_k(t) ∂^k` with `a_k ∈ ℂ[t]`; `DiffOp.app` its action on functions,
  `DiffOp.appGerm` on germs, `DiffOp.appLin` the linear map on a space of analytic germs.
* `DiffOp.app_congr`, `analyticAt_app`, `app_add`, `app_smul`, `app_sub`, `app_mulLeft`.
* `IsContinuation.diffOp`, `Cont.diffOp` — `D` commutes with analytic continuation.
* `analyticOnNhd_seriesSum`, `iteratedDeriv_seriesSum_zero` — the sum of a power series is
  holomorphic in its disc and its Taylor coefficients are the given ones.
* `DiffOp.iteratedDeriv_app_seriesSum_mem` — if `D` and the series have algebraic coefficients,
  so has `D` applied to the series.
* `taylor_represents` — a function holomorphic at `0` is the `PSEval.eval` of its Taylor series.
* `eq_zero_of_mul_poly_germ`, `eventually_eq_zero_of_ball`, `eventually_eq_zero_of_ball'`,
  `seriesSum_germ_ne_zero` — identity-theorem helpers.
-/

@[expose] public section
noncomputable section

open Filter Topology unitInterval Problem26

namespace SemialgMoments

namespace BranchClaim

open Monodromy Submodule PSEval

/-- `D = Σ_{k ≤ n} a_k(t) ∂^k` with polynomial coefficients. -/
structure DiffOp where
  n : ℕ
  a : ℕ → Polynomial ℂ

namespace DiffOp

/-- The action of `D` on a function. -/
def app (D : DiffOp) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (D.n + 1), (D.a k).eval z * iteratedDeriv k f z

/-- The coefficients are algebraic. -/
def IsAlg (D : DiffOp) : Prop := ∀ k i, (D.a k).coeff i ∈ KZ.Qbar

/-- Left multiplication by a polynomial. -/
def mulLeft (Q : Polynomial ℂ) (D : DiffOp) : DiffOp := ⟨D.n, fun k => Q * D.a k⟩

variable (D : DiffOp) {f g : ℂ → ℂ} {z t₀ : ℂ}

theorem app_congr (h : f =ᶠ[𝓝 z] g) : D.app f =ᶠ[𝓝 z] D.app g := by
  filter_upwards [h.eventually_nhds] with y hy
  simp only [app]
  exact Finset.sum_congr rfl fun k _ => by rw [Filter.EventuallyEq.iteratedDeriv_eq k hy]

/-- The action of `D` on germs. -/
def appGerm (D : DiffOp) {t₀ : ℂ} : GermAt t₀ → GermAt t₀ :=
  Germ.map' D.app fun _ _ h => D.app_congr h

@[simp] theorem appGerm_coe (f : ℂ → ℂ) :
    D.appGerm (f : GermAt t₀) = ((D.app f : ℂ → ℂ) : GermAt t₀) := rfl

theorem analyticAt_eval (p : Polynomial ℂ) (z : ℂ) : AnalyticAt ℂ (fun y => p.eval y) z :=
  p.differentiable.analyticAt z

theorem analyticAt_app (hf : AnalyticAt ℂ f z) : AnalyticAt ℂ (D.app f) z := by
  have : D.app f = fun y => ∑ k ∈ Finset.range (D.n + 1), (D.a k).eval y * iteratedDeriv k f y :=
    rfl
  rw [this]
  exact Finset.analyticAt_fun_sum _ fun k _ => (analyticAt_eval _ _).mul (by
    rw [iteratedDeriv_eq_iterate]; exact hf.iterated_deriv k)

theorem app_add (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z) :
    D.app (f + g) =ᶠ[𝓝 z] D.app f + D.app g := by
  filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt] with y hfy hgy
  simp only [app, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [iteratedDeriv_add hfy.contDiffAt hgy.contDiffAt]; ring

theorem app_smul (c : ℂ) (hf : AnalyticAt ℂ f z) : D.app (c • f) =ᶠ[𝓝 z] c • D.app f := by
  filter_upwards [hf.eventually_analyticAt] with y hfy
  simp only [app, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [iteratedDeriv_const_smul hfy.contDiffAt]; simp only [smul_eq_mul]; ring

theorem app_sub (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z) :
    D.app (f - g) =ᶠ[𝓝 z] D.app f - D.app g := by
  filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt] with y hfy hgy
  simp only [app, Pi.sub_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [iteratedDeriv_sub hfy.contDiffAt hgy.contDiffAt]; ring

theorem appGerm_add (hf : AnalyticAt ℂ f t₀) (hg : AnalyticAt ℂ g t₀) :
    D.appGerm ((f : GermAt t₀) + (g : GermAt t₀)) =
      D.appGerm (f : GermAt t₀) + D.appGerm (g : GermAt t₀) :=
  Germ.coe_eq.2 (D.app_add hf hg)

theorem appGerm_smul (c : ℂ) (hf : AnalyticAt ℂ f t₀) :
    D.appGerm (c • (f : GermAt t₀)) = c • D.appGerm (f : GermAt t₀) :=
  Germ.coe_eq.2 (D.app_smul c hf)

theorem appGerm_sub (hf : AnalyticAt ℂ f t₀) (hg : AnalyticAt ℂ g t₀) :
    D.appGerm ((f : GermAt t₀) - (g : GermAt t₀)) =
      D.appGerm (f : GermAt t₀) - D.appGerm (g : GermAt t₀) :=
  Germ.coe_eq.2 (D.app_sub hf hg)

/-- `D` as a linear map on a space of analytic germs. -/
def appLin (D : DiffOp) (V : Submodule ℂ (GermAt t₀))
    (hV : ∀ v ∈ V, ∃ f : ℂ → ℂ, AnalyticAt ℂ f t₀ ∧ (f : GermAt t₀) = v) :
    V →ₗ[ℂ] GermAt t₀ where
  toFun v := D.appGerm v
  map_add' v w := by
    obtain ⟨f, hf, hfv⟩ := hV v v.2
    obtain ⟨g, hg, hgw⟩ := hV w w.2
    rw [Submodule.coe_add, ← hfv, ← hgw]
    exact D.appGerm_add hf hg
  map_smul' c v := by
    obtain ⟨f, hf, hfv⟩ := hV v v.2
    rw [Submodule.coe_smul, ← hfv]
    exact D.appGerm_smul c hf

@[simp] theorem appLin_apply (V : Submodule ℂ (GermAt t₀))
    (hV : ∀ v ∈ V, ∃ f : ℂ → ℂ, AnalyticAt ℂ f t₀ ∧ (f : GermAt t₀) = v) (v : V) :
    D.appLin V hV v = D.appGerm v := rfl

theorem app_mulLeft (Q : Polynomial ℂ) (f : ℂ → ℂ) (z : ℂ) :
    (D.mulLeft Q).app f z = Q.eval z * D.app f z := by
  simp only [app, mulLeft, Polynomial.eval_mul, Finset.mul_sum, mul_assoc]

end DiffOp

end BranchClaim

open BranchClaim in
theorem Monodromy.IsContinuation.diffOp {γ : I → ℂ} {F : I → ℂ → ℂ} (D : DiffOp)
    (hF : Monodromy.IsContinuation γ F) : Monodromy.IsContinuation γ (fun s => D.app (F s)) where
  analyticAt t := D.analyticAt_app (hF.analyticAt t)
  locally_eq t := by
    filter_upwards [hF.locally_eq t] with s hs
    exact D.app_congr hs

namespace BranchClaim

open Monodromy Submodule PSEval

theorem Cont.diffOp {t₀ : ℂ} {γ : Path t₀ t₀} {g h : GermAt t₀} (D : DiffOp) (H : Cont γ g h) :
    Cont γ (D.appGerm g) (D.appGerm h) := by
  obtain ⟨F, hF, rfl, rfl⟩ := H
  exact ⟨_, hF.diffOp D, rfl, rfl⟩

/-! ### Identity-theorem helpers -/

theorem eq_zero_of_mul_poly_germ {t₀ : ℂ} {f : ℂ → ℂ} (hf : AnalyticAt ℂ f t₀)
    {Q : Polynomial ℂ} (hQ : Q ≠ 0) (h : (fun z => Q.eval z * f z) =ᶠ[𝓝 t₀] 0) :
    f =ᶠ[𝓝 t₀] 0 := by
  rcases hf.eventually_eq_zero_or_eventually_ne_zero with h0 | hne
  · exact h0
  exfalso
  rcases (DiffOp.analyticAt_eval Q t₀).eventually_eq_zero_or_eventually_ne_zero with hQ0 | hQne
  · have hinf : {y : ℂ | Q.eval y = 0}.Infinite := infinite_of_mem_nhds t₀ hQ0
    exact hQ (Polynomial.eq_zero_of_infinite_isRoot Q hinf)
  · have h' : ∀ᶠ y in 𝓝[≠] t₀, Q.eval y * f y = 0 := h.filter_mono nhdsWithin_le_nhds
    have := (hne.and (hQne.and h')).exists
    obtain ⟨y, h1, h2, h3⟩ := this
    exact mul_ne_zero h2 h1 h3

theorem eqOn_zero_of_ball {r : ℝ} {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (Metric.ball 0 r))
    {t₁ : ℂ} (h1 : t₁ ∈ Metric.ball (0 : ℂ) r) (h : f =ᶠ[𝓝 t₁] 0) :
    Set.EqOn f 0 (Metric.ball 0 r) :=
  hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball 0 r).isPreconnected h1 h

theorem eventually_eq_zero_of_ball {r : ℝ} {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 r)) (h0 : f =ᶠ[𝓝 0] 0) {t₀ : ℂ}
    (ht : t₀ ∈ Metric.ball (0 : ℂ) r) : f =ᶠ[𝓝 t₀] 0 := by
  have hr : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r :=
    Metric.mem_ball_self (lt_of_le_of_lt dist_nonneg (Metric.mem_ball.1 ht))
  exact (eqOn_zero_of_ball hf hr h0).eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds ht)

theorem eventually_eq_zero_of_ball' {r : ℝ} {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 r)) {t₀ : ℂ}
    (ht : t₀ ∈ Metric.ball (0 : ℂ) r) (h : f =ᶠ[𝓝 t₀] 0) : f =ᶠ[𝓝 0] 0 := by
  have hr : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r :=
    Metric.mem_ball_self (lt_of_le_of_lt dist_nonneg (Metric.mem_ball.1 ht))
  exact (eqOn_zero_of_ball hf ht h).eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hr)

/-! ### Power series -/

section Series

variable {M : ℕ → ℂ} {r : ℝ}

theorem seriesSum_eq_sum (M : ℕ → ℂ) :
    seriesSum M = (FormalMultilinearSeries.ofScalars ℂ M).sum := by
  funext t
  simp only [seriesSum, FormalMultilinearSeries.sum, FormalMultilinearSeries.ofScalars_apply_eq,
    smul_eq_mul]

theorem ofReal_le_radius (hs : ∀ t : ℂ, ‖t‖ < r → Summable fun m => M m * t ^ m) :
    ENNReal.ofReal r ≤ (FormalMultilinearSeries.ofScalars ℂ M).radius := by
  refine ENNReal.le_of_forall_nnreal_lt fun ρ hρ => ?_
  have hρr : (ρ : ℝ) < r := by
    by_contra hcon
    have h1 := ENNReal.ofReal_le_ofReal (not_lt.1 hcon)
    rw [ENNReal.ofReal_coe_nnreal] at h1
    exact absurd hρ (not_lt.2 h1)
  have hsum := hs (ρ : ℂ) (by simpa using hρr)
  have ht := hsum.norm.tendsto_atTop_zero
  refine FormalMultilinearSeries.le_radius_of_tendsto _ (l := 0) ?_
  refine ht.congr fun n => ?_
  simp

theorem hasFPowerSeriesOnBall_seriesSum (hr : 0 < r)
    (hs : ∀ t : ℂ, ‖t‖ < r → Summable fun m => M m * t ^ m) :
    HasFPowerSeriesOnBall (seriesSum M) (FormalMultilinearSeries.ofScalars ℂ M) 0
      (ENNReal.ofReal r) := by
  rw [seriesSum_eq_sum]
  have hle := ofReal_le_radius hs
  have hpos : 0 < (FormalMultilinearSeries.ofScalars ℂ M).radius :=
    lt_of_lt_of_le (ENNReal.ofReal_pos.2 hr) hle
  exact (FormalMultilinearSeries.hasFPowerSeriesOnBall _ hpos).mono (ENNReal.ofReal_pos.2 hr) hle

theorem analyticOnNhd_seriesSum (hr : 0 < r)
    (hs : ∀ t : ℂ, ‖t‖ < r → Summable fun m => M m * t ^ m) :
    AnalyticOnNhd ℂ (seriesSum M) (Metric.ball 0 r) := by
  have := (hasFPowerSeriesOnBall_seriesSum hr hs).analyticOnNhd
  rwa [Metric.eball_ofReal] at this

theorem iteratedDeriv_seriesSum_zero (hr : 0 < r)
    (hs : ∀ t : ℂ, ‖t‖ < r → Summable fun m => M m * t ^ m) (n : ℕ) :
    iteratedDeriv n (seriesSum M) 0 = (n.factorial : ℂ) * M n := by
  have h1 := (hasFPowerSeriesOnBall_seriesSum hr hs).hasFPowerSeriesAt
  have h2 := h1.analyticAt.hasFPowerSeriesAt
  have h3 := h2.eq_formalMultilinearSeries h1
  have h4 := congrFun (FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ h3) n
  have hne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  rw [div_eq_iff hne] at h4
  rw [h4, mul_comm]

theorem seriesSum_germ_ne_zero (hr : 0 < r)
    (hs : ∀ t : ℂ, ‖t‖ < r → Summable fun m => M m * t ^ m) (hM : ∃ m, M m ≠ 0) {t₀ : ℂ}
    (ht : ‖t₀‖ < r) : ((seriesSum M : ℂ → ℂ) : GermAt t₀) ≠ 0 := by
  intro h
  have h1 : seriesSum M =ᶠ[𝓝 t₀] 0 := Germ.coe_eq.1 h
  have h0 : seriesSum M =ᶠ[𝓝 0] 0 :=
    eventually_eq_zero_of_ball' (analyticOnNhd_seriesSum hr hs) (by simpa using ht) h1
  obtain ⟨m, hm⟩ := hM
  have h2 := Filter.EventuallyEq.iteratedDeriv_eq m h0
  rw [iteratedDeriv_seriesSum_zero hr hs] at h2
  have h3 : iteratedDeriv m (0 : ℂ → ℂ) 0 = 0 := by
    have : (0 : ℂ → ℂ) = fun _ => (0 : ℂ) := rfl
    rw [this, iteratedDeriv_const]; split_ifs <;> rfl
  rw [h3] at h2
  exact hm ((mul_eq_zero.1 h2).resolve_left (Nat.cast_ne_zero.2 m.factorial_ne_zero))

end Series

/-! ### Algebraicity of Taylor coefficients -/

theorem iteratedDeriv_eval (p : Polynomial ℂ) (i : ℕ) :
    iteratedDeriv i (fun y => p.eval y) = fun y => (Polynomial.derivative^[i] p).eval y := by
  induction i generalizing p with
  | zero => simp
  | succ i ih =>
    rw [iteratedDeriv_succ']
    have : deriv (fun y => p.eval y) = fun y => (Polynomial.derivative p).eval y :=
      funext fun y => p.deriv
    rw [this, ih, Function.iterate_succ_apply]

theorem iteratedDeriv_eval_zero_mem {p : Polynomial ℂ} (hp : ∀ i, p.coeff i ∈ KZ.Qbar) (i : ℕ) :
    iteratedDeriv i (fun y => p.eval y) 0 ∈ KZ.Qbar := by
  rw [iteratedDeriv_eval]
  change Polynomial.eval 0 _ ∈ _
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative]
  exact nsmul_mem (hp _) _

theorem iteratedDeriv_iteratedDeriv (m k : ℕ) (f : ℂ → ℂ) :
    iteratedDeriv m (iteratedDeriv k f) = iteratedDeriv (m + k) f := by
  simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]

theorem DiffOp.iteratedDeriv_app_seriesSum_mem {M : ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (hs : ∀ t : ℂ, ‖t‖ < r → Summable fun m => M m * t ^ m) (D : DiffOp) (hD : D.IsAlg)
    (hM : ∀ m, M m ∈ KZ.Qbar) (n : ℕ) :
    iteratedDeriv n (D.app (seriesSum M)) 0 ∈ KZ.Qbar := by
  have hf : AnalyticAt ℂ (seriesSum M) 0 :=
    analyticOnNhd_seriesSum hr hs 0 (Metric.mem_ball_self hr)
  have hfk : ∀ k, AnalyticAt ℂ (iteratedDeriv k (seriesSum M)) 0 := fun k => by
    rw [iteratedDeriv_eq_iterate]; exact hf.iterated_deriv k
  have hrw : D.app (seriesSum M) = ∑ k ∈ Finset.range (D.n + 1),
      ((fun y => (D.a k).eval y) * iteratedDeriv k (seriesSum M)) := by
    funext y; simp [DiffOp.app, Finset.sum_apply]
  have hcd : ∀ k ∈ Finset.range (D.n + 1), ContDiffAt ℂ n
      ((fun y => (D.a k).eval y) * iteratedDeriv k (seriesSum M)) 0 := fun k _ =>
    ((DiffOp.analyticAt_eval (D.a k) 0).contDiffAt).mul (hfk k).contDiffAt
  rw [hrw, iteratedDeriv_sum hcd]
  refine sum_mem fun k _ => ?_
  rw [iteratedDeriv_mul (DiffOp.analyticAt_eval (D.a k) 0).contDiffAt (hfk k).contDiffAt]
  refine sum_mem fun i _ => mul_mem (mul_mem (natCast_mem _ _) ?_) ?_
  · exact iteratedDeriv_eval_zero_mem (hD k) i
  · rw [iteratedDeriv_iteratedDeriv, iteratedDeriv_seriesSum_zero hr hs]
    exact mul_mem (natCast_mem _ _) (hM _)

theorem DiffOp.iteratedDeriv_app_seriesSum_div_mem {M : ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (hs : ∀ t : ℂ, ‖t‖ < r → Summable fun m => M m * t ^ m) (D : DiffOp) (hD : D.IsAlg)
    (hM : ∀ m, M m ∈ KZ.Qbar) (n : ℕ) :
    iteratedDeriv n (D.app (seriesSum M)) 0 / (n.factorial : ℂ) ∈ KZ.Qbar :=
  div_mem (D.iteratedDeriv_app_seriesSum_mem hr hs hD hM n) (natCast_mem _ _)

/-! ### Taylor series -/

theorem taylor_represents {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    ∃ ρ > 0, AbsConv (PowerSeries.mk fun n => iteratedDeriv n f 0 / (n.factorial : ℂ)) ρ ∧
      ∀ t : ℂ, ‖t‖ ≤ ρ →
        eval (PowerSeries.mk fun n => iteratedDeriv n f 0 / (n.factorial : ℂ)) t = f t := by
  obtain ⟨R, hR⟩ := hf.hasFPowerSeriesAt
  obtain ⟨ρ, hρ0, hρR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hR.r_pos
  have hρ0' : (0 : ℝ) < ρ := by exact_mod_cast hρ0
  refine ⟨ρ, hρ0', ?_, fun t ht => ?_⟩
  · have := FormalMultilinearSeries.summable_norm_mul_pow _ (lt_of_lt_of_le hρR hR.r_le)
    simpa [AbsConv, FormalMultilinearSeries.ofScalars_norm] using this
  · have hmem : t ∈ Metric.eball (0 : ℂ) R := by
      rw [Metric.mem_eball, edist_zero_right]
      refine lt_of_le_of_lt ?_ hρR
      rw [enorm_le_coe]
      exact ht
    have := hR.hasSum hmem
    simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add] at this
    simpa [eval] using this.tsum_eq

end BranchClaim

end SemialgMoments

end
end

#print axioms SemialgMoments.BranchClaim.DiffOp.appLin
#print axioms SemialgMoments.BranchClaim.DiffOp.app_mulLeft
#print axioms SemialgMoments.Monodromy.IsContinuation.diffOp
#print axioms SemialgMoments.BranchClaim.Cont.diffOp
#print axioms SemialgMoments.BranchClaim.eq_zero_of_mul_poly_germ
#print axioms SemialgMoments.BranchClaim.eventually_eq_zero_of_ball
#print axioms SemialgMoments.BranchClaim.eventually_eq_zero_of_ball'
#print axioms SemialgMoments.BranchClaim.analyticOnNhd_seriesSum
#print axioms SemialgMoments.BranchClaim.iteratedDeriv_seriesSum_zero
#print axioms SemialgMoments.BranchClaim.seriesSum_germ_ne_zero
#print axioms SemialgMoments.BranchClaim.DiffOp.iteratedDeriv_app_seriesSum_mem
#print axioms SemialgMoments.BranchClaim.DiffOp.iteratedDeriv_app_seriesSum_div_mem
#print axioms SemialgMoments.BranchClaim.taylor_represents
