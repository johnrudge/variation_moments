module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Meromorphic.Basic

/-!
# Meromorphic functions on the Riemann sphere are rational

* `eq_poly_of_growth`: an entire function with `|E(z)| ≤ C |z|^N` for large `|z|` is a polynomial
  (Cauchy's estimates and the Taylor series).
* `rational_of_meromorphic`: a function meromorphic at every point of `ℂ` and at `∞` satisfies
  `Q(z) V(z) = P(z)` for all `z`, for polynomials `P` and `Q ≠ 0`. The poles are finite in number
  because they are isolated and lie in a compact disc.
-/

@[expose] public section
noncomputable section

open Complex Filter Topology Metric Set Polynomial
open scoped Nat

namespace SemialgMoments.ThmE.Analytic

/-- **Polynomial growth.** -/
theorem eq_poly_of_growth {E : ℂ → ℂ} (hE : Differentiable ℂ E) {C R₀ : ℝ} {N : ℕ}
    (h : ∀ z : ℂ, R₀ ≤ ‖z‖ → ‖E z‖ ≤ C * ‖z‖ ^ N) : ∃ P : ℂ[X], ∀ z, E z = P.eval z := by
  -- derivatives of order `> N` at `0` vanish
  have hd : ∀ n, N < n → iteratedDeriv n E 0 = 0 := by
    intro n hn
    refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
    -- Cauchy's estimate on a large circle
    have hlim : Tendsto (fun R : ℝ => (n ! : ℝ) * (C * R ^ N) / R ^ n) atTop (𝓝 0) := by
      have : (fun R : ℝ => (n ! : ℝ) * (C * R ^ N) / R ^ n) =ᶠ[atTop]
          fun R => ((n ! : ℝ) * C) * (R ^ (n - N))⁻¹ := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
        have : R ^ n = R ^ N * R ^ (n - N) := by rw [← pow_add]; congr 1; omega
        rw [this]; field_simp
      rw [tendsto_congr' this]
      simpa using (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by omega : n - N ≠ 0))).const_mul
        ((n ! : ℝ) * C)
    obtain ⟨R, hR⟩ := eventually_atTop.1 ((hlim.eventually (gt_mem_nhds hε)).and
      (eventually_ge_atTop (max R₀ 1)))
    obtain ⟨h1, h2⟩ := hR R le_rfl
    have hRpos : 0 < R := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) h2)
    have := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hRpos hE.diffContOnCl
      (C := C * R ^ N) fun z hz => by
        rw [mem_sphere_zero_iff_norm] at hz
        have := h z (by rw [hz]; exact le_trans (le_max_left _ _) h2)
        rwa [hz] at this
    linarith
  refine ⟨∑ n ∈ Finset.range (N + 1), Polynomial.C ((n ! : ℂ)⁻¹ * iteratedDeriv n E 0) * X ^ n,
    fun z => ?_⟩
  rw [← taylorSeries_eq_of_entire' (c := 0) (z := z) hE, tsum_eq_sum (s := Finset.range (N + 1))]
  · simp [Polynomial.eval_finsetSum]
  · intro n hn
    rw [Finset.mem_range, not_lt] at hn
    rw [hd n (by omega)]; simp

theorem norm_eval_le (Q : ℂ[X]) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖Q.eval z‖ ≤ (∑ i ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff i‖) * ‖z‖ ^ Q.natDegree := by
  rw [eval_eq_sum_range, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))
    (norm_nonneg _)

/-- **Meromorphic on the sphere ⇒ rational.** -/
theorem rational_of_meromorphic {V : ℂ → ℂ} (hV : ∀ z, MeromorphicAt V z)
    (hinf : MeromorphicAt (fun s => V s⁻¹) 0) :
    ∃ P Q : ℂ[X], Q ≠ 0 ∧ ∀ z, Q.eval z * V z = P.eval z := by
  classical
  -- behaviour at `∞`
  obtain ⟨m, hm⟩ := hinf
  obtain ⟨δ, hδ, hδb⟩ := Metric.eventually_nhds_iff.1
    ((hm.continuousAt.norm).eventually (gt_mem_nhds (show ‖(fun s : ℂ => (s - 0) ^ m • V s⁻¹) 0‖ <
      ‖(fun s : ℂ => (s - 0) ^ m • V s⁻¹) 0‖ + 1 by linarith)))
  set K := ‖(fun s : ℂ => (s - 0) ^ m • V s⁻¹) 0‖ + 1
  obtain ⟨δ', hδ', hδ'a⟩ := Metric.eventually_nhds_iff.1
    (eventually_nhdsWithin_iff.1 (MeromorphicAt.eventually_analyticAt ⟨m, hm⟩))
  set R : ℝ := max (1 / δ) (1 / δ') + 1
  have hR1 : 1 ≤ R := by
    have : 0 ≤ max (1 / δ) (1 / δ') := le_trans (by positivity) (le_max_left _ _)
    simp only [R]; linarith
  have hfar : ∀ z : ℂ, R ≤ ‖z‖ → ‖z⁻¹‖ < δ ∧ ‖z⁻¹‖ < δ' ∧ z ≠ 0 := by
    intro z hz
    have hzpos : 0 < ‖z‖ := lt_of_lt_of_le one_pos (le_trans hR1 hz)
    have h1 : 1 / δ < ‖z‖ := lt_of_lt_of_le (by simp only [R]; linarith [le_max_left (1 / δ) (1 / δ')]) hz
    have h2 : 1 / δ' < ‖z‖ :=
      lt_of_lt_of_le (by simp only [R]; linarith [le_max_right (1 / δ) (1 / δ')]) hz
    rw [norm_inv]
    refine ⟨?_, ?_, norm_pos_iff.1 hzpos⟩
    · rw [inv_lt_comm₀ hzpos hδ]; rwa [one_div] at h1
    · rw [inv_lt_comm₀ hzpos hδ']; rwa [one_div] at h2
  have hVbound : ∀ z : ℂ, R ≤ ‖z‖ → ‖V z‖ ≤ K * ‖z‖ ^ m := by
    intro z hz
    obtain ⟨h1, -, hz0⟩ := hfar z hz
    have := hδb (by rwa [dist_zero_right] : dist z⁻¹ 0 < δ)
    simp only [sub_zero, inv_inv, norm_smul, norm_pow, norm_inv] at this
    have hzpos : 0 < ‖z‖ := norm_pos_iff.2 hz0
    have hzm : 0 < ‖z‖ ^ m := pow_pos hzpos m
    calc ‖V z‖ = ‖z‖ ^ m * ((‖z‖⁻¹) ^ m * ‖V z‖) := by
          rw [inv_pow, ← mul_assoc, mul_inv_cancel₀ hzm.ne', one_mul]
      _ ≤ ‖z‖ ^ m * K := by gcongr
      _ = K * ‖z‖ ^ m := mul_comm _ _
  have hVfar : ∀ z : ℂ, R ≤ ‖z‖ → AnalyticAt ℂ V z := by
    intro z hz
    obtain ⟨-, h2, hz0⟩ := hfar z hz
    have ha := hδ'a (by rwa [dist_zero_right] : dist z⁻¹ 0 < δ') (inv_ne_zero hz0)
    have := ha.comp_of_eq (analyticAt_inv hz0) rfl
    refine this.congr (Eventually.of_forall fun y => ?_)
    simp
  -- the non-analytic points are finitely many
  set S := {z : ℂ | ¬ AnalyticAt ℂ V z}
  have hSR : S ⊆ closedBall 0 R := by
    intro z hz
    rw [mem_closedBall_zero_iff]
    by_contra h
    exact hz (hVfar z (le_of_lt (not_le.1 h)))
  have hSc : IsClosed S := by
    have := isOpen_analyticAt ℂ V
    exact this.isClosed_compl
  have hSfin : S.Finite := by
    have hcpt : IsCompact S := (isCompact_closedBall 0 R).of_isClosed_subset hSc hSR
    have : DiscreteTopology S := by
      rw [discreteTopology_subtype_iff]
      intro x _
      rw [Filter.inf_principal_eq_bot]
      filter_upwards [(hV x).eventually_analyticAt] with y hy
      exact fun h => h hy
    exact hcpt.finite (isDiscrete_iff_discreteTopology.2 this)
  -- the denominator
  set Sf := hSfin.toFinset
  have hn : ∀ p, ∃ n : ℕ, AnalyticAt ℂ (fun z => (z - p) ^ n • V z) p := fun p => hV p
  choose n hn using hn
  set Q : ℂ[X] := ∏ p ∈ Sf, (X - Polynomial.C p) ^ n p
  have hQ : Q ≠ 0 := Finset.prod_ne_zero_iff.2 fun p _ => pow_ne_zero _ (X_sub_C_ne_zero p)
  have hQeval : ∀ z, Q.eval z = ∏ p ∈ Sf, (z - p) ^ n p := fun z => by
    simp [Q, Polynomial.eval_prod]
  set W : ℂ → ℂ := fun z => Q.eval z * V z
  have hW : Differentiable ℂ W := by
    intro z
    refine AnalyticAt.differentiableAt ?_
    by_cases hz : z ∈ S
    · have hzS : z ∈ Sf := hSfin.mem_toFinset.2 hz
      have : W = fun y => ((y - z) ^ n z • V y) * ∏ p ∈ Sf.erase z, (y - p) ^ n p := by
        funext y
        simp only [W, hQeval, smul_eq_mul]
        rw [← Finset.mul_prod_erase Sf _ hzS]
        ring
      rw [this]
      exact (hn z).mul (Finset.analyticAt_fun_prod _ fun p _ =>
        (analyticAt_id.sub analyticAt_const).pow _)
    · have hVz : AnalyticAt ℂ V z := not_not.1 hz
      exact (Polynomial.differentiable Q |>.analyticAt z |> fun h => h).mul hVz
  obtain ⟨P, hP⟩ := eq_poly_of_growth hW (R₀ := R) (N := Q.natDegree + m)
    (C := (∑ i ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff i‖) * K) fun z hz => by
      have h1 := norm_eval_le Q (le_trans hR1 hz)
      have h2 := hVbound z hz
      simp only [W, norm_mul]
      calc ‖Q.eval z‖ * ‖V z‖
          ≤ ((∑ i ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff i‖) * ‖z‖ ^ Q.natDegree) *
            (K * ‖z‖ ^ m) := by gcongr
        _ = _ := by ring
  exact ⟨P, Q, hQ, fun z => hP z⟩

end SemialgMoments.ThmE.Analytic
