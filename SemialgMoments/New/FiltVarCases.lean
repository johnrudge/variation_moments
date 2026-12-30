module

public import SemialgMoments.New.FiltVarUpper
public import SemialgMoments.New.FiltVarPolylog
public import SemialgMoments.New.FiltVarMellin
public import SemialgMoments.New.FilteredJets
public import SemialgMoments.New.BranchJump

/-!
# Filtered variation: the statement for a germ, the unconditional cases, the sharp dimension

Advice note of 20 December, §2 and §3.

## The statement

* `piSA n j c`: `c ∈ π 𝒮_{n-1-j}`, with `𝒮_q = 0` for `q < 0`.
* `nilsson T c t = Σ_{(β,j) ∈ T} c_{β,j} t^β (log t)^j`, a finite Nilsson sum (principal branches).
* `FiltVarGerm n z₀ D`: the germ `D` at `z₀` is a finite Nilsson sum whose coefficients satisfy
  `c_{β,j} ∈ π 𝒮_{n-1-j}`.  For `z₀` on the positive real axis this is the expansion "on the
  positive ray at zero" of the note (a finite Nilsson sum is its own continuation down the ray).

## Unconditional cases (the branch difference is computed)

* `filtVar_polyG`: (a) `G = π^k Li_d(t)/t`, the circuit about `1`, `n = k + d`.
* `filtVar_segment`: (b) observable `x`, polynomial density over `ℚ̄` on an interval, `n = 1`;
  the difference is `-2πi p(1/t)/t`, all coefficients in `π ℚ̄`, no logarithm.
* `filtVar_square`: (c) observable `x²` on `(0,1)`, `G = artanh(√t)/√t = Σ t^m/(2m+1)`; the
  circuit about `1` adds `-πi t^{-1/2}`: a multivalued difference, `β = -1/2`.

## The conditional consequence

* `FiltVarFor n P`, `FiltVarHyp n`: filtered variation for a pair `P`, resp. for all pairs in at
  most `n` variables (finite Nilsson differences, every expansion).  A hypothesis: **not proved**.
* `dim_lower_bound`, `min_dim_iff`: under `FiltVarHyp`, the least number of variables realising
  `π^k/(m+1)^d` is exactly `k + d`.
* `filtVarHyp_dim_guard`, `filtVarFor_sharp`: the dimension hypothesis cannot be dropped.

See `FiltVarUnique.lean` for the uniqueness of finite Nilsson expansions (so that "some expansion"
and "every expansion" agree) and `FiltVarMellinRep.lean` for the route through Lemma 10.5.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments.FiltVar

open Complex Filter Topology Set Metric Problem26

/-! ## The statement -/

/-- `c ∈ π 𝒮_{n-1-j}`, where `𝒮_q = 0` for `q < 0`. -/
def piSA (n j : ℕ) (c : ℂ) : Prop :=
  c = 0 ∨ (j < n ∧ ∃ a ∈ saSpan (n - 1 - j), c = (Real.pi : ℂ) * a)

/-- A finite Nilsson sum `Σ c_{β,j} t^β (log t)^j` (principal branches). -/
def nilsson (T : Finset (ℚ × ℕ)) (c : ℚ × ℕ → ℂ) (t : ℂ) : ℂ :=
  ∑ p ∈ T, c p * t ^ ((p.1 : ℚ) : ℂ) * Complex.log t ^ p.2

/-- **Filtered variation for a germ** `D` at `z₀`, in `n` variables: `D` is a finite Nilsson sum
with `c_{β,j} ∈ π 𝒮_{n-1-j}`. -/
def FiltVarGerm (n : ℕ) (z₀ : ℂ) (D : ℂ → ℂ) : Prop :=
  ∃ (T : Finset (ℚ × ℕ)) (c : ℚ × ℕ → ℂ), D =ᶠ[𝓝 z₀] nilsson T c ∧ ∀ p ∈ T, piSA n p.2 (c p)

theorem I_mem_Qbar : Complex.I ∈ KZ.Qbar :=
  mem_algebraicClosure_iff.mpr (Complex.isIntegral_I ℚ).isAlgebraic

theorem pi_pow_mem_saSpan' (k : ℕ) : ((Real.pi : ℂ) ^ k) ∈ saSpan k := by
  rcases k with _ | k
  · simpa using one_mem_saSpan 0
  · exact pi_pow_mem_saSpan k

/-! ## (a) The polylogarithm family -/

/-- The coefficient of `t^{-1} (log t)^j` in the variation of `π^k Li_{j+1}(t)/t`. -/
def polyCoeff (k j : ℕ) : ℂ := -(2 * Real.pi * I) * (Real.pi : ℂ) ^ k / (j.factorial : ℂ)

theorem polyVar_eq_nilsson (k j : ℕ) (t : ℂ) :
    polyVar k j t = nilsson {((-1 : ℚ), j)} (fun _ => polyCoeff k j) t := by
  simp only [nilsson, Finset.sum_singleton, polyVar, polyCoeff]
  have : (((-1 : ℚ) : ℚ) : ℂ) = -1 := by norm_num
  rw [this, Complex.cpow_neg_one]
  rw [div_eq_mul_inv, mul_inv]
  ring

theorem piSA_polyCoeff (k j : ℕ) : piSA (k + (j + 1)) j (polyCoeff k j) := by
  refine Or.inr ⟨by omega, -(2 * I) / (j.factorial : ℂ) * (Real.pi : ℂ) ^ k, ?_, ?_⟩
  · have hidx : k + (j + 1) - 1 - j = k := by omega
    rw [hidx]
    refine qbar_mul_mem_saSpan ?_ (pi_pow_mem_saSpan' k)
    exact div_mem (neg_mem (mul_mem (by exact_mod_cast natCast_mem KZ.Qbar 2) I_mem_Qbar))
      (natCast_mem _ _)
  · rw [polyCoeff]
    ring

/-- **Filtered variation for `G = π^k Li_d(t)/t`** (`d = j + 1`, `n = k + d`), unconditionally:
for every analytic continuation `F` of `G` along the positive circuit about `1` based at
`1 - r ∈ (0,1)`, the difference `γG - G` is `c · t^{-1} (log t)^{d-1}` with
`c = -2πi π^k/(d-1)! ∈ π 𝒮_k = π 𝒮_{n-1-(d-1)}`. -/
theorem filtVar_polyG (k j : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {F : unitInterval → ℂ → ℂ} (hF : Monodromy.IsContinuation (circ r) F)
    (h0 : F 0 =ᶠ[𝓝 (circ r 0)] fun t => (Real.pi : ℂ) ^ k * polyG (j + 1) t) :
    FiltVarGerm (k + (j + 1)) (circ r 1) (fun t => F 1 t - (Real.pi : ℂ) ^ k * polyG (j + 1) t) := by
  refine ⟨{((-1 : ℚ), j)}, fun _ => polyCoeff k j, ?_, fun p _ => ?_⟩
  · filter_upwards [polyG_continuation k j hr0 hr1 hF h0] with t ht
    rw [ht, ← polyVar_eq_nilsson, polyVar]
    ring
  · rw [Finset.mem_singleton] at *
    subst_vars
    exact piSA_polyCoeff k j

/-! ## The conditional consequence: the sharp dimension -/

/-- **Filtered variation for all pairs in at most `n` variables** (advice note §2), restricted to
branch differences that are finite Nilsson sums.  Let `G` be the moment series of the pair,
analytic along `[0, t₀]`, and let `F` be an analytic continuation of `G` along a loop based at
`t₀`.  Whenever `γG - G` is a finite Nilsson sum `Σ c_{β,j} t^β (log t)^j` near `t₀`, its
coefficients lie in `π 𝒮_{n-1-j}`.

`FiltVarFor n P` is the assertion for one pair `P`; `FiltVarHyp n` asserts it for all pairs in at
most `n` variables.  This is a **hypothesis**; it is not proved here. -/
def FiltVarFor (n : ℕ) (P : SemialgPair) : Prop :=
  ∀ (G : ℂ → ℂ) (t₀ : ℝ), 0 < t₀ →
    (∀ x : ℝ, 0 ≤ x → x ≤ t₀ → AnalyticAt ℂ G (x : ℂ)) →
    (∀ᶠ t in 𝓝 (0 : ℂ), HasSum (fun m : ℕ => P.moment m * t ^ m) (G t)) →
  ∀ (γ : unitInterval → ℂ) (F : unitInterval → ℂ → ℂ), Continuous γ →
    γ 0 = (t₀ : ℂ) → γ 1 = (t₀ : ℂ) → Monodromy.IsContinuation γ F → F 0 =ᶠ[𝓝 (t₀ : ℂ)] G →
  ∀ (T : Finset (ℚ × ℕ)) (c : ℚ × ℕ → ℂ),
    (fun t => F 1 t - G t) =ᶠ[𝓝 (t₀ : ℂ)] nilsson T c → ∀ p ∈ T, piSA n p.2 (c p)

/-- Filtered variation for all pairs in at most `n` variables.  **Hypothesis, not proved.** -/
def FiltVarHyp (n : ℕ) : Prop := ∀ P : SemialgPair, (∀ i, P.N i ≤ n) → FiltVarFor n P

theorem polyCoeff_ne_zero (k j : ℕ) : polyCoeff k j ≠ 0 := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have hfac : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  unfold polyCoeff
  refine div_ne_zero (mul_ne_zero (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero two_ne_zero hpi)
    I_ne_zero)) (pow_ne_zero _ hpi)) hfac

/-- The moment series of a pair with moments `π^k/(m+1)^d`. -/
theorem hasSum_moment_polyG {P : SemialgPair} {k d : ℕ}
    (hm : ∀ m : ℕ, P.moment m = (Real.pi : ℂ) ^ k / ((m : ℂ) + 1) ^ d) {t : ℂ} (ht : ‖t‖ < 1) :
    HasSum (fun m : ℕ => P.moment m * t ^ m) ((Real.pi : ℂ) ^ k * polyG d t) := by
  have h := ((summable_polyG d ht).hasSum).mul_left ((Real.pi : ℂ) ^ k)
  convert h using 1
  · funext m
    rw [hm]
    ring
  · rfl

/-- **The lower bound, conditional on filtered variation.**  If filtered variation holds in `n`
variables, a pair in at most `n` variables with moments `π^k/(m+1)^d` (`d = j + 1`) has
`k + d ≤ n`. -/
theorem dim_lower_bound_of_filtVarFor {n k j : ℕ} (P : SemialgPair) (hFV : FiltVarFor n P)
    (hm : ∀ m : ℕ, P.moment m = (Real.pi : ℂ) ^ k / ((m : ℂ) + 1) ^ (j + 1)) :
    k + (j + 1) ≤ n := by
  have hr0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hr1 : (1 / 2 : ℝ) < 1 := by norm_num
  obtain ⟨F, hF, hF0⟩ := exists_continuation_polyG k j hr0 hr1
  have hbase : circ (1 / 2) 0 = ((1 / 2 : ℝ) : ℂ) := by rw [circ_zero]; push_cast; norm_num
  have hbase1 : circ (1 / 2) 1 = ((1 / 2 : ℝ) : ℂ) := by rw [circ_one]; push_cast; norm_num
  have hend := polyG_continuation k j hr0 hr1 hF hF0
  rw [hbase] at hF0
  rw [hbase1] at hend
  have key := hFV (fun t => (Real.pi : ℂ) ^ k * polyG (j + 1) t) (1 / 2) hr0
    (fun x hx0 hx1 => analyticAt_const.mul (analyticAt_polyG (j + 1) (by
      rw [Complex.norm_real, Real.norm_of_nonneg hx0]; linarith)))
    (by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (zero_lt_one' ℝ))] with t ht
      exact hasSum_moment_polyG hm (mem_ball_zero_iff.1 ht))
    (circ (1 / 2)) F (continuous_circ _) hbase hbase1 hF hF0
    {((-1 : ℚ), j)} (fun _ => polyCoeff k j)
    (by
      filter_upwards [hend] with t ht
      rw [ht, ← polyVar_eq_nilsson, polyVar]
      ring)
    ((-1 : ℚ), j) (Finset.mem_singleton_self _)
  rcases key with h0 | ⟨hjn, a, ha, hca⟩
  · exact absurd h0 (polyCoeff_ne_zero k j)
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · omega
    · have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
      have hfac : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
      have h2 : (Real.pi : ℂ) ^ k = (I * (j.factorial : ℂ) / 2) * a := by
        have h3 : (Real.pi : ℂ) * a = -(2 * Real.pi * I) * (Real.pi : ℂ) ^ k / (j.factorial : ℂ) :=
          hca.symm
        have h4 : a = -(2 * I) * (Real.pi : ℂ) ^ k / (j.factorial : ℂ) := by
          apply mul_left_cancel₀ hpi
          rw [h3]
          ring
        rw [h4]
        field_simp
        rw [I_sq]
        ring
      have hmem : (Real.pi : ℂ) ^ k ∈ saSpan (n - 1 - j) := by
        rw [h2]
        refine qbar_mul_mem_saSpan ?_ ha
        exact div_mem (mul_mem I_mem_Qbar (natCast_mem _ _))
          (by exact_mod_cast natCast_mem KZ.Qbar 2)
      have := (pi_pow_mem_saSpan_iff hk).1 hmem
      omega

theorem dim_lower_bound {n k j : ℕ} (hFV : FiltVarHyp n) (P : SemialgPair)
    (hN : ∀ i, P.N i ≤ n)
    (hm : ∀ m : ℕ, P.moment m = (Real.pi : ℂ) ^ k / ((m : ℂ) + 1) ^ (j + 1)) :
    k + (j + 1) ≤ n :=
  dim_lower_bound_of_filtVarFor P (hFV P hN) hm

/-- **The sharp dimension, conditional on filtered variation.**  If filtered variation holds in
every dimension, then `π^k/(m+1)^d` (`d ≥ 1`) is the moment sequence of a semialgebraic pair over
`ℝ_alg` in at most `n` variables if and only if `k + d ≤ n`.  The "if" direction is unconditional
(`exists_polyPair_pi_pow_div'`), with unit density and a polynomial observable. -/
theorem min_dim_iff (hFV : ∀ n, FiltVarHyp n) (k : ℕ) {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    (∃ P : SemialgPair, (∀ i, P.N i ≤ n) ∧
      ∀ m : ℕ, P.moment m = (Real.pi : ℂ) ^ k / ((m : ℂ) + 1) ^ d) ↔ k + d ≤ n := by
  obtain ⟨j, rfl⟩ : ∃ j, d = j + 1 := ⟨d - 1, by omega⟩
  constructor
  · rintro ⟨P, hN, hm⟩
    exact dim_lower_bound (hFV n) P hN hm
  · intro h
    obtain ⟨P, hN, -, hm⟩ := exists_polyPair_pi_pow_div' k hd
    exact ⟨P, fun i => by rw [hN i]; exact h, hm⟩

/-- **Guard: the dimension hypothesis in `FiltVarHyp` cannot be dropped.**  The conclusion of
filtered variation in `n` variables fails for some pair (in `n + 1` variables): the pair of
`exists_polyPair_pi_pow_div'` with `k = 0`, `d = n + 1`. -/
theorem filtVarHyp_dim_guard (n : ℕ) : ¬ ∀ P : SemialgPair, FiltVarFor n P := by
  intro h
  obtain ⟨P, -, -, hm⟩ := exists_polyPair_pi_pow_div' 0 (d := n + 1) (by omega)
  have := dim_lower_bound_of_filtVarFor (k := 0) (j := n) P (h P) hm
  omega

/-- **Guard: the bound `π 𝒮_{n-1-j}` cannot be lowered to `π 𝒮_{n-2-j}`**: the conclusion of
filtered variation in `n` variables fails, for a pair in exactly `n + 1` variables with unit
density and polynomial observable, although it holds in `n + 1` variables for the same germ
(`filtVar_polyG`). -/
theorem filtVarFor_sharp (k j : ℕ) :
    ∃ P : SemialgPair, (∀ i, P.N i = k + (j + 1)) ∧ P.IsPolyData ∧
      ∀ n, FiltVarFor n P → k + (j + 1) ≤ n := by
  obtain ⟨P, hN, hP, hm⟩ := exists_polyPair_pi_pow_div' k (d := j + 1) (by omega)
  exact ⟨P, hN, hP, fun n h => dim_lower_bound_of_filtVarFor P h hm⟩

/-! ## (b) One variable: polynomial density on an interval, observable `x`

In the variable `a = 1/t`, the moment series of the density `p(x) dx` on `[x₀, x₁]` with
observable `x` is `G(t) = Σ M_m t^m = ∫ p(x) dx/(1 - tx) = a · segCauchy p x₀ x₁ a`
(`Branch.segCauchy`, `New/BranchJump.lean`). -/

open Branch in
/-- Germ form of `Branch.continuation_eq_sub_jump`: the continuation across the segment differs
from the fixed contour integral by `-2πi p(a)` near the endpoint of the path. -/
theorem segCauchy_continuation_germ (p : Polynomial ℂ) (x₀ x₁ : ℝ) {γ : unitInterval → ℂ}
    (hγc : Continuous γ) (hγ : ∀ t, γ t ∈ segDom x₀ x₁) {F : unitInterval → ℂ → ℂ}
    (hF : Monodromy.IsContinuation γ F) (hstart : 0 < (γ 0).im)
    (h0 : F 0 =ᶠ[𝓝 (γ 0)] segCauchy p x₀ x₁) (hend : (γ 1).im < 0) :
    F 1 =ᶠ[𝓝 (γ 1)] fun a => segCauchy p x₀ x₁ a - 2 * Real.pi * I * p.eval a := by
  have hup : IsOpen {a : ℂ | 0 < a.im} := isOpen_lt continuous_const Complex.continuous_im
  have hlo : IsOpen {a : ℂ | a.im < 0} := isOpen_lt Complex.continuous_im continuous_const
  have heq0 : F 0 =ᶠ[𝓝 (γ 0)] segCont p x₀ x₁ := by
    refine h0.trans ?_
    filter_upwards [hup.mem_nhds hstart] with a ha
    exact (segCont_eq_of_im_pos p x₀ x₁ ha).symm
  have hall := Monodromy.IsContinuation.eventuallyEq hγc hF
    (isContinuation_segCont p x₀ x₁ hγ) heq0 1
  refine hall.trans ?_
  filter_upwards [hlo.mem_nhds hend] with a ha
  exact segCont_eq_of_im_neg p x₀ x₁ ha

/-- The exponents `-(i+1)`, `i ≤ deg p`, with no logarithm. -/
def segT (p : Polynomial ℂ) : Finset (ℚ × ℕ) :=
  (Finset.range (p.natDegree + 1)).image fun i : ℕ => ((-((i : ℚ) + 1)), 0)

/-- The coefficient of `t^{-(i+1)}`: `-2πi p_i`. -/
def segC (p : Polynomial ℂ) (q : ℚ × ℕ) : ℂ :=
  -(2 * Real.pi * I) * p.coeff ((-q.1 - 1).num.toNat)

theorem nilsson_seg (p : Polynomial ℂ) (t : ℂ) :
    nilsson (segT p) (segC p) t = t⁻¹ * (-(2 * Real.pi * I) * p.eval t⁻¹) := by
  have hinj : Set.InjOn (fun i : ℕ => ((-((i : ℚ) + 1)), 0))
      (Finset.range (p.natDegree + 1) : Set ℕ) := by
    intro i _ i' _ h
    simp only [Prod.mk.injEq, neg_inj, add_left_inj, Nat.cast_inj, and_true] at h
    exact h
  rw [nilsson, segT, Finset.sum_image hinj, Polynomial.eval_eq_sum_range, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hidx : (-(-((i : ℚ) + 1)) - 1).num.toNat = i := by
    have : (-(-((i : ℚ) + 1)) - 1) = ((i : ℕ) : ℚ) := by ring
    rw [this, Rat.num_natCast, Int.toNat_natCast]
  have hexp : ((-((i : ℚ) + 1) : ℚ) : ℂ) = -(((i + 1 : ℕ)) : ℂ) := by push_cast; ring
  simp only [segC, hidx, pow_zero, mul_one]
  rw [hexp, Complex.cpow_neg, Complex.cpow_natCast, inv_pow, pow_succ]
  ring

open Branch in
/-- **Filtered variation in one variable** (`n = 1`), unconditionally, for the observable `x` and
a polynomial density with algebraic coefficients on an interval: in the variable `t = 1/a` the
difference of the two branches at the end of a path crossing the cut is
`Σ_i (-2πi p_i) t^{-(i+1)}`: no logarithm, and every coefficient in `π ℚ̄ = π 𝒮_0`. -/
theorem filtVar_segment (p : Polynomial ℂ) (hp : ∀ i, p.coeff i ∈ KZ.Qbar) (x₀ x₁ : ℝ)
    {γ : unitInterval → ℂ} (hγc : Continuous γ) (hγ : ∀ t, γ t ∈ segDom x₀ x₁)
    {F : unitInterval → ℂ → ℂ} (hF : Monodromy.IsContinuation γ F) (hstart : 0 < (γ 0).im)
    (h0 : F 0 =ᶠ[𝓝 (γ 0)] segCauchy p x₀ x₁) (hend : (γ 1).im < 0) :
    FiltVarGerm 1 (γ 1)⁻¹ (fun t => t⁻¹ * (F 1 t⁻¹ - segCauchy p x₀ x₁ t⁻¹)) := by
  have hne : γ 1 ≠ 0 := fun h => by rw [h] at hend; simp at hend
  have hgerm := segCauchy_continuation_germ p x₀ x₁ hγc hγ hF hstart h0 hend
  have htend : Tendsto (fun t : ℂ => t⁻¹) (𝓝 (γ 1)⁻¹) (𝓝 (γ 1)) := by
    have := (continuousAt_inv₀ (inv_ne_zero hne)).tendsto
    rwa [inv_inv] at this
  refine ⟨segT p, segC p, ?_, fun q hq => ?_⟩
  · filter_upwards [htend.eventually hgerm] with t ht
    rw [nilsson_seg, ht]
    ring
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hq
    refine Or.inr ⟨by norm_num, -(2 * I) * p.coeff ((-(-((i : ℚ) + 1)) - 1).num.toNat), ?_, ?_⟩
    · exact qbar_mem_saSpan (mul_mem (neg_mem (mul_mem
        (by exact_mod_cast natCast_mem KZ.Qbar 2) I_mem_Qbar)) (hp _)) _
    · simp only [segC]
      ring

/-! ## (c) The observable `x²` on `(0,1)`: a multivalued difference

`M_m = ∫₀¹ x^{2m} dx = 1/(2m+1)`, `G(t) = Σ t^m/(2m+1) = artanh(√t)/√t`. -/

/-- The principal square root. -/
def csq (t : ℂ) : ℂ := exp (Complex.log t / 2)

theorem csq_ne_zero (t : ℂ) : csq t ≠ 0 := exp_ne_zero _

theorem csq_sq {t : ℂ} (ht : t ≠ 0) : csq t ^ 2 = t := by
  rw [csq, ← exp_nat_mul]
  push_cast
  rw [mul_div_cancel₀ _ (two_ne_zero' ℂ), exp_log ht]

theorem csq_re_pos {t : ℂ} (ht : t ∈ slitPlane) : 0 < (csq t).re := by
  have h1 := (mem_slitPlane_iff_arg.1 ht).1
  have h2 : t.arg < Real.pi := lt_of_le_of_ne (arg_le_pi t) h1
  have h3 := neg_pi_lt_arg t
  rw [csq, exp_re]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
  have him : (Complex.log t / 2).im = t.arg / 2 := by
    rw [Complex.div_ofNat_im, Complex.log_im]
  rw [him]
  constructor <;> linarith

theorem analyticAt_csq {t : ℂ} (ht : t ∈ slitPlane) : AnalyticAt ℂ csq t :=
  ((analyticAt_clog ht).div_const).cexp'

theorem cpow_neg_half {t : ℂ} (ht : t ≠ 0) : t ^ (((-1 / 2 : ℚ)) : ℂ) = (csq t)⁻¹ := by
  have h : (((-1 / 2 : ℚ)) : ℂ) = -(1 / 2) := by push_cast; ring
  rw [h, Complex.cpow_def_of_ne_zero ht, csq, ← Complex.exp_neg]
  congr 1
  ring

/-- `G(t) = Σ t^m/(2m+1)`, the moment series of `x²` on `(0,1)`. -/
def sqG (t : ℂ) : ℂ := ∑' m : ℕ, t ^ m / (2 * (m : ℂ) + 1)

/-- `Σ t^m/(2m+1) = (2 log(1 + √t) - log(1 - t))/(2√t)`. -/
theorem sqG_eq {t : ℂ} (ht : t ∈ slitPlane) (ht1 : ‖t‖ < 1) :
    sqG t = (2 * Complex.log (1 + csq t) - Complex.log (1 - t)) / (2 * csq t) := by
  have ht0 := slitPlane_ne_zero ht
  set s := csq t with hs
  have hs0 : s ≠ 0 := csq_ne_zero t
  have hs2 : s ^ 2 = t := csq_sq ht0
  have hsn : ‖s‖ < 1 := by
    refine lt_of_pow_lt_pow_left₀ 2 zero_le_one ?_
    rw [one_pow, ← norm_pow, hs2]
    exact ht1
  have hsn' : ‖-s‖ < 1 := by rwa [norm_neg]
  have hp := Complex.hasSum_taylorSeries_neg_log' hsn
  have hm := Complex.hasSum_taylorSeries_neg_log' hsn'
  have hd := hp.sub hm
  set f : ℕ → ℂ := fun n => s ^ (n + 1) / ((n : ℂ) + 1) - (-s) ^ (n + 1) / ((n : ℂ) + 1) with hf
  have hinj : Function.Injective (fun m : ℕ => 2 * m) := mul_right_injective₀ two_ne_zero
  have hodd : ∀ n : ℕ, n ∉ Set.range (fun m : ℕ => 2 * m) → f n = 0 := by
    intro n hn
    have hno : Odd n := by
      rw [← Nat.not_even_iff_odd]
      rintro ⟨r, hr⟩
      exact hn ⟨r, by simp only; omega⟩
    have hev : Even (n + 1) := hno.add_one
    simp only [hf, hev.neg_pow, sub_self]
  have hsum2 : HasSum (fun m : ℕ => f (2 * m))
      (-Complex.log (1 - s) - -Complex.log (1 - -s)) := (hinj.hasSum_iff hodd).2 hd
  have hsum3 := hsum2.div_const (2 * s)
  have hterm : (fun m : ℕ => f (2 * m) / (2 * s)) = fun m : ℕ => t ^ m / (2 * (m : ℂ) + 1) := by
    funext m
    have ho : Odd (2 * m + 1) := odd_two_mul_add_one m
    have hc : (2 * (m : ℂ) + 1) ≠ 0 := by
      have : (2 * (m : ℂ) + 1) = ((2 * m + 1 : ℕ) : ℂ) := by push_cast; ring
      rw [this]
      exact Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
    simp only [hf, ho.neg_pow]
    rw [← hs2, ← pow_mul, pow_succ]
    push_cast
    field_simp
    ring
  rw [hterm] at hsum3
  rw [sqG, hsum3.tsum_eq]
  have hre : |s.re| < 1 := (abs_re_le_norm s).trans_lt hsn
  have ha1 : |(1 - s).arg| < Real.pi / 2 :=
    abs_arg_lt_pi_div_two_iff.2 (Or.inl (by simp only [sub_re, one_re]; linarith [(abs_lt.1 hre).2]))
  have ha2 : |(1 + s).arg| < Real.pi / 2 :=
    abs_arg_lt_pi_div_two_iff.2 (Or.inl (by simp only [add_re, one_re]; linarith [(abs_lt.1 hre).1]))
  have hne1 : 1 - s ≠ 0 := fun h => by
    have : s = 1 := (sub_eq_zero.1 h).symm
    rw [this, norm_one] at hsn
    exact lt_irrefl _ hsn
  have hne2 : 1 + s ≠ 0 := fun h => by
    have : s = -1 := by linear_combination h
    rw [this, norm_neg, norm_one] at hsn
    exact lt_irrefl _ hsn
  have hlog : Complex.log ((1 - s) * (1 + s)) = Complex.log (1 - s) + Complex.log (1 + s) := by
    refine Complex.log_mul hne1 hne2 ?_
    have := abs_lt.1 ha1
    have := abs_lt.1 ha2
    constructor <;> linarith
  have hprod : (1 - s) * (1 + s) = 1 - t := by rw [← hs2]; ring
  rw [hprod] at hlog
  rw [hlog, sub_neg_eq_add]
  congr 1
  ring_nf

theorem circ_mem_slitPlane {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (s : unitInterval) :
    circ r s ∈ slitPlane := by
  refine Or.inl ?_
  have h : (circ r s).re = 1 - r * Real.cos (2 * Real.pi * (s : ℝ)) := by
    simp [circ, exp_re]
  rw [h]
  nlinarith [Real.cos_le_one (2 * Real.pi * (s : ℝ))]

/-- **The variation of `artanh(√t)/√t` about `t = 1`**: every analytic continuation of
`G = Σ t^m/(2m+1)` along the positive circuit about `1` based at `1 - r ∈ (0,1)` ends with the
germ `G(t) - πi/√t`. -/
theorem sqG_continuation {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {F : unitInterval → ℂ → ℂ} (hF : Monodromy.IsContinuation (circ r) F)
    (h0 : F 0 =ᶠ[𝓝 (circ r 0)] sqG) :
    F 1 =ᶠ[𝓝 (circ r 1)] fun t => sqG t - Real.pi * I / csq t := by
  have hA : ∀ s, AnalyticAt ℂ (fun t : ℂ => 2 * Complex.log (1 + csq t) / (2 * csq t))
      (circ r s) := fun s => by
    have hsl := circ_mem_slitPlane hr0 hr1 s
    have h1 : AnalyticAt ℂ (fun t : ℂ => Complex.log (1 + csq t)) (circ r s) :=
      (analyticAt_const.add (analyticAt_csq hsl)).clog
        (Or.inl (by
          show 0 < (1 + csq (circ r s)).re
          rw [add_re, one_re]; linarith [csq_re_pos hsl]))
    exact (analyticAt_const.mul h1).div (analyticAt_const.mul (analyticAt_csq hsl))
      (mul_ne_zero two_ne_zero (csq_ne_zero _))
  have hB : ∀ s, AnalyticAt ℂ (fun t : ℂ => -1 / (2 * csq t)) (circ r s) := fun s =>
    analyticAt_const.div (analyticAt_const.mul (analyticAt_csq (circ_mem_slitPlane hr0 hr1 s)))
      (mul_ne_zero two_ne_zero (csq_ne_zero _))
  have hcont := isContinuation_add hA (isContinuation_mul hB (isContinuation_logLift hr0))
  have hbase : (1 : ℂ) - r ∈ slitPlane ∩ ball (0 : ℂ) 1 := by
    have h : (1 : ℂ) - r = ((1 - r : ℝ) : ℂ) := by push_cast; ring
    rw [h]
    refine ⟨Or.inl (by simpa using hr1), ?_⟩
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  have hev : ∀ᶠ t in 𝓝 ((1 : ℂ) - r), t ∈ slitPlane ∩ ball (0 : ℂ) 1 :=
    (isOpen_slitPlane.inter isOpen_ball).mem_nhds hbase
  have hev2 := eventually_log_mem hr0 hr1
  have hstart : F 0 =ᶠ[𝓝 (circ r 0)] fun t =>
      2 * Complex.log (1 + csq t) / (2 * csq t) + -1 / (2 * csq t) * logLift r 0 t := by
    refine h0.trans ?_
    rw [circ_zero]
    filter_upwards [hev, hev2] with t ht ht2
    rw [logLift_zero hr0 (slitPlane_ne_zero ht2.2), sqG_eq ht.1 (mem_ball_zero_iff.1 ht.2)]
    have := csq_ne_zero t
    field_simp
    ring
  have hall := Monodromy.IsContinuation.eventuallyEq (continuous_circ r) hF hcont hstart 1
  refine hall.trans ?_
  rw [circ_one]
  filter_upwards [hev, hev2] with t ht ht2
  show 2 * Complex.log (1 + csq t) / (2 * csq t) + -1 / (2 * csq t) * logLift r 1 t = _
  rw [logLift_one hr0 (slitPlane_ne_zero ht2.2), sqG_eq ht.1 (mem_ball_zero_iff.1 ht.2)]
  have := csq_ne_zero t
  field_simp
  ring

/-- **Filtered variation for `x²` on `(0,1)`** (`n = 1`), unconditionally: the difference
`γG - G` is `-πi · t^{-1/2}`, a multivalued function with exponent `β = -1/2`, no logarithm, and
coefficient `-πi ∈ π ℚ̄ = π 𝒮_0`. -/
theorem filtVar_square {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {F : unitInterval → ℂ → ℂ} (hF : Monodromy.IsContinuation (circ r) F)
    (h0 : F 0 =ᶠ[𝓝 (circ r 0)] sqG) :
    FiltVarGerm 1 (circ r 1) (fun t => F 1 t - sqG t) := by
  refine ⟨{((-1 / 2 : ℚ), 0)}, fun _ => -(Real.pi * I), ?_, fun p hp => ?_⟩
  · have hne : ∀ᶠ t in 𝓝 (circ r 1), t ≠ 0 :=
      (continuousAt_id (x := circ r 1)).eventually_ne (circ_ne_zero hr0 hr1 1)
    filter_upwards [sqG_continuation hr0 hr1 hF h0, hne] with t ht ht0
    simp only [nilsson, Finset.sum_singleton, pow_zero, mul_one]
    rw [ht, cpow_neg_half ht0]
    ring
  · rw [Finset.mem_singleton.1 hp]
    exact Or.inr ⟨by norm_num, -I, qbar_mem_saSpan (neg_mem I_mem_Qbar) _, by ring⟩

/-- The pair behind (c): observable `x²`, unit density on `(0,1)`, moments `1/(2m+1)`; so `sqG`
is its moment series. -/
theorem oneTerm_square :
    OneTerm 1 (fun x : Fin 1 → ℝ => ((x 0 : ℝ) : ℂ) ^ 2) (fun x => unitInd (x 0))
      (fun m => 1 / (2 * (m : ℂ) + 1)) where
  sa_f := by sadef
  sa_g := by unfold unitInd; sadef
  integrable := fun m => by
    have h := (BranchCandidate.lift_one (integrable_pow_mul_unitInd (2 * m))).1
    refine h.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [pow_mul]
  moment := fun m => by
    have h := (BranchCandidate.lift_one (integrable_pow_mul_unitInd (2 * m))).2
    rw [integral_pow_mul_unitInd] at h
    rw [← show (∫ x : Fin 1 → ℝ, ((x 0 : ℝ) : ℂ) ^ (2 * m) * unitInd (x 0))
        = ∫ x : Fin 1 → ℝ, (((x 0 : ℝ) : ℂ) ^ 2) ^ m * unitInd (x 0) from by
      simp only [pow_mul], h]
    push_cast
    rfl

end SemialgMoments.FiltVar
