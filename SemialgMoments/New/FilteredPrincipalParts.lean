module

public import SemialgMoments.New.FilteredPeel
public import SemialgMoments.New.SurveyStatements

/-!
# The filtered principal parts lemma: the theorem

`[w^{-j}] ∫ r^w g ∈ 𝒮_{N-j}` for `j ≥ 1`, under the hypotheses of the Mellin theorem, in `N`
variables.  This file states the lemma in final form and proves it, with no hypothesis left.

* `filtered_principal_parts` — **the lemma, all coefficients at once.**  The continuation
  `A = F/D` of `w ↦ ∫ r^w g` (`F` analytic on `(0,∞)`, `D ∈ ℚ[w]`, `D(0) ≠ 0`) has the
  expansion `A(w) ~ Σ_{i ≥ 0} c_i w^{i-N}` at `0+`, to every order, with `c_i ∈ 𝒮_i`.
  So the pole has order at most `N` (the convention `𝒮_d = 0` for `d < 0`), the
  coefficient of `w^{-j}` is `c_{N-j} ∈ 𝒮_{N-j}`, and more generally the coefficient of
  `w^k` lies in `𝒮_{N+k}` for every integer `k`.
* `filteredPrincipalParts` — the same in the form of a limit, for any analytic continuation `A`:
  if `w^j A(w) → L` as `w → 0+` then `L ∈ 𝒮_{N-j}`, and `L = 0` if `j > N`.
* `filteredPrincipalParts_of_monomialReduction` — the same with the monomial reduction
  (`MonomialReduction N`, i.e. rectilinearisation) as an explicit hypothesis.  That hypothesis
  is a theorem, `monomialReduction`, because the vendored cube library proves
  rectilinearisation (`Rect.complete`).
* `not_filteredPrincipalPartsStatement` — the earlier encoding
  `FilteredPrincipalPartsStatement` (in `SurveyStatements.lean`) is **false**: it omits the
  hypothesis that `r` and `g` are semialgebraic.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments

open Polynomial Asymptotics Filter Topology Set MeasureTheory
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Geo
open Problem26.ThmZ

/-! ## Uniqueness of jets -/

lemma pow_isBigO_pow_real {i K : ℕ} (h : i ≤ K) :
    (fun w : ℝ => w ^ K) =O[𝓝[>] 0] (fun w : ℝ => w ^ i) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with w hw
  rw [norm_pow, norm_pow, Real.norm_eq_abs, abs_of_pos hw.1, one_mul]
  exact pow_le_pow_of_le_one hw.1.le hw.2.le h

/-- A polynomial which is `O(w^m)` at `0+` has no coefficients below degree `m`. -/
lemma coeff_eq_zero_of_isBigO {p : ℂ[X]} {m : ℕ}
    (h : (fun w : ℝ => p.eval (w : ℂ)) =O[𝓝[>] 0] (fun w : ℝ => w ^ m)) :
    ∀ i < m, p.coeff i = 0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    have hdvd : X ^ i ∣ p := by
      rw [X_pow_dvd_iff]
      exact fun d hd => ih d hd (hd.trans hi)
    obtain ⟨r, rfl⟩ := hdvd
    have hci : (X ^ i * r).coeff i = r.coeff 0 := by
      have := coeff_X_pow_mul r i 0
      simpa using this
    rw [hci, coeff_zero_eq_eval_zero]
    obtain ⟨C, hC⟩ := (h.trans (pow_isBigO_pow_real (Nat.succ_le_of_lt hi))).bound
    have hlim : Tendsto (fun w : ℝ => r.eval (w : ℂ)) (𝓝[>] 0) (𝓝 (r.eval 0)) := by
      have : Tendsto (fun w : ℝ => r.eval (w : ℂ)) (𝓝 0) (𝓝 (r.eval ((0:ℝ) : ℂ))) :=
        (r.continuous.comp Complex.continuous_ofReal).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    have hzero : Tendsto (fun w : ℝ => r.eval (w : ℂ)) (𝓝[>] 0) (𝓝 0) := by
      have hCw : Tendsto (fun w : ℝ => C * w) (𝓝[>] 0) (𝓝 0) := by
        have : Tendsto (fun w : ℝ => C * w) (𝓝 0) (𝓝 (C * 0)) :=
          (continuous_const.mul continuous_id).tendsto 0
        simpa using this.mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' ?_ hCw
      filter_upwards [hC, self_mem_nhdsWithin] with w hw hpos
      have hw0 : (0:ℝ) < w := hpos
      rw [eval_mul, eval_pow, eval_X, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hw0, Real.norm_eq_abs, abs_of_pos (pow_pos hw0 _), pow_succ] at hw
      have hwi : 0 < w ^ i := pow_pos hw0 i
      have : w ^ i * ‖r.eval (w : ℂ)‖ ≤ w ^ i * (C * w) := by linarith [hw]
      exact le_of_mul_le_mul_left this hwi
    exact tendsto_nhds_unique hlim hzero

/-- Graded jets have a single coefficient sequence. -/
theorem FiltJets.exists_coeff {G : ℝ → ℂ} (hG : FiltJets G) :
    ∃ c : ℕ → ℂ, (∀ i, c i ∈ saSpan i) ∧ ∀ K : ℕ,
      (fun w : ℝ => G w - ∑ i ∈ Finset.range K, c i * (w : ℂ) ^ i) =O[𝓝[>] 0]
        (fun w : ℝ => w ^ K) := by
  choose q hq hO using hG
  refine ⟨fun i => (q (i + 1)).coeff i, fun i => hq (i + 1) i, fun K => ?_⟩
  have hco : ∀ i < K, (q K).coeff i = (q (i + 1)).coeff i := by
    intro i hi
    have h1 : (fun w : ℝ => (q K - q (i + 1)).eval (w : ℂ)) =O[𝓝[>] 0]
        (fun w : ℝ => w ^ (i + 1)) := by
      have := (hO (i + 1)).sub ((hO K).trans (pow_isBigO_pow_real (Nat.succ_le_of_lt hi)))
      refine this.congr' (Eventually.of_forall fun w => ?_) EventuallyEq.rfl
      simp only [eval_sub]; ring
    have := coeff_eq_zero_of_isBigO h1 i (Nat.lt_succ_self i)
    rw [coeff_sub, sub_eq_zero] at this
    exact this
  have h2 := (hO K).add (sub_truncP_isBigO (q K) K)
  refine h2.congr' (Eventually.of_forall fun w => ?_) EventuallyEq.rfl
  have : (truncP K (q K)).eval (w : ℂ) =
      ∑ i ∈ Finset.range K, (q (i + 1)).coeff i * (w : ℂ) ^ i := by
    simp only [truncP, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    exact Finset.sum_congr rfl fun i hi => by rw [hco i (Finset.mem_range.mp hi)]
  simp only [eval_sub, this]
  ring

/-- **Reading a `FiltRep`.**  The continuation `F/D` of `I` has the expansion
`Σ_{i ≥ 0} c_i w^{i-d}` at `0+` with `c_i ∈ 𝒮_i`. -/
theorem FiltRep.laurent {d : ℕ} {w₀ : ℝ} {I : ℝ → ℂ} (h : FiltRep d w₀ I) :
    ∃ (D : ℚ[X]) (F : ℝ → ℂ) (c : ℕ → ℂ), D.coeff 0 ≠ 0 ∧ AnalyticOnNhd ℝ F (Ioi 0) ∧
      (∀ w, w₀ ≤ w → (D.map (algebraMap ℚ ℂ)).eval (w : ℂ) * I w = F w) ∧
      (∀ i, c i ∈ saSpan i) ∧
      ∀ K : ℕ, (fun w : ℝ => (w : ℂ) ^ d * (F w / (D.map (algebraMap ℚ ℂ)).eval (w : ℂ))
          - ∑ i ∈ Finset.range K, c i * (w : ℂ) ^ i) =O[𝓝[>] 0] (fun w : ℝ => w ^ K) := by
  obtain ⟨D, F, hD, hFa, hFj, hDF⟩ := h
  have hne : ∀ᶠ w : ℝ in 𝓝[>] (0:ℝ), (D.map (algebraMap ℚ ℂ)).eval (w : ℂ) ≠ 0 := by
    have hlim : Tendsto (fun w : ℝ => (D.map (algebraMap ℚ ℂ)).eval (w : ℂ)) (𝓝[>] 0)
        (𝓝 ((D.map (algebraMap ℚ ℂ)).eval ((0:ℝ) : ℂ))) :=
      (((D.map (algebraMap ℚ ℂ)).continuous.comp Complex.continuous_ofReal).tendsto 0).mono_left
        nhdsWithin_le_nhds
    refine hlim.eventually_ne ?_
    have : (D.map (algebraMap ℚ ℂ)).eval ((0:ℝ) : ℂ) = ((D.coeff 0 : ℚ) : ℂ) := by
      rw [Complex.ofReal_zero, ← coeff_zero_eq_eval_zero, coeff_map]; rfl
    rw [this]
    exact_mod_cast hD
  have hj : FiltJets (fun w : ℝ => (w : ℂ) ^ d * (F w / (D.map (algebraMap ℚ ℂ)).eval (w : ℂ))) :=
    FiltJets.div_rat hD hFj (by
      filter_upwards [hne] with w hw
      field_simp)
  obtain ⟨c, hc, hcO⟩ := hj.exists_coeff
  exact ⟨D, F, c, hD, hFa, hDF, hc, hcO⟩

/-! ## The lemma -/

/-- **The filtered principal parts lemma.**  Let `t ≥ 0` be bounded and `g` complex,
both semialgebraic (over `ℚ`, equivalently over the real algebraic numbers) on `ℝ^N`, with
`t^{w₀} g` integrable for some `w₀ > 0`.  Then `w ↦ ∫ t^w g` continues from `[w₀, ∞)` to
`A = F/D` with `F` analytic on `(0, ∞)` and `D ∈ ℚ[w]`, `D(0) ≠ 0`, and

`A(w) = Σ_{i < K} c_i w^{i-N} + O(w^{K-N})` as `w → 0+`, for every `K`, with `c_i ∈ 𝒮_i`.

Thus the coefficient of `w^{-j}` is `c_{N-j} ∈ 𝒮_{N-j}` for `1 ≤ j ≤ N`, there is no term
`w^{-j}` with `j > N`, and the coefficient of `w^k` is in `𝒮_{N+k}` for `k ≥ 0` as well. -/
theorem filtered_principal_parts {N : ℕ} (t : (Fin N → ℝ) → ℝ) (g : (Fin N → ℝ) → ℂ)
    (C w₀ : ℝ) (ht : SA ∅ t) (hg : SA ∅ g) (htC : ∀ u, 0 ≤ t u ∧ t u ≤ C) (hw₀ : 0 < w₀)
    (hint : Integrable (fun u => t u ^ w₀ * ‖g u‖)) :
    ∃ (D : ℚ[X]) (F : ℝ → ℂ) (c : ℕ → ℂ), D.coeff 0 ≠ 0 ∧ AnalyticOnNhd ℝ F (Ioi 0) ∧
      (∀ w, w₀ ≤ w →
        (D.map (algebraMap ℚ ℂ)).eval (w : ℂ) * (∫ u, ((t u ^ w : ℝ) : ℂ) * g u) = F w) ∧
      (∀ i, c i ∈ saSpan i) ∧
      ∀ K : ℕ, (fun w : ℝ => (w : ℂ) ^ N * (F w / (D.map (algebraMap ℚ ℂ)).eval (w : ℂ))
          - ∑ i ∈ Finset.range K, c i * (w : ℂ) ^ i) =O[𝓝[>] 0] (fun w : ℝ => w ^ K) :=
  (zFilt N t g C w₀ ht hg htC hw₀ hint).laurent

/-! ## The limit form -/

/-- If `w^j A(w) → L` at `0+` for the analytic continuation `A` of a function with a filtered
representation of level `d`, then `L ∈ 𝒮_{d-j}`, and `L = 0` when `j > d`. -/
theorem FiltRep.mem_of_tendsto {d : ℕ} {w₀ : ℝ} {I : ℝ → ℂ} (hw₀ : 0 < w₀) (hI : FiltRep d w₀ I)
    {A : ℝ → ℂ} (hA : AnalyticOnNhd ℝ A (Ioi 0)) (hAI : ∀ w, w₀ ≤ w → A w = I w) (j : ℕ) {L : ℂ}
    (hL : Tendsto (fun w : ℝ => (w : ℂ) ^ j * A w) (𝓝[>] 0) (𝓝 L)) :
    L ∈ saSpan (d - j) ∧ (d < j → L = 0) := by
  obtain ⟨D, F, hD, hFa, hFj, hDF⟩ := hI
  set Dc := D.map (algebraMap ℚ ℂ)
  have hEq : EqOn (fun w : ℝ => Dc.eval (w : ℂ) * A w) F (Ioi 0) := by
    refine ((analyticOnNhd_poly Dc _).mul hA).eqOn_of_preconnected_of_eventuallyEq hFa
      (convex_Ioi 0).isPreconnected (show w₀ + 1 ∈ Ioi (0:ℝ) by simp; linarith) ?_
    filter_upwards [Ioi_mem_nhds (show w₀ < w₀ + 1 by linarith)] with w hw
    rw [hAI w (le_of_lt hw)]
    exact hDF w (le_of_lt hw)
  set G : ℝ → ℂ := fun w => (w : ℂ) ^ d * A w with hG_def
  have hG : FiltJets G := FiltJets.div_rat hD hFj (by
    filter_upwards [self_mem_nhdsWithin] with w hw
    rw [← hEq hw]
    simp only [hG_def, Dc]
    ring)
  obtain ⟨c, hc, hcO⟩ := hG.exists_coeff
  have hCw : ∀ C : ℝ, Tendsto (fun w : ℝ => C * w) (𝓝[>] 0) (𝓝 0) := by
    intro C
    have : Tendsto (fun w : ℝ => C * w) (𝓝 0) (𝓝 (C * 0)) :=
      (continuous_const.mul continuous_id).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  by_cases hdj : d < j
  · have hL0 : L = 0 := by
      obtain ⟨C, hC⟩ := hG.isBigO_one.bound
      refine tendsto_nhds_unique hL (squeeze_zero_norm' ?_ (hCw C))
      filter_upwards [hC, Ioo_mem_nhdsGT one_pos] with w h1 hw
      have hw0 : (w : ℂ) ≠ 0 := by exact_mod_cast hw.1.ne'
      have e : (w : ℂ) ^ j * A w = (w : ℂ) ^ (j - d) * G w := by
        simp only [hG_def]
        rw [← mul_assoc, ← pow_add]
        congr 2
        omega
      rw [e, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw.1]
      rw [norm_one, mul_one] at h1
      have h2 : w ^ (j - d) ≤ w := by
        calc w ^ (j - d) ≤ w ^ 1 := pow_le_pow_of_le_one hw.1.le hw.2.le (by omega)
          _ = w := pow_one w
      have hC0 : 0 ≤ C := (norm_nonneg _).trans h1
      calc w ^ (j - d) * ‖G w‖ ≤ w * C :=
            mul_le_mul h2 h1 (norm_nonneg _) hw.1.le
        _ = C * w := mul_comm _ _
    exact ⟨hL0 ▸ zero_mem _, fun _ => hL0⟩
  · push Not at hdj
    refine ⟨?_, fun h => absurd h (not_lt.mpr hdj)⟩
    set m := d - j with hm
    have hdm : d = m + j := by omega
    set P : ℂ[X] := ∑ i ∈ Finset.range (m + 1), Polynomial.C (c i) * X ^ (m - i) with hP
    have hkey : ∀ w : ℝ, 0 < w → (w : ℂ) ^ j * A w - P.eval ((w : ℂ)⁻¹) =
        ((w : ℂ)⁻¹) ^ m * (G w - ∑ i ∈ Finset.range (m + 1), c i * (w : ℂ) ^ i) := by
      intro w hw
      have hw0 : (w : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
      have hPe : P.eval ((w : ℂ)⁻¹) =
          ∑ i ∈ Finset.range (m + 1), c i * ((w : ℂ)⁻¹) ^ (m - i) := by
        simp [P, eval_finsetSum]
      rw [hPe, mul_sub, Finset.mul_sum]
      have hterm : ∀ i ∈ Finset.range (m + 1), ((w : ℂ)⁻¹) ^ m * (c i * (w : ℂ) ^ i) =
          c i * ((w : ℂ)⁻¹) ^ (m - i) := by
        intro i hi
        have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have h1 : ((w : ℂ)⁻¹) ^ m = ((w : ℂ)⁻¹) ^ (m - i) * ((w : ℂ)⁻¹) ^ i := by
          rw [← pow_add]; congr 1; omega
        have h2 : ((w : ℂ)⁻¹) ^ i * (w : ℂ) ^ i = 1 := by
          rw [← mul_pow, inv_mul_cancel₀ hw0, one_pow]
        rw [h1]
        linear_combination (c i * ((w : ℂ)⁻¹) ^ (m - i)) * h2
      rw [Finset.sum_congr rfl hterm]
      have h3 : ((w : ℂ)⁻¹) ^ m * (w : ℂ) ^ m = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hw0, one_pow]
      simp only [hG_def, hdm, pow_add]
      linear_combination (-(w : ℂ) ^ j * A w) * h3
    have hPlim : Tendsto (fun w : ℝ => P.eval ((w : ℂ)⁻¹)) (𝓝[>] 0) (𝓝 L) := by
      have hdiff : Tendsto (fun w : ℝ => (w : ℂ) ^ j * A w - P.eval ((w : ℂ)⁻¹)) (𝓝[>] 0)
          (𝓝 0) := by
        obtain ⟨C, hC⟩ := (hcO (m + 1)).bound
        refine squeeze_zero_norm' ?_ (hCw C)
        filter_upwards [hC, self_mem_nhdsWithin] with w h1 hw
        have hw' : (0:ℝ) < w := hw
        rw [hkey w hw', norm_mul, norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hw']
        rw [Real.norm_eq_abs, abs_of_pos (pow_pos hw' _)] at h1
        have hwm : (w⁻¹) ^ m * (C * w ^ (m + 1)) = C * w := by
          have h2 : (w⁻¹) ^ m * w ^ m = 1 := by rw [← mul_pow, inv_mul_cancel₀ hw'.ne', one_pow]
          rw [pow_succ]
          linear_combination (C * w) * h2
        calc w⁻¹ ^ m * ‖G w - ∑ i ∈ Finset.range (m + 1), c i * (w : ℂ) ^ i‖
            ≤ w⁻¹ ^ m * (C * w ^ (m + 1)) := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = C * w := hwm
      have := hL.sub hdiff
      simpa using this
    have hLc : L = c m := by
      rw [PeriodExpansion.poly_limit hPlim, hP, finsetSum_coeff]
      rw [Finset.sum_eq_single m]
      · simp
      · intro i hi hne
        have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [coeff_C_mul_X_pow]
        split_ifs with h
        · omega
        · rfl
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) h
    rw [hLc]
    exact hc m

/-- **The filtered principal parts lemma, as a statement about a limit.**  For semialgebraic data in
`N` variables and any real-analytic continuation `A` to `(0, ∞)` of `w ↦ ∫ t^w g`: if
`w^j A(w) → L` as `w → 0+` then `L ∈ 𝒮_{N-j}`, and `L = 0` when `j > N`.

This is the corrected form of `FilteredPrincipalPartsStatement`; compared with that encoding it
adds the hypotheses of the Mellin theorem (`t`, `g` semialgebraic, `t` bounded, integrability at
some `w₀ > 0`) and replaces the integral near `w = 0`, which need not converge, by its analytic
continuation.  When the pole has order exactly `j` the limit is the coefficient of `w^{-j}`;
all the coefficients are covered by `filtered_principal_parts`. -/
def FilteredPrincipalParts (N : ℕ) : Prop :=
  ∀ (t : (Fin N → ℝ) → ℝ) (g : (Fin N → ℝ) → ℂ) (C w₀ : ℝ) (A : ℝ → ℂ) (j : ℕ) (L : ℂ),
    SA ∅ t → SA ∅ g → (∀ u, 0 ≤ t u ∧ t u ≤ C) → 0 < w₀ →
    Integrable (fun u => t u ^ w₀ * ‖g u‖) →
    AnalyticOnNhd ℝ A (Ioi 0) →
    (∀ w, w₀ ≤ w → A w = ∫ u, ((t u ^ w : ℝ) : ℂ) * g u) →
    Tendsto (fun w : ℝ => (w : ℂ) ^ j * A w) (𝓝[>] 0) (𝓝 L) →
    L ∈ saSpan (N - j) ∧ (N < j → L = 0)

/-- **The filtered principal parts lemma from the monomial reduction**, with the reduction as an
explicit hypothesis (the pattern of `growth_nice (hT : ThimbleThm)`).  The hypothesis is the first
sentence of the proof; everything after it — the variable count on a chart, `monoUnitFilt` — is
proved. The hypothesis is itself a theorem (`monomialReduction`), so the lemma holds
unconditionally: `filteredPrincipalParts`. -/
theorem filteredPrincipalParts_of_monomialReduction {N : ℕ} (hR : MonomialReduction N) :
    FilteredPrincipalParts N :=
  fun t g C w₀ _ j _ ht hg htC hw₀ hint hA hAI hL =>
    (zFilt_of_monomialReduction hR (monoUnitFilt N) t g C w₀ ht hg htC hw₀ hint).mem_of_tendsto
      hw₀ hA hAI j hL

/-- **The filtered principal parts lemma, limit form.**  Unconditional. -/
theorem filteredPrincipalParts (N : ℕ) : FilteredPrincipalParts N :=
  filteredPrincipalParts_of_monomialReduction (monomialReduction N)

/-! ## The earlier encoding is false -/

/-- The density of the counterexample, `π x⁻¹ 1_{(0,1]}(x)`: not semialgebraic over `ℚ̄`. -/
def cexG (y : ℝ) : ℂ := if 0 < y ∧ y ≤ 1 then (Real.pi : ℂ) * ((y : ℝ) : ℂ)⁻¹ else 0

/-- The Mellin integral of the counterexample: `∫ |x|^w · π x⁻¹ 1_{(0,1]}(x) dx = π / w`. -/
theorem integral_counterexample {w : ℝ} (hw : 0 < w) :
    ∫ x : Fin 1 → ℝ, ((Real.rpow |x 0| w : ℝ) : ℂ) * cexG (x 0) = (Real.pi : ℂ) / w := by
  have hmp := MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
  have hemb := (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding
  have h := hmp.integral_comp hemb (fun y : ℝ => ((Real.rpow |y| w : ℝ) : ℂ) * cexG y)
  refine h.trans ?_
  have hpt : (fun y : ℝ => ((Real.rpow |y| w : ℝ) : ℂ) * cexG y) =
      (Ioc (0:ℝ) 1).indicator (fun y : ℝ => ((Real.pi * y ^ (w - 1) : ℝ) : ℂ)) := by
    funext y
    by_cases hy : y ∈ Ioc (0:ℝ) 1
    · have hy' : 0 < y ∧ y ≤ 1 := hy
      rw [indicator_of_mem hy]
      simp only [cexG, hy', and_self, ite_true]
      have : Real.rpow |y| w = y ^ w := by rw [abs_of_pos hy.1]; rfl
      rw [this, Real.rpow_sub_one hy.1.ne']
      push_cast
      ring
    · have hy' : ¬ (0 < y ∧ y ≤ 1) := hy
      rw [indicator_of_notMem hy]
      simp only [cexG, hy', ite_false, mul_zero]
  rw [hpt, integral_indicator measurableSet_Ioc, integral_complex_ofReal, integral_const_mul,
    ← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl (by linarith))]
  simp only [Real.one_rpow, sub_add_cancel, Real.zero_rpow hw.ne', sub_zero]
  push_cast
  ring

/-- **`FilteredPrincipalPartsStatement` is false.**  That encoding of the filtered principal parts
lemma quantifies over arbitrary `r ≥ 0` and `g`, omitting the hypothesis that they are semialgebraic
(over the algebraic numbers).  With `N = j = 1`, `r = |x|` and `g = π x⁻¹ 1_{(0,1]}` the Mellin
integral is `π / w`, so the coefficient of `w^{-1}` is `π`, which is not in `𝒮_0`
(`pi_pow_not_mem_saSpan`).  The correct statement is `filteredPrincipalParts`. -/
theorem not_filteredPrincipalPartsStatement : ¬ FilteredPrincipalPartsStatement := by
  intro h
  have key := h 1 1 (fun x => |x 0|)
    (fun x => cexG (x 0)) (Real.pi : ℂ)
    le_rfl (fun x => abs_nonneg _) (by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      have hw0 : (0:ℝ) < w := hw
      have hwc : (w : ℂ) ≠ 0 := by exact_mod_cast hw0.ne'
      rw [integral_counterexample hw0]
      field_simp)
  exact pi_pow_not_mem_saSpan 0 (by simpa using key)

end SemialgMoments

end
end
