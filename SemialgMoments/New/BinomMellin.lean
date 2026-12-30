module

public import SemialgMoments.New.BinomTest
public import SemialgMoments.Principal
public import Mathlib.Probability.Moments.MGFAnalytic

/-!
# Leading Mellin coefficients of a real value distribution are periods

`mellin_period`: let `P` be a semialgebraic pair whose moments are `C ∫ f₀^m dμ`, with `μ` a finite
measure and `0 < f₀ ≤ B` real. If `w^k ∫ f₀^{w + j/2} dμ → L` as `w → 0+` (`j ∈ ℤ`, `k ≥ 1`), then
`C L ∈ 𝒫`. Only `1 ≤ k` is used, not `1/π ∉ 𝒫`.

The proof tests the jump current of `two_sided` with `X = Ψ_{w,τ}` (`BinomTest`), lets `τ → 0`, and
applies Theorem Z (`zRep`) to the resulting Mellin integral in `w`.
-/

open MeasureTheory Metric Set Filter Topology Problem26 Problem26.Thimble
open OAI.NumberTheory.Transcendence

@[expose] public section
noncomputable section

namespace SemialgMoments

/-! ## Calculus of the test functions -/

theorem continuous_pp : Continuous pp := contDiff_pp.continuous

theorem pp_le_sq {n τ : ℝ} (hn : 0 ≤ n) (hτ : 0 ≤ τ) : pp (n - τ) ≤ n ^ 2 := by
  rcases le_total (n - τ) 0 with h | h
  · rw [pp_eq_zero h]; positivity
  · rw [pp_of_nonneg h]; nlinarith

theorem normSq_rpow_half {s : ℂ} (a : ℝ) : Complex.normSq s ^ (a / 2) = ‖s‖ ^ a := by
  rw [Complex.normSq_eq_norm_sq, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
  congr 1; push_cast; ring

theorem bZ_eq_zero {δ K : ℝ} {s : ℂ}
    (h : s.re - K * s.im ≤ 0 ∨ s.re + K * s.im ≤ 0 ∨ δ ^ 2 ≤ Complex.normSq s) :
    bZ δ K s = 0 ∧ bdZ δ K s = 0 := by
  rcases h with h | h | h
  · simp [bZ, bdZ, pp_eq_zero h, max_eq_right h]
  · simp [bZ, bdZ, pp_eq_zero h, max_eq_right h]
  · have h' : δ ^ 2 - Complex.normSq s ≤ 0 := by linarith
    simp [bZ, bdZ, pp_eq_zero h', max_eq_right h']

theorem bDt_eq_zero {a τ δ K : ℝ} {s : ℂ}
    (h : s.re - K * s.im ≤ 0 ∨ s.re + K * s.im ≤ 0 ∨ δ ^ 2 ≤ Complex.normSq s) :
    bDt a τ δ K s = 0 := by
  obtain ⟨h1, h2⟩ := bZ_eq_zero h
  simp [bDt, h1, h2]

theorem continuous_bZ (δ K : ℝ) : Continuous (bZ δ K) := by
  have := continuous_pp
  unfold bZ; fun_prop

theorem continuous_bdZ (δ K : ℝ) : Continuous (bdZ δ K) := by
  have := continuous_pp
  unfold bdZ; fun_prop

theorem measurable_bDt (a τ δ K : ℝ) : Measurable (bDt a τ δ K) := by
  have := continuous_pp.measurable
  have := (continuous_bZ δ K).measurable
  have := (continuous_bdZ δ K).measurable
  unfold bDt; fun_prop

theorem tendsto_bDt (a δ K : ℝ) (s : ℂ) :
    Tendsto (fun τ => bDt a τ δ K s) (𝓝 0) (𝓝 (bDt a 0 δ K s)) := by
  have := continuous_pp
  have : Continuous fun τ => bDt a τ δ K s := by unfold bDt; fun_prop
  exact this.tendsto 0

theorem bDt_zero_eq (a δ K : ℝ) {s : ℂ} (hs : s ≠ 0) :
    bDt a 0 δ K s = ((‖s‖ ^ a : ℝ) : ℂ) *
      ((((a / 2 + 2) * Complex.normSq s : ℝ) : ℂ) * s * (bZ δ K s : ℂ) +
        ((Complex.normSq s ^ 2 : ℝ) : ℂ) * bdZ δ K s) := by
  have hn : 0 < Complex.normSq s := Complex.normSq_pos.2 hs
  have h1 : Complex.normSq s ^ (a / 2 - 1) = Complex.normSq s ^ (a / 2) / Complex.normSq s := by
    rw [Real.rpow_sub hn, Real.rpow_one]
  simp only [bDt, sub_zero, pp_of_nonneg hn.le, max_eq_left hn.le, h1, normSq_rpow_half]
  push_cast
  field_simp

theorem norm_bDt_le {a τ δ K : ℝ} (hτ : 0 ≤ τ) {s : ℂ} (hs : s ≠ 0) (h1 : ‖s‖ ≤ 1) :
    ‖bDt a τ δ K s‖ ≤ ‖s‖ ^ a * ((|a| / 2 + 2) * |bZ δ K s| + ‖bdZ δ K s‖) := by
  have hn : 0 < Complex.normSq s := Complex.normSq_pos.2 hs
  have hn1 : Complex.normSq s ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg s]
  set n := Complex.normSq s
  have hp := pp_le_sq hn.le hτ
  have hp0 := pp_nonneg (n - τ)
  have hm : max (n - τ) 0 ≤ n := max_le (by linarith) hn.le
  have hm0 : 0 ≤ max (n - τ) 0 := le_max_right _ _
  have hr : n ^ (a / 2 - 1) * n = n ^ (a / 2) := by
    rw [Real.rpow_sub hn, Real.rpow_one]; field_simp
  have hr0 : 0 ≤ n ^ (a / 2) := by positivity
  have hr1 : 0 ≤ n ^ (a / 2 - 1) := by positivity
  have hZ := abs_nonneg (bZ δ K s)
  have hdZ := norm_nonneg (bdZ δ K s)
  simp only [bDt]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hr0 hp0),
    ← normSq_rpow_half]
  have e1 : |a / 2 * n ^ (a / 2 - 1) * pp (n - τ) + n ^ (a / 2) * (2 * max (n - τ) 0)| ≤
      n ^ (a / 2) * (|a| / 2 + 2) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_div, abs_of_nonneg hr1, abs_of_nonneg hr0,
      abs_of_nonneg hp0, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * max (n - τ) 0)]
    have : n ^ (a / 2 - 1) * pp (n - τ) ≤ n ^ (a / 2) := by
      calc n ^ (a / 2 - 1) * pp (n - τ) ≤ n ^ (a / 2 - 1) * n ^ 2 := by gcongr
        _ = n ^ (a / 2) * n := by rw [← hr]; ring
        _ ≤ n ^ (a / 2) * 1 := by gcongr
        _ = _ := mul_one _
    have h2 : n ^ (a / 2) * (2 * max (n - τ) 0) ≤ n ^ (a / 2) * 2 := by
      gcongr; linarith
    have h3 : |a| / |(2 : ℝ)| * (n ^ (a / 2 - 1) * pp (n - τ)) ≤ |a| / 2 * n ^ (a / 2) := by
      rw [abs_two]; gcongr
    nlinarith
  have e2 : n ^ (a / 2) * pp (n - τ) ≤ n ^ (a / 2) := by
    calc n ^ (a / 2) * pp (n - τ) ≤ n ^ (a / 2) * n ^ 2 := by gcongr
      _ ≤ n ^ (a / 2) * 1 := by gcongr; nlinarith
      _ = _ := mul_one _
  calc _ ≤ n ^ (a / 2) * (|a| / 2 + 2) * 1 * |bZ δ K s| + n ^ (a / 2) * ‖bdZ δ K s‖ := by
        gcongr
    _ = _ := by ring

theorem abs_bPsi_le {a τ δ K Cz : ℝ} (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hδ : |δ| ≤ 1)
    (hZ : ∀ s : ℂ, ‖s‖ ≤ 1 → |bZ δ K s| ≤ Cz) (s : ℂ) : |bPsi a τ δ K s| ≤ Cz := by
  have hC : 0 ≤ Cz := (abs_nonneg _).trans (hZ 0 (by simp))
  rw [bPsi_eq]
  rcases le_or_gt (Complex.normSq s) (δ ^ 2) with h | h
  · have hn := Complex.normSq_nonneg s
    have hδ2 : δ ^ 2 ≤ 1 := by nlinarith [abs_nonneg δ, sq_abs δ]
    have hs : ‖s‖ ≤ 1 := by
      have : ‖s‖ ^ 2 ≤ 1 := by rw [← Complex.normSq_eq_norm_sq]; linarith
      nlinarith [norm_nonneg s]
    have h1 : Complex.normSq s ^ (a / 2) ≤ 1 := Real.rpow_le_one hn (by linarith) (by positivity)
    have h2 : pp (Complex.normSq s - τ) ≤ 1 := (pp_le_sq hn hτ).trans (by nlinarith)
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ Complex.normSq s ^ (a / 2)),
      abs_of_nonneg (pp_nonneg _)]
    calc _ ≤ 1 * 1 * Cz := mul_le_mul (mul_le_mul h1 h2 (pp_nonneg _) zero_le_one) (hZ s hs)
          (abs_nonneg _) (by norm_num)
      _ = Cz := by ring
  · rw [(bZ_eq_zero (Or.inr (Or.inr h.le))).1]; simpa using hC

theorem bPsi_real {a δ K : ℝ} {y : ℝ} (hy : 0 < y) :
    bPsi a 0 δ K (y : ℂ) = y ^ (a + 8) * pp (δ ^ 2 - y ^ 2) := by
  have hn : Complex.normSq (y : ℂ) = y ^ 2 := by rw [Complex.normSq_ofReal]; ring
  have h1 : (y ^ 2) ^ (a / 2) = y ^ a := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le]; congr 1; push_cast; ring
  have h2 : y ^ (a + 8) = y ^ a * y ^ (8 : ℕ) := by
    rw [Real.rpow_add hy, ← Real.rpow_natCast]; norm_num
  simp only [bPsi, hn, sub_zero, Complex.ofReal_re, Complex.ofReal_im, mul_zero, add_zero,
    pp_of_nonneg (sq_nonneg y), pp_of_nonneg hy.le, h1, h2]
  ring

/-- Mellin transforms of positive weights are real-analytic. -/
theorem analytic_mellin_real {α : Type*} [MeasurableSpace α] {μ : Measure α} {f₀ h : α → ℝ}
    (hpos : ∀ᵐ x ∂μ, 0 < f₀ x) (hh : Measurable h) (h0 : ∀ x, 0 ≤ h x)
    (hint : ∀ w : ℝ, 0 < w → Integrable (fun x => f₀ x ^ w * h x) μ) :
    AnalyticOnNhd ℝ (fun w : ℝ => ∫ x, f₀ x ^ w * h x ∂μ) (Ioi 0) := by
  set ν := μ.withDensity fun x => ((h x).toNNReal : ENNReal) with hν
  have hm : Measurable fun x => (h x).toNNReal := hh.real_toNNReal
  have key : ∀ w : ℝ, (fun x => (h x).toNNReal • Real.exp (w * Real.log (f₀ x))) =ᵐ[μ]
      fun x => f₀ x ^ w * h x := by
    intro w
    filter_upwards [hpos] with x hx
    rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (h0 x), Real.rpow_def_of_pos hx]
    ring_nf
  have hsub : Ioi (0 : ℝ) ⊆ ProbabilityTheory.integrableExpSet (fun x => Real.log (f₀ x)) ν := by
    intro w hw
    change Integrable _ ν
    rw [hν, integrable_withDensity_iff_integrable_smul hm]
    exact (hint w hw).congr (key w).symm
  have ha := (ProbabilityTheory.analyticOnNhd_mgf (X := fun x => Real.log (f₀ x)) (μ := ν)).mono
    (interior_maximal hsub isOpen_Ioi)
  refine ha.congr isOpen_Ioi fun w _ => ?_
  simp only [ProbabilityTheory.mgf]
  rw [hν, integral_withDensity_eq_integral_smul hm]
  exact integral_congr_ae (key w)

/-! ## The theorem -/

theorem sqrt_zpow_eq {x : ℝ} (hx : 0 < x) (j : ℤ) : √x ^ j = x ^ ((j : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_intCast, ← Real.rpow_mul hx.le]; congr 1; ring

theorem periodRep_pow_mul {w₀ : ℝ} {I : ℝ → ℂ} (hI : ThmZ.PeriodRep w₀ I) (n : ℕ) :
    ThmZ.PeriodRep w₀ (fun w => (w : ℂ) ^ n * I w) := by
  induction n with
  | zero => simpa using hI
  | succ n ih => exact ih.mul_X.congr fun w _ => by ring

theorem abs_pp_sub_le (δ y : ℝ) :
    |pp (δ ^ 2 - y ^ 2) - δ ^ 4| ≤ 2 * δ ^ 2 * y ^ 2 := by
  rcases le_total (δ ^ 2 - y ^ 2) 0 with h | h
  · rw [pp_eq_zero h, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
    nlinarith [sq_nonneg δ]
  · rw [pp_of_nonneg h, abs_le]
    constructor <;> nlinarith [sq_nonneg y, sq_nonneg δ, mul_nonneg (sq_nonneg y) (sq_nonneg δ)]

set_option maxHeartbeats 1600000 in
/-- **Leading Mellin coefficients are periods.** -/
theorem mellin_period (P : SemialgPair) {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {f₀ : α → ℝ} (hf₀ : Measurable f₀) (hpos : ∀ᵐ x ∂μ, 0 < f₀ x) {B₀ : ℝ}
    (hb : ∀ x, |f₀ x| ≤ B₀) (C : ℂ) (hmom : ∀ m, P.moment m = C * ∫ x, (f₀ x : ℂ) ^ m ∂μ)
    (j : ℤ) {k : ℕ} (hk : 1 ≤ k) {L : ℂ}
    (hint : ∀ w : ℝ, 0 < w → Integrable (fun x => f₀ x ^ (w + j / 2)) μ)
    (hlim : Tendsto (fun w : ℝ => (w : ℂ) ^ k * ∫ x, ((f₀ x ^ (w + j / 2) : ℝ) : ℂ) ∂μ)
      (𝓝[>] 0) (𝓝 L)) :
    C * L ∈ Problem26.KZ.periodRing := by
  classical
  obtain ⟨N, f, g, R, hn, hm, -⟩ := P.exists_nice
  obtain ⟨b, ρ, hb0, hb1, hρ0, hρ1, M, A, B, hA, hB, hloc, hid⟩ :=
    two_sided (μ := μ) hn hf₀ hb C fun m => by rw [hm, hmom]
  have hAm := measurable_of_sa hA
  have hBm := measurable_of_sa hB
  -- the parameters `κ` and `δ`
  obtain ⟨K, hK⟩ := exists_nat_gt (b / (1 - b))
  set κ : ℝ := (K : ℝ) + 1 with hκ
  have hκ1 : 1 ≤ κ := by simp [hκ]
  have hκb : b * (1 + 1 / κ) < 1 := by
    have h1 : b / (1 - b) < κ := by rw [hκ]; linarith
    rw [div_lt_iff₀ (by linarith)] at h1
    rw [mul_add, mul_one, mul_one_div, add_comm, ← lt_sub_iff_add_lt, div_lt_iff₀ (by linarith)]
    linarith
  obtain ⟨D, hD⟩ := exists_nat_one_div_lt hρ0
  set δ : ℝ := 1 / ((D : ℝ) + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by rw [hδ, div_le_one (by positivity)]; simp
  have hδρ : δ < ρ := hD
  -- the closed cone `S'`
  set S' : Set ℂ := {s | κ * |s.im| ≤ s.re ∧ ‖s‖ ≤ δ} with hS'
  have hS'sig : ∀ s ∈ S', s ≠ 0 → s ∈ Sig b ρ := by
    intro s hs hs0
    have hre : 0 < s.re := by
      rcases lt_or_ge 0 s.re with h | h
      · exact h
      · have h1 : |s.im| ≤ 0 := by nlinarith [hs.1, abs_nonneg s.im]
        have h2 : s.im = 0 := abs_nonpos_iff.1 h1
        have h3 : s.re = 0 := le_antisymm h (by nlinarith [hs.1, abs_nonneg s.im])
        exact absurd (Complex.ext h3 h2) hs0
    refine ⟨?_, hs.2.trans_lt hδρ⟩
    have h1 : ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
    have h2 : |s.im| ≤ s.re / κ := by rw [le_div_iff₀ (by linarith)]; linarith [hs.1]
    rw [abs_of_pos hre] at h1
    calc b * ‖s‖ ≤ b * (s.re + s.re / κ) := by gcongr; linarith
      _ = b * (1 + 1 / κ) * s.re := by ring
      _ < 1 * s.re := by gcongr
      _ = s.re := one_mul _
  have hS'sa : Geo.SA ∅ (fun s : ℂ => s ∈ S') := by
    have h1 : Geo.SA ∅ (fun _ : ℂ => κ) := by simp only [hκ]; sadef
    have h2 : Geo.SA ∅ (fun _ : ℂ => δ) := by simp only [hδ]; sadef
    simp only [hS', mem_ofPred_eq]
    sadef
  have hS'c : IsClosed S' := by
    have h1 : IsClosed {s : ℂ | κ * |s.im| ≤ s.re} :=
      isClosed_le (continuous_const.mul Complex.continuous_im.abs) Complex.continuous_re
    have h2 : IsClosed {s : ℂ | ‖s‖ ≤ δ} := isClosed_le continuous_norm continuous_const
    exact h1.inter h2
  -- tame mass
  obtain ⟨w₀, hw₀, hT⟩ := tame_on hA hB (zero_mem KZ.Qbar) hS'sa (ρ := δ)
    (fun s hs => by rw [sub_zero]; exact hs.2) (fun r hr => by
      refine hloc _ ?_ fun s hs => hS'sig s hs.1 ?_
      · refine (isCompact_closedBall (0 : ℂ) δ).of_isClosed_subset
          (hS'c.inter (isClosed_le continuous_const (continuous_norm.comp
            (continuous_id.sub continuous_const)))) fun s hs => ?_
        rw [mem_closedBall_zero_iff]; exact hs.1.2
      · rintro rfl; have := hs.2; simp at this; linarith)
  simp only [sub_zero] at hT
  -- bounds for the cut-off
  obtain ⟨Cz, hCz⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (continuous_bZ δ κ).continuousOn
  obtain ⟨Cd, hCd⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (continuous_bdZ δ κ).continuousOn
  have hCz' : ∀ s : ℂ, ‖s‖ ≤ 1 → |bZ δ κ s| ≤ Cz := fun s hs => by
    simpa using hCz s (mem_closedBall_zero_iff.2 hs)
  have hCd' : ∀ s : ℂ, ‖s‖ ≤ 1 → ‖bdZ δ κ s‖ ≤ Cd := fun s hs => hCd s (mem_closedBall_zero_iff.2 hs)
  have hCz0 : 0 ≤ Cz := (abs_nonneg _).trans (hCz' 0 (by simp))
  have hCd0 : 0 ≤ Cd := (norm_nonneg _).trans (hCd' 0 (by simp))
  -- the exponents
  set c : ℝ := (j : ℝ) / 2 - 8 with hc
  set W : ℝ := max (w₀ - c) 1 with hW
  have hW0 : 0 < W := lt_of_lt_of_le one_pos (le_max_right _ _)
  set U : Set ℂ := {s | 0 < s.im} with hU
  have hUm : MeasurableSet U := measurableSet_lt measurable_const Complex.measurable_im
  set S'' := S' ∩ U with hS''
  have hS''sa : Geo.SA ∅ (fun s : ℂ => s ∈ S'') := by
    simp only [hS'', mem_inter_iff, hU, mem_ofPred_eq]
    have := hS'sa
    sadef
  have hS''0 : ∀ s ∈ S'', s ≠ 0 := by
    rintro s hs rfl; have := hs.2; simp [hU] at this
  have hS''1 : ∀ s ∈ S'', ‖s‖ ≤ 1 := fun s hs => hs.1.2.trans hδ1
  -- vanishing outside `S'`
  have hout : ∀ s ∈ U, s ∉ S' →
      s.re - κ * s.im ≤ 0 ∨ s.re + κ * s.im ≤ 0 ∨ δ ^ 2 ≤ Complex.normSq s := by
    intro s hsU hs
    have hsU : 0 < s.im := hsU
    simp only [hS', mem_ofPred_eq, not_and_or, not_le, abs_of_pos hsU] at hs
    rcases hs with h | h
    · left; linarith
    · right; right
      rw [Complex.normSq_eq_norm_sq]; nlinarith
  -- the densities
  let t : (Fin M → ℝ) → ℝ := fun u => if A u ∈ S'' then ‖A u‖ else 0
  let G1 : ℂ → ℂ := fun s => ((√‖s‖ ^ (j - 16) : ℝ) : ℂ) *
    ((Complex.normSq s : ℂ) * s * (bZ δ κ s : ℂ))
  let G2 : ℂ → ℂ := fun s => ((√‖s‖ ^ (j - 16) : ℝ) : ℂ) *
    ((((c / 2 + 2) * Complex.normSq s : ℝ) : ℂ) * s * (bZ δ κ s : ℂ) +
      ((Complex.normSq s ^ 2 : ℝ) : ℂ) * bdZ δ κ s)
  let g1 : (Fin M → ℝ) → ℂ := fun u => if A u ∈ S'' then G1 (A u) * B u else 0
  let g2 : (Fin M → ℝ) → ℂ := fun u => if A u ∈ S'' then G2 (A u) * B u else 0
  have hSA : Geo.SA ∅ (fun u => A u ∈ S'') := hS''sa.comp hA
  have hcsa : Geo.SA ∅ (fun _ : (Fin M → ℝ) => c) := by simp only [hc]; sadef
  have hκsa : Geo.SA ∅ (fun _ : (Fin M → ℝ) => κ) := by simp only [hκ]; sadef
  have hδsa : Geo.SA ∅ (fun _ : (Fin M → ℝ) => δ) := by simp only [hδ]; sadef
  have ht : Geo.SA ∅ t := by simp only [t]; sadef
  have hg1 : Geo.SA ∅ g1 := by simp only [g1, G1, bZ, pp]; sadef
  have hg2 : Geo.SA ∅ g2 := by simp only [g2, G2, bZ, bdZ, pp]; sadef
  have ht01 : ∀ u, 0 ≤ t u ∧ t u ≤ 1 := fun u => by
    simp only [t]; split_ifs with h
    · exact ⟨norm_nonneg _, hS''1 _ h⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hδabs : |δ| ≤ 1 := by rw [abs_of_pos hδ0]; exact hδ1
  have hS'm : MeasurableSet S' := hS'c.measurableSet
  have hTi : Integrable ((A ⁻¹' S').indicator fun u => ‖A u‖ ^ (w₀ - 1) * ‖B u‖) :=
    hT.integrable_indicator (hAm hS'm)
  have hpowle : ∀ s ∈ S'', ∀ e : ℝ, w₀ - 1 ≤ e → ‖s‖ ^ e ≤ ‖s‖ ^ (w₀ - 1) := fun s hs e he =>
    Real.rpow_le_rpow_of_exponent_ge (norm_pos_iff.2 (hS''0 s hs)) (hS''1 s hs) he
  have hcpow : ∀ s : ℂ, s ≠ 0 → √‖s‖ ^ (j - 16) = ‖s‖ ^ c := fun s hs => by
    rw [sqrt_zpow_eq (norm_pos_iff.2 hs)]; congr 1; rw [hc]; push_cast; ring
  -- the key identity, for `w ≥ W`
  have key : ∀ w, W ≤ w → ∫ u in A ⁻¹' U, bDt (w + c) 0 δ κ (A u) * B u =
      -C * ∫ x, ((f₀ x ^ (w + j / 2) * pp (δ ^ 2 - f₀ x ^ 2) : ℝ) : ℂ) ∂μ := by
    intro w hw
    have hwc : w₀ ≤ w + c := by have := le_max_left (w₀ - c) 1; linarith
    have ha0 : 0 ≤ w + c := by linarith
    let τ : ℕ → ℝ := fun i => 1 / ((i : ℝ) + 1)
    have hτ0 : ∀ i, 0 < τ i := fun i => by positivity
    have hτl : Tendsto τ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hsupp : ∀ i, bSupp (τ i) δ κ ⊆ Sig b ρ := by
      intro i s hs
      obtain ⟨h1, h2, h3, h4⟩ := hs
      have hs0 : s ≠ 0 := by
        rintro rfl; have := hτ0 i; simp at h1; linarith
      refine hS'sig s ⟨?_, ?_⟩ hs0
      · rw [← abs_of_pos (show 0 < κ by linarith), ← abs_mul, abs_le]
        constructor <;> linarith
      · rw [← pow_le_pow_iff_left₀ (norm_nonneg _) hδ0.le two_ne_zero, ← Complex.normSq_eq_norm_sq]
        exact h2
    have hi : ∀ i, ∫ u in A ⁻¹' U, bDt (w + c) (τ i) δ κ (A u) * B u =
        -C * ∫ x, (bPsi (w + c) (τ i) δ κ (f₀ x) : ℂ) ∂μ := by
      intro i
      have h1 := hid (fun z => (bPsi (w + c) (τ i) δ κ z : ℂ)) (contDiff_bPsi _ _ _ _ (hτ0 i))
        ((isCompact_bSupp (τ i) δ κ).of_isClosed_subset (isClosed_tsupport _) (tsupport_bPsi _ _ _ _))
        ((tsupport_bPsi _ _ _ _).trans (hsupp i))
      rw [← h1]
      refine setIntegral_congr_fun (hAm hUm) fun u hu => ?_
      have : A u ≠ 0 := by rintro h; have := hu; simp [hU, h] at this
      rw [dbar_bPsi _ _ _ _ this]
    set Cb := (|w + c| / 2 + 2) * Cz + Cd with hCb
    have hCb0 : 0 ≤ Cb := by positivity
    have l1 : Tendsto (fun i => ∫ u in A ⁻¹' U, bDt (w + c) (τ i) δ κ (A u) * B u) atTop
        (𝓝 (∫ u in A ⁻¹' U, bDt (w + c) 0 δ κ (A u) * B u)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun u => Cb * (A ⁻¹' S').indicator (fun u => ‖A u‖ ^ (w₀ - 1) * ‖B u‖) u)
        (fun i => (((measurable_bDt _ _ _ _).comp hAm).mul hBm).aestronglyMeasurable)
        (hTi.const_mul Cb).restrict (fun i => ?_) (ae_of_all _ fun u =>
          ((tendsto_bDt (w + c) δ κ (A u)).comp hτl).mul_const (B u))
      refine (ae_restrict_iff' (hAm hUm)).2 (ae_of_all _ fun u hu => ?_)
      by_cases h : A u ∈ S'
      · rw [indicator_of_mem (show u ∈ A ⁻¹' S' from h), norm_mul]
        have hs'' : A u ∈ S'' := ⟨h, hu⟩
        have h1 := norm_bDt_le (a := w + c) (δ := δ) (K := κ) (hτ0 i).le (hS''0 _ hs'')
          (hS''1 _ hs'')
        have h2 : (|w + c| / 2 + 2) * |bZ δ κ (A u)| + ‖bdZ δ κ (A u)‖ ≤ Cb := by
          rw [hCb]; gcongr
          · exact hCz' _ (hS''1 _ hs'')
          · exact hCd' _ (hS''1 _ hs'')
        have h3 := hpowle _ hs'' (w + c) (by linarith)
        calc ‖bDt (w + c) (τ i) δ κ (A u)‖ * ‖B u‖ ≤ ‖A u‖ ^ (w₀ - 1) * Cb * ‖B u‖ := by
              gcongr
              exact h1.trans (mul_le_mul h3 h2 (by positivity) (by positivity))
          _ = _ := by ring
      · rw [bDt_eq_zero (hout _ hu h), zero_mul, norm_zero]
        exact mul_nonneg hCb0 (indicator_nonneg (fun _ _ => by positivity) _)
    have l2 : Tendsto (fun i => ∫ x, (bPsi (w + c) (τ i) δ κ (f₀ x) : ℂ) ∂μ) atTop
        (𝓝 (∫ x, ((f₀ x ^ (w + j / 2) * pp (δ ^ 2 - f₀ x ^ 2) : ℝ) : ℂ) ∂μ)) := by
      have hpc : Continuous pp := continuous_pp
      have e1 : (fun x => ((f₀ x ^ (w + j / 2) * pp (δ ^ 2 - f₀ x ^ 2) : ℝ) : ℂ)) =ᵐ[μ]
          fun x => (bPsi (w + c) 0 δ κ (f₀ x) : ℂ) := by
        filter_upwards [hpos] with x hx
        rw [bPsi_real hx, hc]; congr 3; ring
      rw [integral_congr_ae e1]
      refine tendsto_integral_of_dominated_convergence (fun _ => Cz) (fun i => ?_)
        (integrable_const _) (fun i => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
      · have ha2 : 0 ≤ (w + c) / 2 := by linarith
        have : Continuous (bPsi (w + c) (τ i) δ κ) := by unfold bPsi; fun_prop (disch := assumption)
        exact (Complex.continuous_ofReal.comp this).measurable.comp
          (Complex.measurable_ofReal.comp hf₀) |>.aestronglyMeasurable
      · rw [Complex.norm_real, Real.norm_eq_abs]
        exact abs_bPsi_le ha0 (hτ0 i).le hδabs hCz' _
      · have : Continuous fun τ => bPsi (w + c) τ δ κ (f₀ x) := by unfold bPsi; fun_prop
        exact (Complex.continuous_ofReal.tendsto _).comp ((this.tendsto 0).comp hτl)
    refine tendsto_nhds_unique l1 ((l2.const_mul (-C)).congr fun i => (hi i).symm)
  -- bounds on the densities
  set Cg : ℝ := (|c / 2 + 2| + 1) * Cz + Cd with hCg
  have hCg0 : 0 ≤ Cg := by positivity
  have hG : ∀ s ∈ S'', ‖G1 s‖ ≤ ‖s‖ ^ c * Cg ∧ ‖G2 s‖ ≤ ‖s‖ ^ c * Cg := by
    intro s hs
    have hs0 := hS''0 s hs
    have hs1 := hS''1 s hs
    have hr := norm_nonneg s
    have hn : Complex.normSq s = ‖s‖ ^ 2 := Complex.normSq_eq_norm_sq s
    have hZ := hCz' s hs1
    have hdZ := hCd' s hs1
    have hrc : 0 ≤ ‖s‖ ^ c := by positivity
    have hZ0 := abs_nonneg (bZ δ κ s)
    have hdZ0 := norm_nonneg (bdZ δ κ s)
    have hr2 : ‖s‖ ^ 2 ≤ 1 := pow_le_one₀ hr hs1
    have hb3 : ‖s‖ ^ 2 * ‖s‖ ≤ 1 := by nlinarith
    have hb4 : (‖s‖ ^ 2) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) hr2
    have e1 : ‖G1 s‖ = ‖s‖ ^ c * (‖s‖ ^ 2 * ‖s‖ * |bZ δ κ s|) := by
      simp only [G1, norm_mul, Complex.norm_real, Real.norm_eq_abs, hcpow s hs0, abs_of_nonneg hrc,
        hn]
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖s‖ ^ 2)]
    constructor
    · rw [e1]; gcongr
      calc ‖s‖ ^ 2 * ‖s‖ * |bZ δ κ s| ≤ 1 * Cz := by gcongr
        _ ≤ Cg := by rw [hCg]; nlinarith [abs_nonneg (c / 2 + 2)]
    · simp only [G2, norm_mul, Complex.norm_real, Real.norm_eq_abs, hcpow s hs0, abs_of_nonneg hrc]
      gcongr
      refine (norm_add_le _ _).trans ?_
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, hn, abs_pow, abs_norm]
      have p1 : ‖s‖ ^ 2 * ‖s‖ * |bZ δ κ s| ≤ Cz :=
        (mul_le_mul hb3 hZ hZ0 zero_le_one).trans (by rw [one_mul])
      have p2 : (‖s‖ ^ 2) ^ 2 * ‖bdZ δ κ s‖ ≤ Cd :=
        (mul_le_mul hb4 hdZ hdZ0 zero_le_one).trans (by rw [one_mul])
      have p3 := mul_le_mul_of_nonneg_left p1 (abs_nonneg (c / 2 + 2))
      have p4 : |c / 2 + 2| * Cz ≤ (|c / 2 + 2| + 1) * Cz := by nlinarith
      rw [hCg]; ring_nf; ring_nf at p1 p2 p3 p4; linarith
  have hgen : ∀ G : ℂ → ℂ, (∀ s ∈ S'', ‖G s‖ ≤ ‖s‖ ^ c * Cg) → ∀ w, W ≤ w → ∀ u,
      ‖((t u ^ w : ℝ) : ℂ) * (if A u ∈ S'' then G (A u) * B u else 0)‖ ≤
        Cg * (A ⁻¹' S').indicator (fun u => ‖A u‖ ^ (w₀ - 1) * ‖B u‖) u := by
    intro G hGb w hw u
    by_cases h : A u ∈ S''
    · have hs0 := hS''0 _ h
      have hr0 : 0 < ‖A u‖ := norm_pos_iff.2 hs0
      have htu : t u = ‖A u‖ := by simp only [t, h, ↓reduceIte]
      simp only [h, ↓reduceIte]
      rw [htu, indicator_of_mem (show u ∈ A ⁻¹' S' from h.1), norm_mul, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < ‖A u‖ ^ w)]
      have hwc : w₀ - 1 ≤ w + c := by have := le_max_left (w₀ - c) 1; linarith
      have h3 := hpowle _ h (w + c) hwc
      rw [Real.rpow_add hr0] at h3
      calc ‖A u‖ ^ w * (‖G (A u)‖ * ‖B u‖) ≤ ‖A u‖ ^ w * (‖A u‖ ^ c * Cg * ‖B u‖) := by
            gcongr; exact hGb _ h
        _ = ‖A u‖ ^ w * ‖A u‖ ^ c * Cg * ‖B u‖ := by ring
        _ ≤ ‖A u‖ ^ (w₀ - 1) * Cg * ‖B u‖ := by gcongr
        _ = _ := by ring
    · simp only [h, ↓reduceIte]
      rw [mul_zero, norm_zero]
      exact mul_nonneg hCg0 (indicator_nonneg (fun _ _ => by positivity) _)
  have htm : Measurable t := ThmZ.sa_measurable ht
  have hg1m : Measurable g1 := measurable_of_sa hg1
  have hg2m : Measurable g2 := measurable_of_sa hg2
  have hI1 : ∀ w, W ≤ w → Integrable (fun u => ((t u ^ w : ℝ) : ℂ) * g1 u) := fun w hw =>
    (hTi.const_mul Cg).mono'
      ((Complex.measurable_ofReal.comp (htm.pow_const w)).mul hg1m).aestronglyMeasurable
      (ae_of_all _ (hgen G1 (fun s hs => (hG s hs).1) w hw))
  have hI2 : ∀ w, W ≤ w → Integrable (fun u => ((t u ^ w : ℝ) : ℂ) * g2 u) := fun w hw =>
    (hTi.const_mul Cg).mono'
      ((Complex.measurable_ofReal.comp (htm.pow_const w)).mul hg2m).aestronglyMeasurable
      (ae_of_all _ (hgen G2 (fun s hs => (hG s hs).2) w hw))
  have hZi : ∀ g : (Fin M → ℝ) → ℂ, Measurable g →
      (∀ u, ‖((t u ^ W : ℝ) : ℂ) * g u‖ ≤
        Cg * (A ⁻¹' S').indicator (fun u => ‖A u‖ ^ (w₀ - 1) * ‖B u‖) u) →
      Integrable (fun u => t u ^ W * ‖g u‖) := fun g hgm hb =>
    (hTi.const_mul Cg).mono' ((htm.pow_const W).mul hgm.norm).aestronglyMeasurable
      (ae_of_all _ fun u => by
        have := hb u
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.rpow_nonneg (ht01 u).1 _)] at this
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (ht01 u).1 _), norm_norm]
        exact this)
  have R1 := zRep M t g1 1 W ht hg1 ht01 hW0
    (hZi g1 hg1m (hgen G1 (fun s hs => (hG s hs).1) W le_rfl))
  have R2 := zRep M t g2 1 W ht hg2 ht01 hW0
    (hZi g2 hg2m (hgen G2 (fun s hs => (hG s hs).2) W le_rfl))
  have hhalf : (1 / 2 : ℂ) ∈ Problem26.KZ.periodRing :=
    qbar_mem_periodRing (div_mem (one_mem _) (by simp))
  rw [P26ThmZBridge.periodRing_eq] at hhalf
  have Rsum := periodRep_pow_mul ((R1.const_mul hhalf).mul_X.add R2) (k - 1)
  -- identification with the jump integral
  have hsum : ∀ w, W ≤ w →
      (w : ℂ) * ((1 / 2) * ∫ u, ((t u ^ w : ℝ) : ℂ) * g1 u) + ∫ u, ((t u ^ w : ℝ) : ℂ) * g2 u =
        ∫ u in A ⁻¹' U, bDt (w + c) 0 δ κ (A u) * B u := by
    intro w hw
    rw [← integral_indicator (hAm hUm), ← integral_const_mul, ← integral_const_mul,
      ← integral_add (((hI1 w hw).const_mul _).const_mul _) (hI2 w hw)]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    simp only [g1, g2, t]
    by_cases hU' : A u ∈ U
    · rw [indicator_of_mem (show u ∈ A ⁻¹' U from hU')]
      by_cases h : A u ∈ S'
      · have h'' : A u ∈ S'' := ⟨h, hU'⟩
        have hs0 := hS''0 _ h''
        simp only [h'', ↓reduceIte, G1, G2, hcpow _ hs0]
        rw [bDt_zero_eq _ _ _ hs0, Real.rpow_add (norm_pos_iff.2 hs0)]
        push_cast; ring
      · have h'' : A u ∉ S'' := fun h' => h h'.1
        simp only [h'', ↓reduceIte, bDt_eq_zero (hout _ hU' h)]
        simp
    · have h'' : A u ∉ S'' := fun h' => hU' h'.2
      rw [indicator_of_notMem (show u ∉ A ⁻¹' U from hU')]
      simp only [h'', ↓reduceIte]
      simp
  -- the Mellin side
  have hpp_le : ∀ y : ℝ, pp (δ ^ 2 - y ^ 2) ≤ δ ^ 4 := fun y => by
    rcases le_total (δ ^ 2 - y ^ 2) 0 with h | h
    · rw [pp_eq_zero h]; positivity
    · rw [pp_of_nonneg h]; nlinarith [sq_nonneg y, sq_nonneg δ]
  set h₀ : α → ℝ := fun x => max (f₀ x ^ ((j : ℝ) / 2) * pp (δ ^ 2 - f₀ x ^ 2)) 0 with hh₀
  have hppm : Measurable fun x => pp (δ ^ 2 - f₀ x ^ 2) :=
    continuous_pp.measurable.comp (measurable_const.sub (hf₀.pow_const 2))
  have hh₀m : Measurable h₀ := ((hf₀.pow_const _).mul hppm).max measurable_const
  have hJeq : ∀ w : ℝ, (fun x => f₀ x ^ w * h₀ x) =ᵐ[μ]
      fun x => f₀ x ^ (w + j / 2) * pp (δ ^ 2 - f₀ x ^ 2) := fun w => by
    filter_upwards [hpos] with x hx
    have := pp_nonneg (δ ^ 2 - f₀ x ^ 2)
    simp only [hh₀]
    rw [max_eq_left (by positivity), Real.rpow_add hx]; ring
  have hJint' : ∀ w : ℝ, 0 < w → Integrable (fun x => f₀ x ^ (w + j / 2) * pp (δ ^ 2 - f₀ x ^ 2)) μ :=
    fun w hw => ((hint w hw).norm.const_mul (δ ^ 4)).mono'
      ((hf₀.pow_const _).mul hppm).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [norm_mul, Real.norm_eq_abs (pp _), abs_of_nonneg (pp_nonneg _), mul_comm]
        exact mul_le_mul_of_nonneg_right (hpp_le _) (norm_nonneg _))
  have hJa := analytic_mellin_real hpos hh₀m (fun x => le_max_right _ _)
    (fun w hw => (hJint' w hw).congr (hJeq w).symm)
  set J : ℝ → ℝ := fun w => ∫ x, f₀ x ^ w * h₀ x ∂μ with hJ
  have hJJ : ∀ w : ℝ, J w = ∫ x, f₀ x ^ (w + j / 2) * pp (δ ^ 2 - f₀ x ^ 2) ∂μ := fun w =>
    integral_congr_ae (hJeq w)
  set Af : ℝ → ℂ := fun w => (w : ℂ) ^ (k - 1) * (-C * (J w : ℂ)) with hAf
  have hAfa : AnalyticOnNhd ℝ Af (Ioi 0) := fun w hw =>
    ((Complex.ofRealCLM.analyticAt w).pow _).mul
      (analyticAt_const.mul ((Complex.ofRealCLM.analyticAt _).comp (hJa w hw)))
  have hAI : ∀ w, W ≤ w → Af w = (w : ℂ) ^ (k - 1) *
      ((w : ℂ) * ((1 / 2) * ∫ u, ((t u ^ w : ℝ) : ℂ) * g1 u) + ∫ u, ((t u ^ w : ℝ) : ℂ) * g2 u) := by
    intro w hw
    rw [hsum w hw, key w hw, hAf]
    simp only
    rw [hJJ, integral_complex_ofReal]
  -- the limit
  have hint2 := hint 2 two_pos
  have hint3 := hint 3 three_pos
  set Kc : ℝ := 2 * δ ^ 2 * ∫ x, (f₀ x ^ (2 + (j : ℝ) / 2) + f₀ x ^ (3 + (j : ℝ) / 2)) ∂μ with hKc
  have hE : ∀ w : ℝ, 0 < w → w < 1 →
      ‖∫ x, f₀ x ^ (w + j / 2) * pp (δ ^ 2 - f₀ x ^ 2) ∂μ - δ ^ 4 * ∫ x, f₀ x ^ (w + j / 2) ∂μ‖
        ≤ Kc := by
    intro w hw0 hw1
    rw [← integral_const_mul, ← integral_sub (hJint' w hw0) ((hint w hw0).const_mul _), hKc,
      ← integral_const_mul]
    refine norm_integral_le_of_norm_le ((hint2.add hint3).const_mul _) ?_
    filter_upwards [hpos] with x hx
    rw [show ∀ a b c : ℝ, a * b - c * a = a * (b - c) from fun a b c => by ring, norm_mul,
      Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hx _)]
    have h1 := abs_pp_sub_le δ (f₀ x)
    have h2 : f₀ x ^ (w + j / 2) * f₀ x ^ 2 ≤ f₀ x ^ (2 + (j : ℝ) / 2) + f₀ x ^ (3 + (j : ℝ) / 2) := by
      rw [show f₀ x ^ 2 = f₀ x ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hx]
      rcases le_total (f₀ x) 1 with h | h
      · have := Real.rpow_le_rpow_of_exponent_ge hx h (show 2 + (j : ℝ) / 2 ≤ w + j / 2 + 2 by
          linarith)
        have := Real.rpow_nonneg hx.le (3 + (j : ℝ) / 2)
        linarith
      · have := Real.rpow_le_rpow_of_exponent_le h (show w + (j : ℝ) / 2 + 2 ≤ 3 + j / 2 by
          linarith)
        have := Real.rpow_nonneg hx.le (2 + (j : ℝ) / 2)
        linarith
    have h3 := Real.rpow_pos_of_pos hx (w + j / 2)
    calc f₀ x ^ (w + j / 2) * |pp (δ ^ 2 - f₀ x ^ 2) - δ ^ 4|
        ≤ f₀ x ^ (w + j / 2) * (2 * δ ^ 2 * f₀ x ^ 2) := by gcongr
      _ = 2 * δ ^ 2 * (f₀ x ^ (w + j / 2) * f₀ x ^ 2) := by ring
      _ ≤ 2 * δ ^ 2 * (f₀ x ^ (2 + (j : ℝ) / 2) + f₀ x ^ (3 + (j : ℝ) / 2)) := by gcongr
  have hk0 : k ≠ 0 := by omega
  have hsmall : Tendsto (fun w : ℝ => (w : ℂ) ^ k *
      (((∫ x, f₀ x ^ (w + j / 2) * pp (δ ^ 2 - f₀ x ^ 2) ∂μ -
        δ ^ 4 * ∫ x, f₀ x ^ (w + j / 2) ∂μ : ℝ)) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun w : ℝ => w ^ k * Kc) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun w : ℝ => w ^ k * Kc) (𝓝 0) (𝓝 (0 ^ k * Kc)) :=
        ((continuous_pow k).mul continuous_const).tendsto 0
      rw [zero_pow hk0, zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with w hw
    rw [norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs w,
      abs_of_pos hw.1]
    exact mul_le_mul_of_nonneg_left (hE w hw.1 hw.2) (pow_nonneg hw.1.le k)
  have hlim' : Tendsto (fun w : ℝ => (w : ℂ) * Af w) (𝓝[>] 0) (𝓝 (-C * (δ ^ 4 * L))) := by
    have := (((hlim.const_mul ((δ : ℂ) ^ 4)).add hsmall).const_mul (-C))
    rw [add_zero] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    rw [hAf]
    simp only
    rw [hJJ]
    push_cast
    rw [integral_complex_ofReal]
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel, pow_succ]
    ring
  have hmem := ThmZ.PeriodRep.mem_of_tendsto hW0 Rsum hAfa hAI hlim'
  rw [← P26ThmZBridge.periodRing_eq] at hmem
  have hD : (-(((D : ℂ) + 1) ^ 4)) ∈ Problem26.KZ.periodRing := by
    refine neg_mem (pow_mem (add_mem ?_ (one_mem _)) 4)
    exact natCast_mem _ D
  have := mul_mem hD hmem
  convert this using 1
  have : ((D : ℂ) + 1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero D)
  rw [hδ]; push_cast
  field_simp

end SemialgMoments

end
