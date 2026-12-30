module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Perturbation of `∫ P^m` with `P` real: the dominated expansion

The analytic core of the theorems on polynomials with a real top layer (factorial functional and
Gaussian integrals). `realTop_asymp` is the asymptotic formula; the weights are abstract.
-/

set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology Finset
open scoped Nat

@[expose] public section
noncomputable section

namespace SemialgMoments

variable {X : Type*} [MeasurableSpace X]

/-- `∫ |P|^m`. -/
def absMoment (μ : Measure X) (P : X → ℝ) (m : ℕ) : ℝ := ∫ x, |P x| ^ m ∂μ

section

variable {μ : Measure X} [IsFiniteMeasure μ] {P : X → ℝ} {MP : ℝ}

theorem integrable_ofReal_pow_mul (hP : Measurable P) (hMP : ∀ x, |P x| ≤ MP) {ψ : X → ℂ}
    (hψ : Measurable ψ) {Mψ : ℝ} (hMψ : ∀ x, ‖ψ x‖ ≤ Mψ) (m : ℕ) :
    Integrable (fun x => (P x : ℂ) ^ m * ψ x) μ := by
  refine Integrable.of_bound (C := MP ^ m * Mψ)
    ((by fun_prop : Measurable fun x => (P x : ℂ) ^ m * ψ x).aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  have h0 : 0 ≤ MP := (abs_nonneg _).trans (hMP x)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hMP x) _) (hMψ x) (norm_nonneg _)
    (by positivity)

theorem integrable_absPow (hP : Measurable P) (hMP : ∀ x, |P x| ≤ MP) (m : ℕ) :
    Integrable (fun x => |P x| ^ m) μ := by
  refine Integrable.of_bound (C := MP ^ m)
    ((by fun_prop : Measurable fun x => |P x| ^ m).aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (abs_nonneg _) (hMP x) _

theorem absMoment_nonneg (m : ℕ) : 0 ≤ absMoment μ P m :=
  integral_nonneg fun _ => by positivity

theorem norm_integral_pow_mul_le (hP : Measurable P) (hMP : ∀ x, |P x| ≤ MP) {ψ : X → ℂ}
    (hMψ : ∀ x, ‖ψ x‖ ≤ 1) (m : ℕ) : ‖∫ x, (P x : ℂ) ^ m * ψ x ∂μ‖ ≤ absMoment μ P m := by
  refine norm_integral_le_of_norm_le (integrable_absPow hP hMP m) (Eventually.of_forall fun x => ?_)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (by positivity) (hMψ x)

theorem absMoment_lower (hP : Measurable P) (hMP : ∀ x, |P x| ≤ MP) {r : ℝ} (hr : 0 < r) (m : ℕ) :
    μ.real {x | r ≤ |P x|} * r ^ m ≤ absMoment μ P m := by
  have hms : MeasurableSet {x | r ≤ |P x|} := measurableSet_le measurable_const (by fun_prop)
  calc _ = ∫ _ in {x | r ≤ |P x|}, r ^ m ∂μ := by simp
    _ ≤ ∫ x in {x | r ≤ |P x|}, |P x| ^ m ∂μ :=
        setIntegral_mono_on (integrable_const _).integrableOn (integrable_absPow hP hMP m).integrableOn
          hms fun x hx => pow_le_pow_left₀ hr.le hx _
    _ ≤ _ := setIntegral_le_integral (integrable_absPow hP hMP m)
        (Eventually.of_forall fun x => by positivity)

theorem absMoment_pos (hP : Measurable P) (hMP : ∀ x, |P x| ≤ MP) {r : ℝ} (hr : 0 < r)
    (hμ : 0 < μ.real {x | r ≤ |P x|}) (m : ℕ) : 0 < absMoment μ P m :=
  lt_of_lt_of_le (by positivity) (absMoment_lower hP hMP hr m)

/-- Comparison of the moments of order `m - K` and `m` (instead of Hölder's inequality). -/
theorem absMoment_shift (hP : Measurable P) (hMP : ∀ x, |P x| ≤ MP) {r : ℝ} (hr : 0 < r)
    (hμ : 0 < μ.real {x | r ≤ |P x|}) {m K : ℕ} (hK : K ≤ m) :
    absMoment μ P (m - K) ≤
      (μ.real Set.univ / μ.real {x | r ≤ |P x|} + 1) * (1 / r) ^ K * absMoment μ P m := by
  set v := μ.real {x | r ≤ |P x|}
  have h1 : absMoment μ P (m - K) ≤ ∫ x, (r ^ (m - K) + (1 / r) ^ K * |P x| ^ m) ∂μ := by
    refine integral_mono (integrable_absPow hP hMP _)
      ((integrable_const _).add ((integrable_absPow hP hMP m).const_mul _)) fun x => ?_
    beta_reduce
    rcases le_total |P x| r with h | h
    · have := pow_le_pow_left₀ (abs_nonneg _) h (m - K)
      have h2 : 0 ≤ (1 / r) ^ K * |P x| ^ m := by positivity
      linarith
    · have h2 : |P x| ^ m = |P x| ^ K * |P x| ^ (m - K) := by rw [← pow_add]; congr 1; omega
      have h3 : 1 ≤ (1 / r) ^ K * |P x| ^ K := by
        rw [← mul_pow]
        refine one_le_pow₀ ?_
        rw [one_div, inv_mul_eq_div, one_le_div hr]; exact h
      have h4 : 0 ≤ r ^ (m - K) := by positivity
      have h5 := le_mul_of_one_le_left (show 0 ≤ |P x| ^ (m - K) by positivity) h3
      rw [h2, ← mul_assoc]; linarith
  rw [integral_add (integrable_const _) ((integrable_absPow hP hMP m).const_mul _),
    integral_const_mul, integral_const, smul_eq_mul] at h1
  refine h1.trans ?_
  have h2 := absMoment_lower (μ := μ) hP hMP hr m
  have h3 : r ^ (m - K) = (1 / r) ^ K * r ^ m := by
    have : r ^ m = r ^ K * r ^ (m - K) := by rw [← pow_add]; congr 1; omega
    rw [this, one_div, inv_pow]; field_simp
  have h4 : r ^ m ≤ absMoment μ P m / v := by rw [le_div_iff₀ hμ, mul_comm]; exact h2
  have h5 : μ.real Set.univ * r ^ (m - K) ≤
      μ.real Set.univ * ((1 / r) ^ K * (absMoment μ P m / v)) := by rw [h3]; gcongr
  refine (add_le_add_left h5 _).trans (le_of_eq ?_)
  change _ + (1 / r) ^ K * absMoment μ P m = _
  ring

/-- The part of the integral where `|P| ≥ r`, with the exponential factor. -/
def realTopMain (μ : Measure X) (P : X → ℝ) (G : X → ℂ) (r : ℝ) (m : ℕ) : ℂ :=
  ∫ x in {x | r ≤ |P x|}, (P x : ℂ) ^ m * Complex.exp (G x / P x) ∂μ

theorem norm_div_le_of_mem {G : X → ℂ} {MG r : ℝ} (hMG : ∀ x, ‖G x‖ ≤ MG) (hr : 0 < r) {x : X}
    (hx : r ≤ |P x|) : ‖G x / P x‖ ≤ MG / r := by
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
  exact div_le_div₀ ((norm_nonneg _).trans (hMG x)) (hMG x) hr hx

/-- The expansion of the exponential. -/
theorem hasSum_realTopMain (hP : Measurable P) (hMP : ∀ x, |P x| ≤ MP) {G : X → ℂ}
    (hG : Measurable G) {MG : ℝ} (hMG : ∀ x, ‖G x‖ ≤ MG) {r : ℝ} (hr : 0 < r) (m : ℕ) :
    HasSum (fun K : ℕ => ∫ x in {x | r ≤ |P x|}, (P x : ℂ) ^ m * ((G x / P x) ^ K / K !) ∂μ)
      (realTopMain μ P G r m) := by
  have hms : MeasurableSet {x | r ≤ |P x|} := measurableSet_le measurable_const (by fun_prop)
  refine hasSum_integral_of_dominated_convergence
    (fun K x => |P x| ^ m * ((MG / r) ^ K / K !)) (fun K => ?_) (fun K => ?_) ?_ ?_ ?_
  · exact (by fun_prop : Measurable fun x => (P x : ℂ) ^ m * ((G x / P x) ^ K / K !)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem hms] with x hx
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, norm_div, norm_pow,
      Complex.norm_natCast]
    gcongr
    exact norm_div_le_of_mem hMG hr hx
  · exact Eventually.of_forall fun x => (Real.summable_pow_div_factorial _).mul_left _
  · simp only [tsum_mul_left]
    exact ((integrable_absPow hP hMP m).mul_const _).integrableOn
  · refine Eventually.of_forall fun x => HasSum.mul_left _ ?_
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp (G x / P x)

theorem norm_main_term_le (hP : Measurable P) (hMP : ∀ x, |P x| ≤ MP) {G : X → ℂ}
    {MG : ℝ} (hMG : ∀ x, ‖G x‖ ≤ MG) {r : ℝ} (hr : 0 < r) (m K : ℕ) :
    ‖∫ x in {x | r ≤ |P x|}, (P x : ℂ) ^ m * ((G x / P x) ^ K / K !) ∂μ‖ ≤
      (MG / r) ^ K / K ! * absMoment μ P m := by
  have hms : MeasurableSet {x | r ≤ |P x|} := measurableSet_le measurable_const (by fun_prop)
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · simp [absMoment, Measure.eq_zero_of_isEmpty μ]
  have hMG0 : 0 ≤ MG := (norm_nonneg _).trans (hMG x₀)
  calc _ ≤ ∫ x in {x | r ≤ |P x|}, (MG / r) ^ K / K ! * |P x| ^ m ∂μ := by
        refine norm_integral_le_of_norm_le ((integrable_absPow hP hMP m).const_mul _).integrableOn ?_
        filter_upwards [ae_restrict_mem hms] with x hx
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, norm_div, norm_pow,
          Complex.norm_natCast, mul_comm]
        gcongr
        exact norm_div_le_of_mem hMG hr hx
    _ ≤ ∫ x, (MG / r) ^ K / K ! * |P x| ^ m ∂μ :=
        setIntegral_le_integral ((integrable_absPow hP hMP m).const_mul _)
          (Eventually.of_forall fun x => by positivity)
    _ = _ := integral_const_mul _ _

/-- `∫_{|P| < r} |P|^n` is negligible. -/
theorem tendsto_small (hP : Measurable P) (hMP : ∀ x, |P x| ≤ MP) {r r' : ℝ}
    (hr : 0 < r) (hrr : r < r') (hμ : 0 < μ.real {x | r' ≤ |P x|}) (D : ℝ) (K : ℕ) :
    Tendsto (fun m => D * r ^ (m - K) / absMoment μ P m) atTop (𝓝 0) := by
  have hr' : 0 < r' := hr.trans hrr
  set v := μ.real {x | r' ≤ |P x|}
  have h1 : Tendsto (fun m : ℕ => |D| / (r ^ K * v) * (r / r') ^ m) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one hr').2 hrr)).const_mul
      (|D| / (r ^ K * v))
    rwa [mul_zero] at this
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [eventually_ge_atTop K] with m hm
  have h2 := absMoment_lower (μ := μ) hP hMP hr' m
  have h3 := absMoment_pos (μ := μ) hP hMP hr' hμ m
  have h4 : r ^ m = r ^ K * r ^ (m - K) := by rw [← pow_add]; congr 1; omega
  rw [norm_div, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg h3.le,
    Real.norm_of_nonneg (by positivity)]
  calc _ ≤ |D| * r ^ (m - K) / (v * r' ^ m) := by gcongr
    _ = _ := by rw [div_pow, h4]; field_simp

/-- **The asymptotic formula.** `B m` is a sum of terms `c w ∫ P^{m-K} ψ` with weights bounded by
`C/K!` and convergent, with the limits summing to `G^K/K!`. Then
`B m = ∫_{|P| ≥ r} P^m exp(G/P) + o(∫ |P|^m)`. -/
theorem realTop_asymp (hP : Measurable P) (hMP : ∀ x, |P x| ≤ MP) {G : X → ℂ}
    (hG : Measurable G) {MG : ℝ} (hMG : ∀ x, ‖G x‖ ≤ MG)
    {ι : Type*} {I : ℕ → Finset ι} {c : ℕ → ι → ℂ} {w : ℕ → ℕ → ι → ℝ} {lam : ℕ → ι → ℝ}
    {ψ : ι → X → ℂ} (hψ : ∀ s, Measurable (ψ s)) (hψ1 : ∀ s x, ‖ψ s x‖ ≤ 1) {A C : ℝ}
    (hC : 0 ≤ C)
    (hc : ∀ K, ∑ s ∈ I K, ‖c K s‖ ≤ A ^ K)
    (hw : ∀ m K, K ≤ m → ∀ s ∈ I K, |w m K s| ≤ C / K !)
    (hlim : ∀ K, ∀ s ∈ I K, Tendsto (fun m => w m K s) atTop (𝓝 (lam K s)))
    (hGK : ∀ K x, ∑ s ∈ I K, c K s * lam K s * ψ s x = G x ^ K / K !)
    {B : ℕ → ℂ}
    (hB : ∀ m, B m = ∑ K ∈ range (m + 1), ∑ s ∈ I K,
      c K s * w m K s * ∫ x, (P x : ℂ) ^ (m - K) * ψ s x ∂μ)
    {r r' : ℝ} (hr : 0 < r) (hrr : r < r') (hμ : 0 < μ.real {x | r' ≤ |P x|}) :
    Tendsto (fun m => (B m - realTopMain μ P G r m) / (absMoment μ P m : ℂ)) atTop (𝓝 0) := by
  have hr' : 0 < r' := hr.trans hrr
  have hms : MeasurableSet {x | r ≤ |P x|} := measurableSet_le measurable_const (by fun_prop)
  set S := absMoment μ P with hS
  have hSpos : ∀ m, 0 < S m := absMoment_pos hP hMP hr' hμ
  have hSn : ∀ m, ‖(S m : ℂ)‖ = S m := fun m => by
    rw [Complex.norm_real, Real.norm_of_nonneg (hSpos m).le]
  set D := μ.real Set.univ / μ.real {x | r' ≤ |P x|} + 1 with hD
  have hD0 : 0 ≤ D := by positivity
  let T : ℕ → ℕ → ℂ := fun m K => if K ≤ m then ∑ s ∈ I K,
      c K s * w m K s * ∫ x, (P x : ℂ) ^ (m - K) * ψ s x ∂μ else 0
  let g : ℕ → ℕ → ℂ := fun m K =>
    ∫ x in {x | r ≤ |P x|}, (P x : ℂ) ^ m * ((G x / P x) ^ K / K !) ∂μ
  have hT : ∀ m K, ‖T m K‖ ≤ C * D * ((A / r') ^ K / K !) * S m := by
    intro m K
    have hA : 0 ≤ A ^ K := (sum_nonneg fun _ _ => norm_nonneg _).trans (hc K)
    by_cases hK : K ≤ m
    · simp only [T, hK, ↓reduceIte]
      calc _ ≤ ∑ s ∈ I K, ‖c K s‖ * (C / K ! * (D * (1 / r') ^ K * S m)) := by
            refine (norm_sum_le _ _).trans (sum_le_sum fun s hs => ?_)
            rw [norm_mul, norm_mul, mul_assoc, Complex.norm_real, Real.norm_eq_abs]
            have h1 := (norm_integral_pow_mul_le (μ := μ) hP hMP (hψ1 s) (m - K)).trans
              (absMoment_shift hP hMP hr' hμ hK)
            have h2 := hw m K hK s hs
            gcongr
        _ ≤ A ^ K * (C / K ! * (D * (1 / r') ^ K * S m)) := by
            rw [← sum_mul]
            have := (hSpos m).le
            gcongr
            exact hc K
        _ = _ := by rw [div_pow, div_pow, one_pow]; ring
    · simp only [T, hK, ↓reduceIte, norm_zero]
      have := (hSpos m).le
      have h2 : 0 ≤ (A / r') ^ K := by rw [div_pow]; positivity
      positivity
  have hTsum : ∀ m, HasSum (T m) (B m) := fun m => by
    have : B m = ∑ K ∈ range (m + 1), T m K := by
      rw [hB]
      refine sum_congr rfl fun K hK => ?_
      have hK' : K ≤ m := by have := Finset.mem_range.1 hK; omega
      simp only [T, hK', ↓reduceIte]
    rw [this]
    refine hasSum_sum_of_ne_finset_zero fun K hK => ?_
    have hK' : ¬ K ≤ m := by rw [Finset.mem_range] at hK; omega
    simp only [T, hK', ↓reduceIte]
  have hsum : ∀ m, HasSum (fun K => (T m K - g m K) / (S m : ℂ))
      ((B m - realTopMain μ P G r m) / (S m : ℂ)) := fun m =>
    ((hTsum m).sub (hasSum_realTopMain hP hMP hG hMG hr m)).div_const _
  have hbound : ∀ m K, ‖(T m K - g m K) / (S m : ℂ)‖ ≤
      C * D * ((A / r') ^ K / K !) + (MG / r) ^ K / K ! := by
    intro m K
    rw [norm_div, hSn, div_le_iff₀ (hSpos m), add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hT m K) (norm_main_term_le hP hMP hMG hr m K))
  have hfix : ∀ K, Tendsto (fun m => (T m K - g m K) / (S m : ℂ)) atTop (𝓝 0) := by
    intro K
    have h1 : Tendsto (fun m => ∑ s ∈ I K, ‖c K s‖ * |w m K s - lam K s| * (D * (1 / r') ^ K))
        atTop (𝓝 0) := by
      have : Tendsto (fun m => ∑ s ∈ I K, ‖c K s‖ * |w m K s - lam K s| * (D * (1 / r') ^ K))
        atTop (𝓝 (∑ s ∈ I K, ‖c K s‖ * |lam K s - lam K s| * (D * (1 / r') ^ K))) :=
        tendsto_finsetSum _ fun s hs =>
          ((((hlim K s hs).sub_const _).abs).const_mul _).mul_const _
      simpa using this
    have h2 := tendsto_small (μ := μ) hP hMP hr hrr hμ (MG ^ K / K ! * μ.real Set.univ) K
    have h3 := h1.add h2
    rw [add_zero] at h3
    refine squeeze_zero_norm' ?_ h3
    filter_upwards [eventually_ge_atTop K] with m hm
    have hint : ∀ s, Integrable (fun x => (P x : ℂ) ^ (m - K) * ψ s x) μ := fun s =>
      integrable_ofReal_pow_mul hP hMP (hψ s) (hψ1 s) _
    have hGint : Integrable (fun x => (P x : ℂ) ^ (m - K) * (G x ^ K / K !)) μ := by
      refine integrable_ofReal_pow_mul hP hMP (by fun_prop) (Mψ := MG ^ K / K !) (fun x => ?_) _
      rw [norm_div, norm_pow, Complex.norm_natCast]
      gcongr
      exact hMG x
    have e1 : ∑ s ∈ I K, c K s * lam K s * ∫ x, (P x : ℂ) ^ (m - K) * ψ s x ∂μ =
        ∫ x, (P x : ℂ) ^ (m - K) * (G x ^ K / K !) ∂μ := by
      simp only [← integral_const_mul]
      rw [← integral_finsetSum _ fun s _ => (hint s).const_mul _]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      beta_reduce
      rw [← hGK, mul_sum]
      exact sum_congr rfl fun s _ => by ring
    have e2 : g m K = ∫ x in {x | r ≤ |P x|}, (P x : ℂ) ^ (m - K) * (G x ^ K / K !) ∂μ := by
      refine setIntegral_congr_fun hms fun x hx => ?_
      have hx0 : (P x : ℂ) ≠ 0 := by
        have : |P x| ≠ 0 := (hr.trans_le hx).ne'
        exact_mod_cast abs_ne_zero.1 this
      have : (P x : ℂ) ^ m = (P x : ℂ) ^ K * (P x : ℂ) ^ (m - K) := by
        rw [← pow_add]; congr 1; omega
      rw [this, div_pow]
      field_simp
    have e3 : T m K - g m K = (∑ s ∈ I K, c K s * ((w m K s - lam K s : ℝ) : ℂ) *
        ∫ x, (P x : ℂ) ^ (m - K) * ψ s x ∂μ) +
        ∫ x in {x | r ≤ |P x|}ᶜ, (P x : ℂ) ^ (m - K) * (G x ^ K / K !) ∂μ := by
      have e4 := integral_add_compl hms hGint
      rw [← e1, ← e2] at e4
      simp only [T, hm, ↓reduceIte]
      have : ∑ s ∈ I K, c K s * ((w m K s - lam K s : ℝ) : ℂ) *
          ∫ x, (P x : ℂ) ^ (m - K) * ψ s x ∂μ =
          (∑ s ∈ I K, c K s * w m K s * ∫ x, (P x : ℂ) ^ (m - K) * ψ s x ∂μ) -
          ∑ s ∈ I K, c K s * lam K s * ∫ x, (P x : ℂ) ^ (m - K) * ψ s x ∂μ := by
        rw [← sum_sub_distrib]
        exact sum_congr rfl fun s _ => by push_cast; ring
      rw [this, ← e4]; ring
    rw [e3, norm_div, hSn, div_le_iff₀ (hSpos m), add_mul, div_mul_cancel₀ _ (hSpos m).ne']
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [sum_mul]
      refine (norm_sum_le _ _).trans (sum_le_sum fun s _ => ?_)
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc (_ * _)]
      gcongr
      exact (norm_integral_pow_mul_le (μ := μ) hP hMP (hψ1 s) (m - K)).trans
        (absMoment_shift hP hMP hr' hμ hm)
    · have h5 : ∀ x ∈ {x | r ≤ |P x|}ᶜ, ‖(P x : ℂ) ^ (m - K) * (G x ^ K / K !)‖ ≤
          r ^ (m - K) * (MG ^ K / K !) := by
        intro x hx
        have hx' : |P x| ≤ r := (not_le.1 (show ¬ r ≤ |P x| from hx)).le
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, norm_div, norm_pow,
          Complex.norm_natCast]
        gcongr
        exact hMG x
      have h6 := norm_setIntegral_le_of_norm_le_const (μ := μ) (measure_lt_top _ _) h5
      have hMGK : 0 ≤ MG ^ K := by
        rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
        · simp [Measure.eq_zero_of_isEmpty μ] at hμ
        · exact pow_nonneg ((norm_nonneg _).trans (hMG x₀)) _
      calc _ ≤ _ := h6
        _ ≤ r ^ (m - K) * (MG ^ K / K !) * μ.real Set.univ := by
            exact mul_le_mul_of_nonneg_left (measureReal_mono (Set.subset_univ _)) (by positivity)
        _ = _ := by ring
  have := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
    (f := fun m K => (T m K - g m K) / (S m : ℂ)) (g := fun _ => (0 : ℂ))
    (((Real.summable_pow_div_factorial _).mul_left _).add (Real.summable_pow_div_factorial _))
    hfix (Eventually.of_forall hbound)
  rw [tsum_zero] at this
  exact this.congr fun m => (hsum m).tsum_eq

end

end SemialgMoments

end
