module

public import SemialgMoments.New.BinomMellin
public import SemialgMoments.New.BinomBeta
public import SemialgMoments.PairThms
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic

/-!
# Necessity: Beta-type moment sequences need enough powers of `π`

`beta_obstruction`: if `P.moment m = C · (c 4^m Γ(m+1/2) Γ(b) / Γ(m+1/2+b))^k` for all `m` (with
`b, c > 0`, `k ≥ 1`), then `C (c/2)^k ∈ 𝒫`. The proof realises the bracket as the moments of
`∏ 4 x_i` under a product of Beta laws on `(0,1)^k` and applies `mellin_period` with `q₀ = -1/2`.
-/

open MeasureTheory Set Filter Topology Real
open OAI.NumberTheory.Transcendence

@[expose] public section
noncomputable section

namespace SemialgMoments

/-- The weight `c x^{-1/2} (1-x)^{b-1}`. -/
def bWt (c b x : ℝ) : ℝ := c * rBeta (1 / 2) b x

/-- The Beta-type measure `c x^{-1/2} (1-x)^{b-1} dx` on `(0,1)`. -/
def bNu (c b : ℝ) : Measure ℝ :=
  (volume.restrict (Ioo 0 1)).withDensity fun x => ENNReal.ofReal (bWt c b x)

/-- `4 min(|y|, 1)`, which is `4y` on `(0,1)`. -/
def clamp4 (y : ℝ) : ℝ := 4 * min |y| 1

theorem clamp4_nonneg (y : ℝ) : 0 ≤ clamp4 y := by unfold clamp4; positivity

theorem clamp4_le (y : ℝ) : clamp4 y ≤ 4 := by
  unfold clamp4; have := min_le_right |y| 1; linarith

theorem clamp4_of_mem {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) : clamp4 y = 4 * y := by
  rw [clamp4, abs_of_pos hy.1, min_eq_left hy.2.le]

theorem measurable_clamp4 : Measurable clamp4 := by
  unfold clamp4; fun_prop

theorem measurable_bWt (c b : ℝ) : Measurable (bWt c b) := by
  unfold bWt rBeta; fun_prop

theorem bWt_nonneg {c b x : ℝ} (hc : 0 ≤ c) (hx : x ∈ Ioo (0 : ℝ) 1) : 0 ≤ bWt c b x := by
  have : 0 ≤ 1 - x := by linarith [hx.2]
  unfold bWt rBeta; have := hx.1; positivity

theorem bWt_mul_rpow {c b s y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    bWt c b y * clamp4 y ^ s = c * 4 ^ s * rBeta (s + 1 / 2) b y := by
  rw [clamp4_of_mem hy, Real.mul_rpow (by norm_num) hy.1.le, bWt, rBeta, rBeta,
    show s + 1 / 2 - 1 = (1 / 2 - 1) + s by ring, Real.rpow_add hy.1]
  ring

theorem ae_bNu (c b : ℝ) : ∀ᵐ y ∂bNu c b, y ∈ Ioo (0 : ℝ) 1 :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioo)

theorem isFiniteMeasure_bNu {c b : ℝ} (hb : 0 < b) : IsFiniteMeasure (bNu c b) := by
  unfold bNu
  refine isFiniteMeasure_withDensity_ofReal ?_
  exact ((integrableOn_rBeta (by norm_num) hb).const_mul c).hasFiniteIntegral

theorem bWt_toNNReal_eq (c b : ℝ) :
    (fun x => ENNReal.ofReal (bWt c b x)) = fun x => (((bWt c b x).toNNReal : NNReal) : ENNReal) :=
  rfl

theorem integral_bNu {c b : ℝ} (hc : 0 ≤ c) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) : ∫ y, g y ∂bNu c b = ∫ y in Ioo (0 : ℝ) 1, bWt c b y • g y := by
  rw [bNu, bWt_toNNReal_eq, integral_withDensity_eq_integral_smul (measurable_bWt c b).real_toNNReal]
  refine setIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
  rw [NNReal.smul_def, Real.coe_toNNReal _ (bWt_nonneg hc hy)]

theorem integrable_bNu_iff {c b : ℝ} (hc : 0 ≤ c) {g : ℝ → ℝ} :
    Integrable g (bNu c b) ↔ IntegrableOn (fun y => bWt c b y * g y) (Ioo (0 : ℝ) 1) := by
  rw [bNu, bWt_toNNReal_eq,
    integrable_withDensity_iff_integrable_smul (measurable_bWt c b).real_toNNReal]
  refine integrable_congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
  rw [NNReal.smul_def, Real.coe_toNNReal _ (bWt_nonneg hc hy), smul_eq_mul]

theorem integrable_clamp4_rpow {c b s : ℝ} (hc : 0 ≤ c) (hb : 0 < b) (hs : -(1 / 2) < s) :
    Integrable (fun y => clamp4 y ^ s) (bNu c b) := by
  rw [integrable_bNu_iff hc]
  have h : IntegrableOn (fun y => c * 4 ^ s * rBeta (s + 1 / 2) b y) (Ioo (0 : ℝ) 1) :=
    (integrableOn_rBeta (a := s + 1 / 2) (by linarith) hb).const_mul (c * 4 ^ s)
  exact h.congr_fun (fun y hy => (bWt_mul_rpow hy).symm) measurableSet_Ioo

theorem integral_clamp4_rpow {c b s : ℝ} (hc : 0 ≤ c) (hb : 0 < b) (hs : -(1 / 2) < s) :
    ∫ y, clamp4 y ^ s ∂bNu c b =
      c * 4 ^ s * (Gamma (s + 1 / 2) * Gamma b / Gamma (s + 1 / 2 + b)) := by
  rw [integral_bNu hc, ← integral_rBeta (by linarith) hb, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioo fun y hy => by
    rw [smul_eq_mul, bWt_mul_rpow hy]

theorem rpow_four_neg_half : (4 : ℝ) ^ ((0 : ℝ) - 1 / 2) = 1 / 2 := by
  rw [zero_sub, Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow,
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- **The Beta obstruction.** -/
theorem beta_obstruction {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (P : SemialgPair) {k : ℕ}
    (hk : 1 ≤ k) (C : ℂ)
    (hmom : ∀ m : ℕ, P.moment m = C * ((c * 4 ^ (m : ℝ) *
      (Gamma (m + 1 / 2) * Gamma b / Gamma (m + 1 / 2 + b)) : ℝ) : ℂ) ^ k) :
    C * ((c / 2 : ℝ) : ℂ) ^ k ∈ Problem26.KZ.periodRing := by
  have := isFiniteMeasure_bNu (c := c) hb
  set ν := bNu c b with hν
  set μ : Measure (Fin k → ℝ) := Measure.pi fun _ => ν with hμ
  set F : (Fin k → ℝ) → ℝ := fun x => ∏ i, clamp4 (x i) with hF
  have hFm : Measurable F :=
    Finset.measurable_prod _ fun i _ => measurable_clamp4.comp (measurable_pi_apply i)
  have hF0 : ∀ x, 0 ≤ F x := fun x => Finset.prod_nonneg fun i _ => clamp4_nonneg _
  have hFb : ∀ x, |F x| ≤ 4 ^ k := fun x => by
    rw [abs_of_nonneg (hF0 x)]
    calc F x ≤ ∏ _i : Fin k, (4 : ℝ) :=
          Finset.prod_le_prod₀ (fun i _ => clamp4_nonneg _) fun i _ => clamp4_le _
      _ = 4 ^ k := by simp
  have hFpow : ∀ (s : ℝ), (fun x => F x ^ s) = fun x => ∏ i, clamp4 (x i) ^ s := fun s => by
    funext x
    exact (Real.finsetProd_rpow _ _ (fun i _ => clamp4_nonneg _) s).symm
  have hpos : ∀ᵐ x ∂μ, 0 < F x := by
    have : ∀ᵐ x ∂μ, ∀ i, x i ∈ Ioo (0 : ℝ) 1 := ae_all_iff.2 fun i =>
      (Measure.tendsto_eval_ae_ae (μ := fun _ => ν) (i := i)).eventually (ae_bNu c b)
    filter_upwards [this] with x hx
    exact Finset.prod_pos fun i _ => by rw [clamp4_of_mem (hx i)]; linarith [(hx i).1]
  have hint_s : ∀ s : ℝ, -(1 / 2) < s → Integrable (fun x => F x ^ s) μ := fun s hs => by
    rw [hFpow]
    exact Integrable.fintype_prod (f := fun _ y => clamp4 y ^ s)
      fun _ => integrable_clamp4_rpow hc.le hb hs
  have hint_c : ∀ s : ℝ, -(1 / 2) < s → ∫ x, ((F x ^ s : ℝ) : ℂ) ∂μ =
      ((c * 4 ^ s * (Gamma (s + 1 / 2) * Gamma b / Gamma (s + 1 / 2 + b)) : ℝ) : ℂ) ^ k :=
    fun s hs => by
      rw [integral_complex_ofReal, ← integral_clamp4_rpow hc.le hb hs,
        show (∫ x, F x ^ s ∂μ) = ∫ x, ∏ i, clamp4 (x i) ^ s ∂μ by rw [← hFpow], hμ,
        integral_fintype_prod_eq_pow (fun y => clamp4 y ^ s) (μ := ν), Fintype.card_fin, Complex.ofReal_pow]
  have hmom' : ∀ m, P.moment m = C * ∫ x, (F x : ℂ) ^ m ∂μ := fun m => by
    rw [hmom, ← hint_c m (by have := m.cast_nonneg (α := ℝ); linarith)]
    congr 2
    funext x
    rw [Real.rpow_natCast]; push_cast; rfl
  have hj : ∀ w : ℝ, w + ((-1 : ℤ) : ℝ) / 2 = w - 1 / 2 := fun w => by push_cast; ring
  have hint : ∀ w : ℝ, 0 < w → Integrable (fun x => F x ^ (w + ((-1 : ℤ) : ℝ) / 2)) μ :=
    fun w hw => hint_s _ (by rw [hj]; linarith)
  have h1 : Tendsto (fun w : ℝ => w * (c * 4 ^ (w - 1 / 2) * (Gamma w * Gamma b / Gamma (w + b))))
      (𝓝[>] 0) (𝓝 (c / 2)) := by
    have h4 : Tendsto (fun w : ℝ => (4 : ℝ) ^ (w - 1 / 2)) (𝓝[>] 0) (𝓝 (1 / 2)) := by
      have hcont : Continuous fun w : ℝ => (4 : ℝ) ^ (w - 1 / 2) :=
        continuous_const.rpow (continuous_id.sub continuous_const) fun _ => Or.inl (by norm_num)
      have := hcont.tendsto 0
      rw [rpow_four_neg_half] at this
      exact this.mono_left nhdsWithin_le_nhds
    have := ((h4.const_mul c).mul (tendsto_mul_Gamma_ratio hb))
    rw [mul_one, ← mul_div_assoc, mul_one] at this
    exact this.congr fun w => by ring
  have hlim : Tendsto (fun w : ℝ => (w : ℂ) ^ k *
      ∫ x, ((F x ^ (w + ((-1 : ℤ) : ℝ) / 2) : ℝ) : ℂ) ∂μ) (𝓝[>] 0) (𝓝 (((c / 2 : ℝ) : ℂ) ^ k)) := by
    have := ((Complex.continuous_ofReal.tendsto _).comp h1).pow k
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hw : (0 : ℝ) < w := hw
    rw [hint_c _ (by rw [hj]; linarith), hj, show w - 1 / 2 + 1 / 2 = w by ring]
    simp only [Function.comp_apply]
    push_cast; ring
  exact mellin_period P μ hFm hpos hFb C hmom' (-1) hk hint hlim

/-! ## The binomial and Catalan values -/

open Nat in
theorem two_mul_factorial_eq (m : ℕ) : (2 * m)! = 2 ^ m * m ! * (2 * m - 1)‼ := by
  cases m with
  | zero => simp
  | succ n =>
    have h := Nat.factorial_eq_mul_doubleFactorial (2 * n + 1)
    rw [show 2 * n + 1 + 1 = 2 * (n + 1) by ring, Nat.doubleFactorial_two_mul] at h
    rw [h, show 2 * (n + 1) - 1 = 2 * n + 1 by omega]

open Nat in
theorem choose_mul_factorial_eq (m : ℕ) : (2 * m).choose m * m ! = 2 ^ m * (2 * m - 1)‼ := by
  have h := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
  rw [show 2 * m - m = m by omega, two_mul_factorial_eq] at h
  have hm : 0 < m ! := Nat.factorial_pos m
  have : (2 * m).choose m * m ! * m ! = 2 ^ m * (2 * m - 1)‼ * m ! := by rw [h]; ring
  exact Nat.eq_of_mul_eq_mul_right hm this

open Nat in
theorem binom_gamma (m : ℕ) :
    (1 : ℝ) * 4 ^ (m : ℝ) * (Gamma (m + 1 / 2) * Gamma (1 / 2) / Gamma (m + 1 / 2 + 1 / 2)) =
      π * ((2 * m).choose m : ℕ) := by
  rw [Real.Gamma_nat_add_half, Real.Gamma_one_half_eq, show (m : ℝ) + 1 / 2 + 1 / 2 = m + 1 by ring,
    Real.Gamma_nat_eq_factorial, Real.rpow_natCast]
  have h := choose_mul_factorial_eq m
  have h' : ((2 * m).choose m : ℝ) * (m ! : ℝ) = 2 ^ m * ((2 * m - 1)‼ : ℝ) := by exact_mod_cast h
  have h4 : (4 : ℝ) ^ m = 2 ^ m * 2 ^ m := by rw [← mul_pow]; norm_num
  have hf : (m ! : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
  have h2 : (2 : ℝ) ^ m ≠ 0 := by positivity
  rw [h4]
  field_simp
  rw [Real.sq_sqrt Real.pi_pos.le]
  linear_combination (-π) * h'

open Nat in
theorem catalan_gamma (m : ℕ) :
    (2 : ℝ) * 4 ^ (m : ℝ) * (Gamma (m + 1 / 2) * Gamma (3 / 2) / Gamma (m + 1 / 2 + 3 / 2)) =
      π * (catalan m : ℕ) := by
  have h32 : Gamma (3 / 2) = √π / 2 := by
    have := Real.Gamma_nat_add_half 1
    norm_num at this
    exact this
  rw [Real.Gamma_nat_add_half, h32, show (m : ℝ) + 1 / 2 + 3 / 2 = (m + 1 : ℕ) + 1 by push_cast; ring,
    Real.Gamma_nat_eq_factorial, Real.rpow_natCast]
  have h := choose_mul_factorial_eq m
  have hc := succ_mul_catalan_eq_centralBinom m
  rw [Nat.centralBinom_eq_two_mul_choose] at hc
  have h' : ((2 * m).choose m : ℝ) * (m ! : ℝ) = 2 ^ m * ((2 * m - 1)‼ : ℝ) := by exact_mod_cast h
  have hc' : ((m : ℝ) + 1) * (catalan m : ℝ) = ((2 * m).choose m : ℝ) := by exact_mod_cast hc
  have hfac : (((m + 1) ! : ℕ) : ℝ) = ((m : ℝ) + 1) * (m ! : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have h4 : (4 : ℝ) ^ m = 2 ^ m * 2 ^ m := by rw [← mul_pow]; norm_num
  have hf : (m ! : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (2 : ℝ) ^ m ≠ 0 := by positivity
  rw [hfac, h4]
  field_simp
  rw [Real.sq_sqrt Real.pi_pos.le]
  linear_combination (-π) * h' + (-π * m !) * hc'

/-- `π^r / π^k · q ∈ 𝒫` with `q⁻¹ ∈ 𝒫` and `r < k` is impossible. -/
theorem not_mem_of_pi_pow {r k : ℕ} (hrk : r < k) {q : ℂ} (hq : q ≠ 0)
    (hq' : q⁻¹ ∈ Problem26.KZ.periodRing)
    (h : (Real.pi : ℂ) ^ r / (Real.pi : ℂ) ^ k * q ∈ Problem26.KZ.periodRing) : False := by
  obtain ⟨d, rfl⟩ : ∃ d, k = r + 1 + d := ⟨k - r - 1, by omega⟩
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  apply inv_pi_not_mem
  have := mul_mem (mul_mem h hq') (pow_mem Problem26.KZ.pi_mem_periodRing d)
  convert this using 1
  field_simp
  ring

/-- **Necessity for binomial powers.** For `r < k`, `π^r (2m choose m)^k` is not a moment
sequence of a semialgebraic pair. -/
theorem binom_pow_not_moment {r k : ℕ} (hk : 1 ≤ k) (hrk : r < k) (P : SemialgPair) :
    ¬ ∀ m : ℕ, P.moment m = (Real.pi : ℂ) ^ r * (((2 * m).choose m : ℕ) : ℂ) ^ k := by
  intro h
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have := beta_obstruction (b := 1 / 2) (c := 1) (by norm_num) one_pos P hk
    ((Real.pi : ℂ) ^ r / (Real.pi : ℂ) ^ k) fun m => by
      rw [h m, binom_gamma]; push_cast; field_simp; ring
  refine not_mem_of_pi_pow hrk (q := ((1 / 2 : ℝ) : ℂ) ^ k) (by simp) ?_ this
  have : (((1 / 2 : ℝ) : ℂ) ^ k)⁻¹ = ((2 ^ k : ℕ) : ℂ) := by
    push_cast; field_simp; rw [← mul_pow]; norm_num
  rw [this]; exact natCast_mem _ _

/-- **Necessity for Catalan powers.** For `r < k`, `π^r C_m^k` is not a moment sequence of a
semialgebraic pair. -/
theorem catalan_pow_not_moment {r k : ℕ} (hk : 1 ≤ k) (hrk : r < k) (P : SemialgPair) :
    ¬ ∀ m : ℕ, P.moment m = (Real.pi : ℂ) ^ r * ((catalan m : ℕ) : ℂ) ^ k := by
  intro h
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have := beta_obstruction (b := 3 / 2) (c := 2) (by norm_num) two_pos P hk
    ((Real.pi : ℂ) ^ r / (Real.pi : ℂ) ^ k) fun m => by
      rw [h m, catalan_gamma]; push_cast; field_simp; ring
  refine not_mem_of_pi_pow hrk (q := ((2 / 2 : ℝ) : ℂ) ^ k) (by simp) ?_ this
  simp

end SemialgMoments

end
