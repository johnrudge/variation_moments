module

public import SemialgMoments.New.ThmCDens
public import SemialgMoments.New.BinomDim
public import SemialgMoments.New.Stieltjes

/-!
# The lower bound of Corollary `binom` from the density hypothesis

`beta_level`: if `P.moment m = C · (c 4^m Γ(m+1/2) Γ(b)/Γ(m+1/2+b))^k` and every component of `P`
has at most `n` variables, then `k ≤ n` and `C (c/2)^k ∈ 𝒮_{n-k}`. This is the manuscript's
argument: the Mellin transform has a pole of order `k` at `-1/2`, and Theorem C (`coeff_level`)
places its leading coefficient. It assumes `DensHyp n` and the mass bound `MassHyp (n-1)`.

Consequences, with Proposition `pilevel` (`ℓ(π^j) = j`, `pi_pow_not_mem_saSpan`):
`binom_level`, `catalan_level` (`mdim ≥ r`), and the exact values `binom_mdim_eq`,
`catalan_mdim_eq` (`mdim(π^r X_m^k) = r` for `r ≥ k ≥ 1`), which finish Corollary `binom`(2) up
to these hypotheses.
-/

open MeasureTheory Set Filter Topology Real
open OAI.NumberTheory.Transcendence SemialgMoments.ArithVar

@[expose] public section
noncomputable section

namespace SemialgMoments

/-- The real Gamma function is real-analytic on `(0, ∞)`. -/
theorem analyticAt_Gamma_of_pos {s : ℝ} (hs : 0 < s) : AnalyticAt ℝ Gamma s := by
  have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hd : DifferentiableOn ℂ Complex.Gamma {z : ℂ | 0 < z.re} := fun z hz =>
    (Complex.differentiableAt_Gamma z fun m h => by
      have := congrArg Complex.re h
      simp only [Complex.neg_re, Complex.natCast_re] at this
      have : (0 : ℝ) ≤ m := m.cast_nonneg
      simp only [Set.mem_ofPred_eq] at hz
      linarith).differentiableWithinAt
  have hA : AnalyticAt ℂ Complex.Gamma (s : ℂ) :=
    hd.analyticAt (hU.mem_nhds (by simpa using hs))
  have h1 : AnalyticAt ℝ (fun x : ℝ => (Complex.Gamma (x : ℂ)).re) s :=
    Complex.reCLM.analyticAt _ |>.comp (hA.restrictScalars.comp (Complex.ofRealCLM.analyticAt s))
  refine h1.congr (Eventually.of_forall fun x => ?_)
  simp [Complex.Gamma_ofReal]

theorem analyticAt_four_rpow (w₀ : ℝ) : AnalyticAt ℝ (fun w : ℝ => (4 : ℝ) ^ (w - 1 / 2)) w₀ := by
  have h : AnalyticAt ℝ (fun w : ℝ => Real.exp (Real.log 4 * (w - 1 / 2))) w₀ :=
    analyticAt_rexp.comp (analyticAt_const.mul (analyticAt_id.sub analyticAt_const))
  refine h.congr (Eventually.of_forall fun w => ?_)
  simp [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4), mul_comm]

/-- **Theorem C for Beta-type moments.** -/
theorem beta_level {n : ℕ} (hD : DensHyp n) (hM : ∀ q, n = q + 1 → MassHyp q) {b c : ℝ}
    (hb : 0 < b) (hc : 0 < c) (P : SemialgPair) (hN : ∀ i, P.N i ≤ n) {k : ℕ} (hk : 1 ≤ k)
    (C : ℂ) (hC : C ≠ 0)
    (hmom : ∀ m : ℕ, P.moment m = C * ((c * 4 ^ (m : ℝ) *
      (Gamma (m + 1 / 2) * Gamma b / Gamma (m + 1 / 2 + b)) : ℝ) : ℂ) ^ k) :
    k ≤ n ∧ C * ((c / 2 : ℝ) : ℂ) ^ k ∈ saSpan (n - k) := by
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
  have hβ : ∀ w : ℝ, w - (((-1 / 2 : ℚ)) : ℝ) - 1 = w - 1 / 2 := fun w => by push_cast; ring
  set G : ℝ → ℝ := fun w => c * 4 ^ (w - 1 / 2) * (Gamma (w + 1) * Gamma b / Gamma (w + b))
    with hG
  have hGa : AnalyticAt ℝ G 0 := by
    have hΓ1 : AnalyticAt ℝ Gamma (0 + 1) := by simpa using analyticAt_Gamma_of_pos one_pos
    have hΓb : AnalyticAt ℝ Gamma (0 + b) := by simpa using analyticAt_Gamma_of_pos hb
    have h1 : AnalyticAt ℝ (fun w : ℝ => Gamma (w + 1)) 0 :=
      AnalyticAt.comp (f := fun w : ℝ => w + 1) (x := 0) hΓ1 (analyticAt_id.add analyticAt_const)
    have h2 : AnalyticAt ℝ (fun w : ℝ => Gamma (w + b)) 0 :=
      AnalyticAt.comp (f := fun w : ℝ => w + b) (x := 0) hΓb (analyticAt_id.add analyticAt_const)
    exact (analyticAt_const.mul (analyticAt_four_rpow 0)).mul
      ((h1.mul analyticAt_const).div h2 (by simpa using (Real.Gamma_pos_of_pos hb).ne'))
  have hG0 : G 0 = c / 2 := by
    simp only [hG, zero_add, Real.Gamma_one, rpow_four_neg_half, one_mul,
      div_self (Real.Gamma_pos_of_pos hb).ne']
    ring
  have hres := coeff_level hD hM P hN μ hFm hpos (B₀ := 4 ^ k) hFb C hmom' (-1 / 2 : ℚ)
    (fun w hw => by rw [hβ]; exact hint_s _ (by linarith)) hk
    (g := fun w => ((G w : ℝ) : ℂ) ^ k) ((mel_ofReal_an hGa).pow k)
    (fun w hw => by
      rw [hβ, hint_c _ (by linarith), ← mul_pow]
      congr 1
      rw [show w - 1 / 2 + 1 / 2 = w by ring, hG]
      beta_reduce
      rw [Real.Gamma_add_one hw.ne']
      push_cast; ring)
    (by simp only [hG0]; exact mul_ne_zero hC (pow_ne_zero _ (by
      exact_mod_cast (div_pos hc two_pos).ne')))
  simpa only [hG0] using hres

/-- If `π^j` lies in `𝒮_d`, then `j ≤ d` (Proposition `pilevel`). -/
theorem pi_pow_le_of_mem {j d : ℕ} (h : (Real.pi : ℂ) ^ j ∈ saSpan d) : j ≤ d := by
  by_contra hlt
  push Not at hlt
  obtain ⟨e, rfl⟩ : ∃ e, j = e + 1 := ⟨j - 1, by omega⟩
  exact pi_pow_not_mem_saSpan e (saSpan_mono (by omega) h)

/-- The common step: `π^r/π^k · q^k ∈ 𝒮_{n-k}` with `q⁻¹ ∈ ℚ̄`. -/
theorem le_of_pi_level {r k n : ℕ} (hkr : k ≤ r) (hkn : k ≤ n) {q : ℂ} (hq : q ≠ 0)
    (hqinv : q⁻¹ ^ k ∈ Problem26.KZ.Qbar)
    (h : (Real.pi : ℂ) ^ r / (Real.pi : ℂ) ^ k * q ^ k ∈ saSpan (n - k)) : r ≤ n := by
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h2 := qbar_mul_mem_saSpan hqinv h
  have he : q⁻¹ ^ k * ((Real.pi : ℂ) ^ r / (Real.pi : ℂ) ^ k * q ^ k) = (Real.pi : ℂ) ^ (r - k) := by
    rw [← Nat.sub_add_cancel hkr, pow_add, Nat.add_sub_cancel, inv_pow]
    field_simp
  rw [he] at h2
  have := pi_pow_le_of_mem h2
  omega

/-- **Corollary `binom`(2), lower bound, for `C(2m,m)`**, from `DensHyp n` and the mass bound. -/
theorem binom_level {r k n : ℕ} (hk : 1 ≤ k) (hD : DensHyp n) (hM : ∀ q, n = q + 1 → MassHyp q)
    (h : ArithVar.HasPres n (fun m => (Real.pi : ℂ) ^ r * (((2 * m).choose m : ℕ) : ℂ) ^ k)) :
    r ≤ n := by
  obtain ⟨P, hN, hP⟩ := h
  have hkr : k ≤ r := by
    by_contra hlt
    exact binom_pow_not_moment hk (by omega) P hP
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  obtain ⟨hkn, hmem⟩ := beta_level hD hM (b := 1 / 2) (c := 1) (by norm_num) one_pos P hN hk
    ((Real.pi : ℂ) ^ r / (Real.pi : ℂ) ^ k) (div_ne_zero (pow_ne_zero _ hπ) (pow_ne_zero _ hπ))
    fun m => by rw [hP m, binom_gamma]; push_cast; field_simp; ring
  refine le_of_pi_level hkr hkn (q := ((1 / 2 : ℝ) : ℂ)) (by norm_num) ?_ hmem
  have : (((1 / 2 : ℝ) : ℂ)⁻¹) ^ k = ((2 ^ k : ℕ) : ℂ) := by push_cast; norm_num
  rw [this]; exact natCast_mem _ _

/-- **Corollary `binom`(2), lower bound, for Catalan numbers.** -/
theorem catalan_level {r k n : ℕ} (hk : 1 ≤ k) (hD : DensHyp n) (hM : ∀ q, n = q + 1 → MassHyp q)
    (h : ArithVar.HasPres n (fun m => (Real.pi : ℂ) ^ r * ((catalan m : ℕ) : ℂ) ^ k)) :
    r ≤ n := by
  obtain ⟨P, hN, hP⟩ := h
  have hkr : k ≤ r := by
    by_contra hlt
    exact catalan_pow_not_moment hk (by omega) P hP
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  obtain ⟨hkn, hmem⟩ := beta_level hD hM (b := 3 / 2) (c := 2) (by norm_num) two_pos P hN hk
    ((Real.pi : ℂ) ^ r / (Real.pi : ℂ) ^ k) (div_ne_zero (pow_ne_zero _ hπ) (pow_ne_zero _ hπ))
    fun m => by rw [hP m, catalan_gamma]; push_cast; field_simp; ring
  refine le_of_pi_level hkr hkn (q := ((2 / 2 : ℝ) : ℂ)) (by norm_num) ?_ hmem
  simp

/-- **Corollary `binom`(2)**: `mdim(π^r C(2m,m)^k) = r` for `r ≥ k ≥ 1`, from `DensHyp` and the
mass bound of Lemma `growth`. -/
theorem binom_mdim_eq {r k : ℕ} (hk : 1 ≤ k) (hkr : k ≤ r) (hD : ∀ n, DensHyp n)
    (hM : ∀ q, MassHyp q) :
    ArithVar.mdim (fun m => (Real.pi : ℂ) ^ r * (((2 * m).choose m : ℕ) : ℂ) ^ k) = r :=
  le_antisymm (binom_mdim_le hkr) (le_iInf₂ fun n hn => by
    exact_mod_cast binom_level hk (hD n) (fun q _ => hM q) hn)

theorem catalan_mdim_eq {r k : ℕ} (hk : 1 ≤ k) (hkr : k ≤ r) (hD : ∀ n, DensHyp n)
    (hM : ∀ q, MassHyp q) :
    ArithVar.mdim (fun m => (Real.pi : ℂ) ^ r * ((catalan m : ℕ) : ℂ) ^ k) = r :=
  le_antisymm (catalan_mdim_le hkr) (le_iInf₂ fun n hn => by
    exact_mod_cast catalan_level hk (hD n) (fun q _ => hM q) hn)

/-- **Corollary `binom`(2) from Corollary `rays`(2)**: `DensHyp` is replaced by `RaysHyp` through
the proved Lemma `stieltjes` (`densHyp_of_raysHyp`). -/
theorem binom_mdim_eq_of_rays {r k : ℕ} (hk : 1 ≤ k) (hkr : k ≤ r) (hR : ∀ n, RaysHyp n)
    (hM : ∀ q, MassHyp q) :
    ArithVar.mdim (fun m => (Real.pi : ℂ) ^ r * (((2 * m).choose m : ℕ) : ℂ) ^ k) = r :=
  binom_mdim_eq hk hkr (fun n => densHyp_of_raysHyp (hR n)) hM

theorem catalan_mdim_eq_of_rays {r k : ℕ} (hk : 1 ≤ k) (hkr : k ≤ r) (hR : ∀ n, RaysHyp n)
    (hM : ∀ q, MassHyp q) :
    ArithVar.mdim (fun m => (Real.pi : ℂ) ^ r * ((catalan m : ℕ) : ℂ) ^ k) = r :=
  catalan_mdim_eq hk hkr (fun n => densHyp_of_raysHyp (hR n)) hM

end SemialgMoments
