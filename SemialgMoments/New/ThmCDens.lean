module

public import SemialgMoments.New.ArithVarMain
public import SemialgMoments.New.BinomMellin

/-!
# Theorem C at a pole of the Mellin transform, from the density hypothesis

The proof of Theorem C in the variation manuscript (§6.2) has two steps.

1. **Density.** If `ν` is a finite measure on `[0,c]` whose moments have a presentation of
   dimension at most `n`, then near `0` the measure has a density `P ∈ ℐ_{n-1}` (`P = 0` if
   `n = 0`). This combines Lemma `stieltjes` with Corollary `rays`(2) on the ray `s = r`.
2. **Coefficients.** The Laurent coefficients of the Mellin transform of `ν` at a pole are the
   expansion coefficients of `P`, so Proposition `moving` puts them in `𝒮_{n-h}`.

Step 1 is the hypothesis `DensHyp n`, stated for measures `C · (f₀)_* μ`. `New/Stieltjes.lean` proves
Lemma `stieltjes`, which derives `DensHyp` from `RaysHyp` (Corollary `rays`(2) alone). Step 2 is proved here:
`coeff_level` derives the `Mellin side` of `P` from the Mellin transform of `ν` and applies
`coeff_mem_of_mellinSide`, the proved part of Proposition `moving`. It treats a pole at
`-β-1` (`β ∈ ℚ`) whose principal part comes from a function analytic at the pole, and its
conclusion is about the leading coefficient. The case `n = 0` is included.
-/

open MeasureTheory Set Filter Topology Real Asymptotics
open OAI.NumberTheory.Transcendence

@[expose] public section
noncomputable section

namespace SemialgMoments.ArithVar

/-- **Lemma `stieltjes` + Corollary `rays`(2) on the ray `s = r`**, as a hypothesis: if the
moments of `C · (f₀)_* μ` (`f₀ > 0` a.e., bounded) have a presentation of dimension at most `n`,
then near `0` this measure has a density `P`, with `P ∈ ℐ_{n-1}`, and `P = 0` if `n = 0`. -/
def DensHyp (n : ℕ) : Prop :=
  ∀ (P : SemialgPair), (∀ i, P.N i ≤ n) →
    ∀ {α : Type} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ] (f₀ : α → ℝ) (C : ℂ),
      Measurable f₀ → (∀ᵐ x ∂μ, 0 < f₀ x) → (∃ B, ∀ x, |f₀ x| ≤ B) →
      (∀ m, P.moment m = C * ∫ x, (f₀ x : ℂ) ^ m ∂μ) →
      ∃ ε : ℝ, 0 < ε ∧ ∃ Pd : ℝ → ℂ, (n = 0 → ∀ r ∈ Ioo (0 : ℝ) ε, Pd r = 0) ∧
        (∀ q, n = q + 1 → InI q Pd) ∧ IntegrableOn Pd (Ioo (0 : ℝ) ε) ∧
        ∀ φ : ℝ → ℝ, Measurable φ → (∃ B, ∀ x, |φ x| ≤ B) →
          C * ∫ x, (((Ioo (0 : ℝ) ε).indicator φ (f₀ x) : ℝ) : ℂ) ∂μ =
            ∫ r in Ioo (0 : ℝ) ε, (φ r : ℂ) * Pd r

/-! ### Principal parts of analytic quotients -/

/-- If `g` is analytic at `0`, then `g(w)/w^k` has a principal part at `0+` whose top coefficient
is `g(0)`, in the normalisation of `polarPart`. -/
theorem polar_of_analytic {g : ℝ → ℂ} (hg : AnalyticAt ℝ g 0) {k : ℕ} (hk : 1 ≤ k) :
    ∃ A : ℕ → ℂ, A (k - 1) = (-1) ^ (k - 1) / ((k - 1).factorial : ℂ) * g 0 ∧
      (fun w : ℝ => g w / (w : ℂ) ^ k - polarPart A (k - 1) w) =O[𝓝[>] (0 : ℝ)]
        fun _ : ℝ => (1 : ℝ) := by
  obtain ⟨p, hp⟩ := hg
  set A : ℕ → ℂ := fun j => (-1) ^ j / (j.factorial : ℂ) * p.coeff (k - 1 - j) with hA
  have hc0 : p.coeff 0 = g 0 := by
    rw [FormalMultilinearSeries.coeff]
    simpa using hp.coeff_zero (fun _ => 1)
  refine ⟨A, by simp [hA, hc0], ?_⟩
  have hT := hp.isBigO_sub_partialSum_pow k
  simp only [zero_add] at hT
  have hT' : (fun y : ℝ => g y - p.partialSum k y) =O[𝓝[>] (0 : ℝ)] fun y => ‖y‖ ^ k :=
    hT.mono nhdsWithin_le_nhds
  -- divide by `w^k`
  have hdiv : (fun w : ℝ => (g w - p.partialSum k w) / (w : ℂ) ^ k) =O[𝓝[>] (0 : ℝ)]
      fun _ : ℝ => (1 : ℝ) := by
    have hinv : (fun w : ℝ => ((w : ℂ) ^ k)⁻¹) =O[𝓝[>] (0 : ℝ)] fun w : ℝ => (‖w‖ ^ k)⁻¹ :=
      isBigO_of_le _ fun w => by simp [norm_inv, norm_pow]
    refine ((hT'.mul hinv).congr_left fun w => by rw [div_eq_mul_inv]).trans ?_
    refine isBigO_of_le' (c := 1) _ fun w => ?_
    rcases eq_or_ne w 0 with rfl | hw
    · simp [zero_pow (by omega : k ≠ 0)]
    · have : ‖w‖ ^ k ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 hw)
      rw [mul_inv_cancel₀ this]; simp
  refine hdiv.congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hw0 : (w : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hw)
  rw [sub_div, FormalMultilinearSeries.partialSum, polarPart]
  congr 1
  rw [Finset.sum_div, show k - 1 + 1 = k by omega, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : j < k := Finset.mem_range.1 hj
  simp only [hA, FormalMultilinearSeries.apply_eq_pow_smul_coeff]
  have hf : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hpow : (w : ℂ) ^ k = (w : ℂ) ^ (k - 1 - j) * (w : ℂ) ^ (j + 1) := by
    rw [← pow_add]; congr 1; omega
  rw [hpow, Complex.real_smul, Complex.ofReal_pow]
  have h1 : ((-1 : ℂ) ^ j) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  have e : (-1 : ℂ) ^ j / (j.factorial : ℂ) * p.coeff (k - 1 - j) * ((-1) ^ j * (j.factorial : ℂ))
      = p.coeff (k - 1 - j) := by
    rw [show (-1 : ℂ) ^ j / (j.factorial : ℂ) * p.coeff (k - 1 - j) * ((-1) ^ j * (j.factorial : ℂ))
        = p.coeff (k - 1 - j) * (((-1) ^ j) ^ 2 * ((j.factorial : ℂ) / (j.factorial : ℂ))) by ring,
      h1, div_self hf]
    ring
  rw [e]
  have hw1 : (w : ℂ) ^ (k - 1 - j) ≠ 0 := pow_ne_zero _ hw0
  field_simp

/-! ### Elementary bounds -/

theorem rpow_le_add_of_mem {a b x s : ℝ} (ha : 0 < a) (hx : x ∈ Icc a b) :
    x ^ s ≤ a ^ s + b ^ s := by
  have hb : 0 < b := ha.trans_le (hx.1.trans hx.2)
  rcases le_total 0 s with hs | hs
  · have := Real.rpow_le_rpow (ha.le.trans hx.1) hx.2 hs
    linarith [Real.rpow_nonneg ha.le s]
  · have := Real.rpow_le_rpow_of_nonpos ha hx.1 hs
    linarith [Real.rpow_nonneg hb.le s]

/-- `r^s P(r)` is integrable on `[a, ε)`, `a > 0`, if `r^L |P(r)|` is integrable on `(0, ε)`. -/
theorem integrableOn_Ico_rpow_mul {Pd : ℝ → ℂ} {a ε : ℝ} (ha : 0 < a) {L : ℕ}
    (hm : AEStronglyMeasurable Pd (volume.restrict (Ioo (0 : ℝ) ε)))
    (hL : IntegrableOn (fun r : ℝ => r ^ L * ‖Pd r‖) (Ioo (0 : ℝ) ε)) (s : ℝ) :
    IntegrableOn (fun r : ℝ => ((r ^ s : ℝ) : ℂ) * Pd r) (Ico a ε) := by
  have hsub : Ico a ε ⊆ Ioo (0 : ℝ) ε := fun r hr => ⟨ha.trans_le hr.1, hr.2⟩
  set K : ℝ := a ^ (s - L) + ε ^ (s - L)
  refine Integrable.mono' ((hL.mono_set hsub).const_mul K) ?_ ?_
  · refine (Measurable.aestronglyMeasurable ?_).mul (hm.mono_measure ?_)
    · exact Complex.measurable_ofReal.comp (measurable_id.pow_const s)
    · exact Measure.restrict_mono hsub le_rfl
  · refine (ae_restrict_iff' measurableSet_Ico).2 (Eventually.of_forall fun r hr => ?_)
    have hr0 : 0 < r := ha.trans_le hr.1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hr0 s)]
    have h1 : r ^ s = r ^ (s - L) * r ^ L := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hr0]; ring_nf
    rw [h1, mul_assoc]
    exact mul_le_mul_of_nonneg_right (rpow_le_add_of_mem ha ⟨hr.1, hr.2.le⟩)
      (mul_nonneg (pow_nonneg hr0.le _) (norm_nonneg _))

/-! ### The Mellin side of the density -/

section MellinSide

variable {α : Type} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {f₀ : α → ℝ}

/-- `1_{f₀ ≥ a} f₀^s` is integrable. -/
theorem integrable_indicator_Ici_rpow (hf₀ : Measurable f₀) {B₀ : ℝ} (hb : ∀ x, |f₀ x| ≤ B₀)
    {a : ℝ} (ha : 0 < a) (s : ℝ) :
    Integrable (fun x => (Ici a).indicator (fun u : ℝ => u ^ s) (f₀ x)) μ := by
  refine Integrable.of_bound (((measurable_id.pow_const s).indicator measurableSet_Ici).comp
    hf₀).aestronglyMeasurable (a ^ s + B₀ ^ s) (Eventually.of_forall fun x => ?_)
  by_cases hx : f₀ x ∈ Ici a
  · have hx0 : 0 < f₀ x := ha.trans_le hx
    have hxB : f₀ x ≤ B₀ := (le_abs_self _).trans (hb x)
    rw [indicator_of_mem hx, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hx0 s)]
    exact rpow_le_add_of_mem ha ⟨hx, hxB⟩
  · have hxB : 0 ≤ B₀ := (abs_nonneg _).trans (hb x)
    rw [indicator_of_notMem hx, norm_zero]
    exact add_nonneg (Real.rpow_nonneg ha.le s) (Real.rpow_nonneg hxB s)

/-- **The Mellin side of a density.** Let `C · (f₀)_* μ` have density `Pd` on `(0, ε₀)`. For every
`ε > 0` the truncated Mellin transform `∫_0^ε r^{w-β-1} Pd(r) dr` agrees, for large `w`, with a
function `H` analytic on `(0, ∞)` such that `H - C · ∫ f₀^{w-β-1} dμ` is bounded near `0+`. -/
theorem exists_H (hf₀ : Measurable f₀) (hpos : ∀ᵐ x ∂μ, 0 < f₀ x) {B₀ : ℝ}
    (hb : ∀ x, |f₀ x| ≤ B₀) (C : ℂ) (β : ℚ)
    (hint : ∀ w : ℝ, 0 < w → Integrable (fun x => f₀ x ^ (w - (β : ℝ) - 1)) μ)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) {Pd : ℝ → ℂ} (hPdi : IntegrableOn Pd (Ioo (0 : ℝ) ε₀))
    (hrel : ∀ φ : ℝ → ℝ, Measurable φ → (∃ B, ∀ x, |φ x| ≤ B) →
      C * ∫ x, (((Ioo (0 : ℝ) ε₀).indicator φ (f₀ x) : ℝ) : ℂ) ∂μ =
        ∫ r in Ioo (0 : ℝ) ε₀, (φ r : ℂ) * Pd r)
    {ε : ℝ} (hε : 0 < ε) {L : ℕ} (hm : AEStronglyMeasurable Pd (volume.restrict (Ioo (0 : ℝ) ε)))
    (hL : IntegrableOn (fun r : ℝ => r ^ L * ‖Pd r‖) (Ioo (0 : ℝ) ε)) :
    ∃ (w₁ : ℝ) (H : ℝ → ℂ), AnalyticOnNhd ℝ H (Ioi 0) ∧
      (∀ w : ℝ, w₁ ≤ w → mellinTr Pd β ε w = H w) ∧
      (fun w : ℝ => H w - C * ∫ x, ((f₀ x ^ (w - (β : ℝ) - 1) : ℝ) : ℂ) ∂μ) =O[𝓝[>] (0 : ℝ)]
        fun _ : ℝ => (1 : ℝ) := by
  set a := min ε ε₀ with ha_def
  have ha : 0 < a := lt_min hε hε₀
  have haε : a ≤ ε := min_le_left _ _
  have haε₀ : a ≤ ε₀ := min_le_right _ _
  -- the full Mellin transform
  set Mr : ℝ → ℝ := fun w => ∫ x, f₀ x ^ (w - (β : ℝ) - 1) ∂μ with hMr_def
  have hMr : AnalyticOnNhd ℝ Mr (Ioi 0) := by
    have hae : ∀ w : ℝ, (fun x => f₀ x ^ w * |f₀ x| ^ (-(β : ℝ) - 1)) =ᵐ[μ]
        fun x => f₀ x ^ (w - (β : ℝ) - 1) := fun w => by
      filter_upwards [hpos] with x hx
      rw [abs_of_pos hx, ← Real.rpow_add hx]; ring_nf
    have := analytic_mellin_real (μ := μ) (f₀ := f₀) (h := fun x => |f₀ x| ^ (-(β : ℝ) - 1)) hpos
      ((continuous_abs.measurable.comp hf₀).pow_const _) (fun x => Real.rpow_nonneg (abs_nonneg _) _)
      (fun w hw => (hint w hw).congr (hae w).symm)
    exact this.congr isOpen_Ioi fun w _ => integral_congr_ae (hae w)
  -- the part of the Mellin transform beyond `a`
  set Tr : ℝ → ℝ := fun w => ∫ x, (Ici a).indicator (fun u : ℝ => u ^ (w - (β : ℝ) - 1)) (f₀ x) ∂μ
    with hTr_def
  have hTr : ∀ w : ℝ, -1 < w → AnalyticAt ℝ Tr w := by
    set h₂ : α → ℝ := fun x => (Ici a).indicator (fun u : ℝ => u ^ (-(β : ℝ) - 2)) (f₀ x)
    have hpt : ∀ (w : ℝ) (x : α), f₀ x ^ w * h₂ x =
        (Ici a).indicator (fun u : ℝ => u ^ (w - (β : ℝ) - 2)) (f₀ x) := fun w x => by
      by_cases hx : f₀ x ∈ Ici a
      · simp only [h₂, indicator_of_mem hx]
        rw [← Real.rpow_add (ha.trans_le hx)]; ring_nf
      · simp only [h₂, indicator_of_notMem hx, mul_zero]
    have hG := analytic_mellin_real (μ := μ) (f₀ := f₀) (h := h₂) hpos
      (((measurable_id.pow_const _).indicator measurableSet_Ici).comp hf₀)
      (fun x => by
        by_cases hx : f₀ x ∈ Ici a
        · simp only [h₂, indicator_of_mem hx]; exact Real.rpow_nonneg (ha.le.trans hx) _
        · simp only [h₂, indicator_of_notMem hx, le_refl])
      (fun w _ => by
        simp_rw [hpt]
        exact integrable_indicator_Ici_rpow hf₀ hb ha _)
    intro w hw
    have hlin : AnalyticAt ℝ (fun v : ℝ => v + 1) w := analyticAt_id.add analyticAt_const
    have h1 : AnalyticAt ℝ ((fun w' : ℝ => ∫ x, f₀ x ^ w' * h₂ x ∂μ) ∘ fun v : ℝ => v + 1) w :=
      AnalyticAt.comp (f := fun v : ℝ => v + 1) (x := w)
        (hG (w + 1) (show (0 : ℝ) < w + 1 by linarith)) hlin
    refine h1.congr (Eventually.of_forall fun v => ?_)
    simp only [Function.comp_apply, hpt, hTr_def]
    congr 1; funext x; congr 2; funext u; ring_nf
  -- the part of the truncated Mellin transform beyond `a`
  have hsub : Ico a ε ⊆ Ioo (0 : ℝ) ε := fun r hr => ⟨ha.trans_le hr.1, hr.2⟩
  have hloc : LocallyIntegrableOn ((Ioo (0 : ℝ) ε).indicator fun r : ℝ =>
      ((r ^ (-(β : ℝ)) : ℝ) : ℂ) * (Ico a ε).indicator Pd r) (Ioi 0) := by
    have heq : ((Ioo (0 : ℝ) ε).indicator fun r : ℝ =>
        ((r ^ (-(β : ℝ)) : ℝ) : ℂ) * (Ico a ε).indicator Pd r) =
        (Ico a ε).indicator fun r : ℝ => ((r ^ (-(β : ℝ)) : ℝ) : ℂ) * Pd r := by
      funext r
      by_cases hr : r ∈ Ico a ε
      · rw [indicator_of_mem (hsub hr), indicator_of_mem hr, indicator_of_mem hr]
      · rw [indicator_of_notMem hr]
        by_cases hr' : r ∈ Ioo (0 : ℝ) ε
        · rw [indicator_of_mem hr', indicator_of_notMem hr, mul_zero]
        · rw [indicator_of_notMem hr']
    rw [heq]
    exact ((integrableOn_Ico_rpow_mul ha hm hL _).integrable_indicator
      measurableSet_Ico).locallyIntegrable.locallyIntegrableOn _
  have hR0 : (Ico a ε).indicator Pd =O[𝓝[>] (0 : ℝ)] fun r : ℝ => r ^ ((β : ℝ) + 1) := by
    have : (Ico a ε).indicator Pd =ᶠ[𝓝[>] (0 : ℝ)] fun _ => 0 := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ha)] with r hr
      exact indicator_of_notMem (fun h => absurd h.1 (not_le.2 hr)) _
    exact this.trans_isBigO (isBigO_zero _ _)
  obtain ⟨Rem, hRa, hRe⟩ := mel_rem ((Ico a ε).indicator Pd) (β : ℝ) (η := 1) ε hloc hR0
  have hRem : ∀ w : ℝ, -1 < w →
      Rem w = ∫ r in Ico a ε, ((r ^ (w - (β : ℝ) - 1) : ℝ) : ℂ) * Pd r := fun w hw => by
    rw [(hRe w hw).2]
    have : (fun r : ℝ => ((r ^ (w - (β : ℝ) - 1) : ℝ) : ℂ) * (Ico a ε).indicator Pd r) =
        (Ico a ε).indicator fun r : ℝ => ((r ^ (w - (β : ℝ) - 1) : ℝ) : ℂ) * Pd r := by
      funext r
      by_cases hr : r ∈ Ico a ε
      · rw [indicator_of_mem hr, indicator_of_mem hr]
      · rw [indicator_of_notMem hr, indicator_of_notMem hr, mul_zero]
    rw [this, setIntegral_indicator measurableSet_Ico, inter_eq_right.2 hsub]
  -- the function `H`
  refine ⟨|(β : ℝ)| + 2, fun w => C * (Mr w : ℂ) - C * (Tr w : ℂ) + Rem w, ?_, ?_, ?_⟩
  · intro w hw
    have hw0 : (0 : ℝ) < w := hw
    exact ((analyticAt_const.mul (mel_ofReal_an (hMr w hw))).sub
      (analyticAt_const.mul (mel_ofReal_an (hTr w (by linarith))))).add (hRa w (by linarith))
  · intro w hw
    set e : ℝ := w - (β : ℝ) - 1 with he
    have he1 : 1 ≤ e := by have := le_abs_self (β : ℝ); rw [he]; linarith
    have he0 : 0 ≤ e := by linarith
    have hw0 : 0 < w := by linarith [abs_nonneg (β : ℝ)]
    -- split `(0, ε)` at `a`
    have hint1 : IntegrableOn (fun r : ℝ => ((r ^ e : ℝ) : ℂ) * Pd r) (Ioo (0 : ℝ) a) := by
      refine (hPdi.mono_set (Ioo_subset_Ioo_right haε₀)).bdd_mul (c := a ^ e)
        (Complex.measurable_ofReal.comp (measurable_id.pow_const e)).aestronglyMeasurable ?_
      refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun r hr => ?_)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hr.1 e)]
      exact Real.rpow_le_rpow hr.1.le hr.2.le he0
    have hsplit : mellinTr Pd β ε w = (∫ r in Ioo (0 : ℝ) a, ((r ^ e : ℝ) : ℂ) * Pd r) +
        ∫ r in Ico a ε, ((r ^ e : ℝ) : ℂ) * Pd r := by
      rw [mellinTr, ← Ioo_union_Ico_eq_Ioo ha haε]
      exact setIntegral_union (Set.disjoint_left.2 fun r h1 h2 => absurd h2.1 (not_le.2 h1.2))
        measurableSet_Ico hint1 (integrableOn_Ico_rpow_mul ha hm hL e)
    -- the part below `a`, from the density
    set φ : ℝ → ℝ := (Ioo (0 : ℝ) a).indicator fun u => u ^ e with hφ
    have hφm : Measurable φ := (measurable_id.pow_const e).indicator measurableSet_Ioo
    have hφb : ∃ B, ∀ x, |φ x| ≤ B := ⟨a ^ e, fun u => by
      by_cases hu : u ∈ Ioo (0 : ℝ) a
      · rw [hφ, indicator_of_mem hu, abs_of_pos (Real.rpow_pos_of_pos hu.1 e)]
        exact Real.rpow_le_rpow hu.1.le hu.2.le he0
      · rw [hφ, indicator_of_notMem hu, abs_zero]; exact Real.rpow_nonneg ha.le e⟩
    have hφε : (Ioo (0 : ℝ) ε₀).indicator φ = φ := by
      funext u
      by_cases hu : u ∈ Ioo (0 : ℝ) a
      · exact indicator_of_mem (show u ∈ Ioo (0 : ℝ) ε₀ from ⟨hu.1, hu.2.trans_le haε₀⟩) _
      · rw [hφ, indicator_of_notMem hu]
        by_cases hu' : u ∈ Ioo (0 : ℝ) ε₀
        · rw [indicator_of_mem hu', indicator_of_notMem hu]
        · rw [indicator_of_notMem hu']
    have hlow := hrel φ hφm hφb
    rw [hφε] at hlow
    have hR : ∫ r in Ioo (0 : ℝ) ε₀, (φ r : ℂ) * Pd r =
        ∫ r in Ioo (0 : ℝ) a, ((r ^ e : ℝ) : ℂ) * Pd r := by
      have : (fun r : ℝ => (φ r : ℂ) * Pd r) =
          (Ioo (0 : ℝ) a).indicator fun r : ℝ => ((r ^ e : ℝ) : ℂ) * Pd r := by
        funext r
        by_cases hr : r ∈ Ioo (0 : ℝ) a
        · rw [hφ, indicator_of_mem hr, indicator_of_mem hr]
        · rw [hφ, indicator_of_notMem hr, indicator_of_notMem hr, Complex.ofReal_zero, zero_mul]
      rw [this, setIntegral_indicator measurableSet_Ioo,
        inter_eq_right.2 (Ioo_subset_Ioo_right haε₀)]
    have hT : Integrable (fun x => (Ici a).indicator (fun u : ℝ => u ^ e) (f₀ x)) μ :=
      integrable_indicator_Ici_rpow hf₀ hb ha e
    have hL' : ∫ x, ((φ (f₀ x) : ℝ) : ℂ) ∂μ = (Mr w : ℂ) - (Tr w : ℂ) := by
      rw [integral_complex_ofReal, ← Complex.ofReal_sub]
      congr 1
      rw [hMr_def, hTr_def]
      simp only
      rw [← integral_sub (hint w hw0) hT]
      refine integral_congr_ae ?_
      filter_upwards [hpos] with x hx
      by_cases hxa : f₀ x < a
      · rw [hφ, indicator_of_mem (show f₀ x ∈ Ioo (0 : ℝ) a from ⟨hx, hxa⟩),
          indicator_of_notMem (show f₀ x ∉ Ici a from not_le.2 hxa), sub_zero]
      · rw [hφ, indicator_of_notMem (show f₀ x ∉ Ioo (0 : ℝ) a from fun h => hxa h.2),
          indicator_of_mem (show f₀ x ∈ Ici a from not_lt.1 hxa)]
        simp [he]
    beta_reduce
    rw [hsplit, ← hR, ← hlow, hL', hRem w (by linarith)]
    ring
  · have hc : ContinuousAt (fun w : ℝ => -(C * (Tr w : ℂ)) + Rem w) 0 :=
      ((continuousAt_const.mul (mel_ofReal_an (hTr 0 (by norm_num))).continuousAt).neg).add
        (hRa 0 (by norm_num)).continuousAt
    refine (hc.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℝ |>.congr' ?_ EventuallyEq.rfl
    refine Eventually.of_forall fun w => ?_
    simp only
    rw [integral_complex_ofReal]
    ring

end MellinSide

/-! ### Theorem C at a pole -/

/-- **Theorem C, leading coefficient at a pole, from `DensHyp`.** Let the moments of `C · (f₀)_* μ`
have a presentation of dimension at most `n`. Suppose that its Mellin transform
`∫ f₀^{w-β-1} dμ` (shifted so that the pole sits at `w = 0`) is `g(w)/w^k` with `g` analytic at
`0` and `C g(0) ≠ 0`. Then `k ≤ n` and `C g(0) ∈ 𝒮_{n-k}`. Hypotheses: `DensHyp n` (Lemma
`stieltjes` and Corollary `rays`(2)) and the mass bound of Lemma `growth`. -/
theorem coeff_level {n : ℕ} (hD : DensHyp n) (hM : ∀ q, n = q + 1 → MassHyp q)
    (P : SemialgPair) (hN : ∀ i, P.N i ≤ n) {α : Type} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {f₀ : α → ℝ} (hf₀ : Measurable f₀) (hpos : ∀ᵐ x ∂μ, 0 < f₀ x) {B₀ : ℝ}
    (hb : ∀ x, |f₀ x| ≤ B₀) (C : ℂ) (hmom : ∀ m, P.moment m = C * ∫ x, (f₀ x : ℂ) ^ m ∂μ)
    (β : ℚ) (hint : ∀ w : ℝ, 0 < w → Integrable (fun x => f₀ x ^ (w - (β : ℝ) - 1)) μ)
    {k : ℕ} (hk : 1 ≤ k) {g : ℝ → ℂ} (hg : AnalyticAt ℝ g 0)
    (hgM : ∀ w : ℝ, 0 < w → (w : ℂ) ^ k * ∫ x, ((f₀ x ^ (w - (β : ℝ) - 1) : ℝ) : ℂ) ∂μ = g w)
    (hCg : C * g 0 ≠ 0) :
    k ≤ n ∧ C * g 0 ∈ saSpan (n - k) := by
  obtain ⟨ε₀, hε₀, Pd, h0, hq, hPdi, hrel⟩ := hD P hN μ f₀ C hf₀ hpos ⟨B₀, hb⟩ hmom
  set Mell : ℝ → ℂ := fun w => ∫ x, ((f₀ x ^ (w - (β : ℝ) - 1) : ℝ) : ℂ) ∂μ with hMell
  have hCM : ∀ᶠ w in 𝓝[>] (0 : ℝ), C * Mell w = C * g w / (w : ℂ) ^ k := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hw0 : (w : ℂ) ^ k ≠ 0 := pow_ne_zero _ (by exact_mod_cast (ne_of_gt hw))
    rw [← hgM w hw]; simp only [hMell]; field_simp
  rcases n with _ | q
  · -- no density: the Mellin transform would be bounded at the pole
    exfalso
    obtain ⟨w₁, H, hHa, hHeq, hHb⟩ := exists_H hf₀ hpos hb C β hint hε₀ hPdi hrel hε₀ (L := 0)
      hPdi.aestronglyMeasurable
      (by refine hPdi.norm.congr (Eventually.of_forall fun r => ?_); simp)
    have hzero : ∀ w : ℝ, w₁ ≤ w → H w = 0 := fun w hw => by
      rw [← hHeq w hw, mellinTr]
      rw [setIntegral_congr_fun measurableSet_Ioo (g := fun _ => (0 : ℂ))
        fun r hr => by simp only; rw [h0 rfl r hr, mul_zero]]
      simp
    have hH0 : EqOn H 0 (Ioi 0) := by
      refine hHa.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_Ioi 0).isPreconnected
        (show max w₁ 1 + 1 ∈ Ioi (0 : ℝ) by
          simp only [mem_Ioi]; linarith [le_max_right w₁ 1]) ?_
      filter_upwards [Ioi_mem_nhds (show max w₁ 1 < max w₁ 1 + 1 by linarith)] with w hw
      exact hzero w ((le_max_left _ _).trans (le_of_lt hw))
    have hb1 : (fun w : ℝ => C * Mell w) =O[𝓝[>] (0 : ℝ)] fun _ : ℝ => (1 : ℝ) := by
      refine hHb.neg_left.congr' ?_ EventuallyEq.rfl
      filter_upwards [self_mem_nhdsWithin] with w hw
      rw [hH0 hw]; simp [hMell]
    have ht0 : Tendsto (fun w : ℝ => (w : ℂ) ^ k * (C * Mell w)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hpw : (fun w : ℝ => (w : ℂ) ^ k) =O[𝓝[>] (0 : ℝ)] fun w : ℝ => w ^ k :=
        isBigO_of_le _ fun w => by simp [norm_pow]
      refine (hpw.mul hb1).trans_tendsto ?_
      have : Tendsto (fun w : ℝ => w ^ k * 1) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) ^ k * 1)) :=
        ((continuous_id.pow k).mul continuous_const).tendsto 0
      rw [zero_pow (by omega : k ≠ 0), zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    have htg : Tendsto (fun w : ℝ => (w : ℂ) ^ k * (C * Mell w)) (𝓝[>] (0 : ℝ))
        (𝓝 (C * g 0)) := by
      refine ((hg.continuousAt.tendsto.const_mul C).mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      rw [← hgM w hw]; ring
    exact hCg (tendsto_nhds_unique htg ht0)
  · obtain ⟨K, hK⟩ := hq q rfl
    have hMB := hM q rfl K Pd hK
    obtain ⟨A, hA, hpol⟩ := polar_of_analytic (g := fun w => C * g w) (analyticAt_const.mul hg) hk
    have hside : MellinSide Pd β A (k - 1) := fun ε L hε hm hL => by
      obtain ⟨w₁, H, hHa, hHeq, hHb⟩ := exists_H hf₀ hpos hb C β hint hε₀ hPdi hrel hε hm hL
      refine ⟨w₁, 1, H, by simp, hHa, fun w hw => by simp [hHeq w hw], ?_⟩
      refine (hHb.add hpol).congr' ?_ EventuallyEq.rfl
      filter_upwards [hCM] with w hw
      simp only [Polynomial.map_one, Polynomial.eval_one, div_one]
      rw [← hw]; ring
    have hc := coeff_mem_of_mellinSide hK hMB β A (k - 1) hside (k - 1) le_rfl
    have hfac : ((k - 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have hA0 : A (k - 1) ≠ 0 := by
      rw [hA]; exact mul_ne_zero (div_ne_zero (pow_ne_zero _ (by norm_num)) hfac) hCg
    have hkq : k - 1 ≤ q := by
      by_contra h
      exact hA0 (hc.2 (by omega))
    refine ⟨by omega, ?_⟩
    have hCgA : C * g 0 = ((-1) ^ (k - 1) * ((k - 1).factorial : ℂ)) * A (k - 1) := by
      rw [hA]
      have h1 : ((-1 : ℂ) ^ (k - 1)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
      field_simp
      linear_combination (-(C * g 0)) * h1
    rw [hCgA, show q + 1 - k = q - (k - 1) by omega]
    refine qbar_mul_mem_saSpan (mul_mem (pow_mem (neg_mem (one_mem _)) _) (natCast_mem _ _)) hc.1

/-! ### Theorem C: every coefficient of a principal part -/

/-- The top coefficient of a bounded principal part vanishes. -/
theorem polarPart_top_eq_zero {A : ℕ → ℂ} {J : ℕ}
    (h : (fun w : ℝ => polarPart A J w) =O[𝓝[>] (0 : ℝ)] fun _ : ℝ => (1 : ℝ)) : A J = 0 := by
  set c : ℕ → ℂ := fun j => A j * ((-1) ^ j * (j.factorial : ℂ)) with hc
  have h1 : Tendsto (fun w : ℝ => (w : ℂ) ^ (J + 1) * polarPart A J w) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hpw : (fun w : ℝ => (w : ℂ) ^ (J + 1)) =O[𝓝[>] (0 : ℝ)] fun w : ℝ => w ^ (J + 1) :=
      isBigO_of_le _ fun w => by simp [norm_pow]
    refine (hpw.mul h).trans_tendsto ?_
    have : Tendsto (fun w : ℝ => w ^ (J + 1) * 1) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) ^ (J + 1) * 1)) :=
      ((continuous_id.pow _).mul continuous_const).tendsto 0
    rw [zero_pow (by omega), zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun w : ℝ => ∑ j ∈ Finset.range (J + 1), c j * (w : ℂ) ^ (J - j))
      (𝓝[>] (0 : ℝ)) (𝓝 (∑ j ∈ Finset.range (J + 1), c j * (0 : ℂ) ^ (J - j))) := by
    have hcont : Continuous fun w : ℝ => ∑ j ∈ Finset.range (J + 1), c j * (w : ℂ) ^ (J - j) := by
      fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have h2' : Tendsto (fun w : ℝ => (w : ℂ) ^ (J + 1) * polarPart A J w) (𝓝[>] (0 : ℝ))
      (𝓝 (∑ j ∈ Finset.range (J + 1), c j * (0 : ℂ) ^ (J - j))) := by
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hw0 : (w : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hw)
    rw [polarPart, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj : j ≤ J := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have hpow : (w : ℂ) ^ (J + 1) = (w : ℂ) ^ (J - j) * (w : ℂ) ^ (j + 1) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow, hc]
    field_simp
  have hval := tendsto_nhds_unique h2' h1
  rw [Finset.sum_eq_single J (fun j hj hjJ => by
      have : j < J := lt_of_le_of_ne (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) hjJ
      rw [zero_pow (by omega), mul_zero]) (fun h => absurd (Finset.self_mem_range_succ J) h),
    Nat.sub_self, pow_zero, mul_one, hc] at hval
  have hfac : ((-1 : ℂ) ^ J * (J.factorial : ℂ)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
  exact (mul_eq_zero.1 hval).resolve_right hfac

/-- **Uniqueness of principal parts**: a bounded principal part is zero. -/
theorem polarPart_eq_zero {A : ℕ → ℂ} : ∀ {J : ℕ},
    (fun w : ℝ => polarPart A J w) =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ => (1 : ℝ)) → ∀ j ≤ J, A j = 0
  | 0, h, j, hj => by
    obtain rfl : j = 0 := by omega
    exact polarPart_top_eq_zero h
  | J + 1, h, j, hj => by
    have htop := polarPart_top_eq_zero h
    have heq : (fun w : ℝ => polarPart A (J + 1) w) = fun w : ℝ => polarPart A J w := by
      funext w
      rw [polarPart, Finset.sum_range_succ, htop, zero_mul, zero_div, add_zero, polarPart]
    rcases Nat.lt_or_ge j (J + 1) with hjJ | hjJ
    · exact polarPart_eq_zero (heq ▸ h) j (by omega)
    · obtain rfl : j = J + 1 := by omega
      exact htop

/-- **Theorem C (coefficients), from `DensHyp`.** Let the moments of `C · (f₀)_* μ` have a
presentation of dimension at most `n`, and let its Mellin transform, shifted so that the point
`-β-1` (`β ∈ ℚ`) sits at `w = 0`, have the principal part `Σ_{j ≤ J} A_j (-1)^j j!/w^{j+1}` at
`0+`, with a bounded remainder. Then the coefficient `A_j` of `w^{-h}`, `h = j+1`, normalised as
in `polarPart`, lies in `𝒮_{n-h}`, and it vanishes for `h > n`: the poles have order at most
`n`. -/
theorem thmC_polar {n : ℕ} (hD : DensHyp n) (hM : ∀ q, n = q + 1 → MassHyp q)
    (P : SemialgPair) (hN : ∀ i, P.N i ≤ n) {α : Type} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {f₀ : α → ℝ} (hf₀ : Measurable f₀) (hpos : ∀ᵐ x ∂μ, 0 < f₀ x) {B₀ : ℝ}
    (hb : ∀ x, |f₀ x| ≤ B₀) (C : ℂ) (hmom : ∀ m, P.moment m = C * ∫ x, (f₀ x : ℂ) ^ m ∂μ)
    (β : ℚ) (hint : ∀ w : ℝ, 0 < w → Integrable (fun x => f₀ x ^ (w - (β : ℝ) - 1)) μ)
    (A : ℕ → ℂ) (J : ℕ)
    (hpol : (fun w : ℝ => C * (∫ x, ((f₀ x ^ (w - (β : ℝ) - 1) : ℝ) : ℂ) ∂μ) - polarPart A J w)
      =O[𝓝[>] (0 : ℝ)] fun _ : ℝ => (1 : ℝ)) :
    ∀ j ≤ J, A j ∈ saSpan (n - (j + 1)) ∧ (n < j + 1 → A j = 0) := by
  obtain ⟨ε₀, hε₀, Pd, h0, hq, hPdi, hrel⟩ := hD P hN μ f₀ C hf₀ hpos ⟨B₀, hb⟩ hmom
  rcases n with _ | q
  · -- `n = 0`: the density vanishes, so the Mellin transform is bounded and `A = 0`
    obtain ⟨w₁, H, hHa, hHeq, hHb⟩ := exists_H hf₀ hpos hb C β hint hε₀ hPdi hrel hε₀ (L := 0)
      hPdi.aestronglyMeasurable
      (by refine hPdi.norm.congr (Eventually.of_forall fun r => ?_); simp)
    have hzero : ∀ w : ℝ, w₁ ≤ w → H w = 0 := fun w hw => by
      rw [← hHeq w hw, mellinTr]
      rw [setIntegral_congr_fun measurableSet_Ioo (g := fun _ => (0 : ℂ))
        fun r hr => by simp only; rw [h0 rfl r hr, mul_zero]]
      simp
    have hH0 : EqOn H 0 (Ioi 0) := by
      refine hHa.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_Ioi 0).isPreconnected
        (show max w₁ 1 + 1 ∈ Ioi (0 : ℝ) by
          simp only [mem_Ioi]; linarith [le_max_right w₁ 1]) ?_
      filter_upwards [Ioi_mem_nhds (show max w₁ 1 < max w₁ 1 + 1 by linarith)] with w hw
      exact hzero w ((le_max_left _ _).trans (le_of_lt hw))
    have hb1 : (fun w : ℝ => C * ∫ x, ((f₀ x ^ (w - (β : ℝ) - 1) : ℝ) : ℂ) ∂μ)
        =O[𝓝[>] (0 : ℝ)] fun _ : ℝ => (1 : ℝ) := by
      refine hHb.neg_left.congr' ?_ EventuallyEq.rfl
      filter_upwards [self_mem_nhdsWithin] with w hw
      rw [hH0 hw]; simp
    have hA := polarPart_eq_zero ((hb1.sub hpol).congr_left fun w => by ring)
    intro j hj
    rw [hA j hj]
    exact ⟨zero_mem _, fun _ => rfl⟩
  · obtain ⟨K, hK⟩ := hq q rfl
    have hMB := hM q rfl K Pd hK
    have hside : MellinSide Pd β A J := fun ε L hε hm hL => by
      obtain ⟨w₁, H, hHa, hHeq, hHb⟩ := exists_H hf₀ hpos hb C β hint hε₀ hPdi hrel hε hm hL
      refine ⟨w₁, 1, H, by simp, hHa, fun w hw => by simp [hHeq w hw], ?_⟩
      refine (hHb.add hpol).congr' (Eventually.of_forall fun w => ?_) EventuallyEq.rfl
      simp only [Polynomial.map_one, Polynomial.eval_one, div_one]
      ring
    intro j hj
    have hc := coeff_mem_of_mellinSide hK hMB β A J hside j hj
    rw [show q + 1 - (j + 1) = q - j by omega]
    exact ⟨hc.1, fun h => hc.2 (by omega)⟩

end SemialgMoments.ArithVar
