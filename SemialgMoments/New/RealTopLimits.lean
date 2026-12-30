module

public import SemialgMoments.New.RealTopAbstract
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

/-!
# Perturbation of `∫ P^m` with `P` real: consequences on compact spaces

From the asymptotic formula `realTop_asymp` we deduce the limit along weakly convergent
subsequences, the limit when `G/P` is constant on the set of the maximisers of `|P|`, and the
non-vanishing when the values of `exp(G/P)` at the maximisers are in an open half plane.
-/

set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology Finset
open scoped Nat

@[expose] public section
noncomputable section

namespace SemialgMoments

variable {X : Type*} [MeasurableSpace X]

/-- The conclusion of `realTop_asymp`, for all admissible `r`. -/
def RealTopAsymp (μ : Measure X) (P : X → ℝ) (G : X → ℂ) (B : ℕ → ℂ) : Prop :=
  ∀ r r' : ℝ, 0 < r → r < r' → 0 < μ.real {x | r' ≤ |P x|} →
    Tendsto (fun m => (B m - realTopMain μ P G r m) / (absMoment μ P m : ℂ)) atTop (𝓝 0)

/-- `x` is a maximiser of `|P|`. -/
def IsAbsMax (P : X → ℝ) (x : X) : Prop := ∀ y, |P y| ≤ |P x|

variable [TopologicalSpace X] [CompactSpace X] [BorelSpace X]
  {μ : Measure X} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] {P : X → ℝ} {G : X → ℂ} {B : ℕ → ℂ}

theorem exists_abs_bound (hP : Continuous P) : ∃ MP, ∀ x, |P x| ≤ MP := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hP.continuousOn
  exact ⟨M, fun x => hM x (Set.mem_univ x)⟩

theorem exists_isAbsMax (hP : Continuous P) (hP0 : P ≠ 0) : ∃ x, IsAbsMax P x ∧ 0 < |P x| := by
  obtain ⟨y, hy⟩ := Function.ne_iff.1 hP0
  have : Nonempty X := ⟨y⟩
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hP.abs.continuousOn
  have hx' : IsAbsMax P x := fun z => hx (Set.mem_univ z)
  exact ⟨x, hx', (abs_pos.2 hy).trans_le (hx' y)⟩

theorem real_superlevel_pos (hP : Continuous P) {r : ℝ} {x : X} (hx : r < |P x|) :
    0 < μ.real {x | r ≤ |P x|} := by
  have ho : IsOpen {x | r < |P x|} := isOpen_lt continuous_const hP.abs
  have h1 := ho.measure_pos μ ⟨x, hx⟩
  exact ENNReal.toReal_pos (h1.trans_le (measure_mono fun y (hy : r < |P y|) =>
    show r ≤ |P y| from le_of_lt hy)).ne'
    (measure_ne_top _ _)

/-- Superlevel sets of `|P|` are in a given neighbourhood of the set of maximisers. -/
theorem exists_level (hP : Continuous P) (hP0 : P ≠ 0) {V : Set X} (hV : IsOpen V)
    (hmax : ∀ x, IsAbsMax P x → x ∈ V) :
    ∃ r r' : ℝ, 0 < r ∧ r < r' ∧ 0 < μ.real {x | r' ≤ |P x|} ∧ ∀ x, r ≤ |P x| → x ∈ V := by
  obtain ⟨x₀, hx₀, hpos⟩ := exists_isAbsMax hP hP0
  obtain ⟨M₁, hM₁, hM₁V⟩ : ∃ M₁ < |P x₀|, ∀ x ∉ V, |P x| ≤ M₁ := by
    rcases (Vᶜ).eq_empty_or_nonempty with h | h
    · exact ⟨0, hpos, fun x hx => absurd (show x ∈ Vᶜ from hx) (by simp [h])⟩
    · obtain ⟨x, hx, hxm⟩ := hV.isClosed_compl.isCompact.exists_isMaxOn h hP.abs.continuousOn
      refine ⟨|P x|, (hx₀ x).lt_of_ne fun he => hx (hmax x fun y => ?_), fun y hy => hxm hy⟩
      rw [he]; exact hx₀ y
  set N := max M₁ 0
  have hN : N < |P x₀| := max_lt hM₁ hpos
  have hN0 : 0 ≤ N := le_max_right _ _
  refine ⟨(N + |P x₀|) / 2, (N + 3 * |P x₀|) / 4, by linarith, by linarith,
    real_superlevel_pos hP (x := x₀) (by linarith), fun x hx => ?_⟩
  by_contra hxV
  have := (hM₁V x hxV).trans (le_max_left M₁ 0)
  change |P x| ≤ N at this
  linarith

/-- `exp(G/P)` made continuous. -/
def expReg (P : X → ℝ) (G : X → ℂ) (r : ℝ) (x : X) : ℂ :=
  Complex.exp (G x * ((P x / max (P x ^ 2) (r ^ 2) : ℝ) : ℂ))

theorem continuous_expReg (hP : Continuous P) (hG : Continuous G) {r : ℝ} (hr : 0 < r) :
    Continuous (expReg P G r) := by
  unfold expReg
  refine Complex.continuous_exp.comp (hG.mul (Complex.continuous_ofReal.comp ?_))
  exact hP.div ((hP.pow 2).max continuous_const) fun x =>
    (lt_of_lt_of_le (by positivity) (le_max_right _ _)).ne'

theorem expReg_eq {r : ℝ} (hr : 0 < r) {x : X} (hx : r ≤ |P x|) :
    expReg P G r x = Complex.exp (G x / P x) := by
  have h1 : r ^ 2 ≤ P x ^ 2 := by rw [← sq_abs (P x)]; gcongr
  have h2 : P x ≠ 0 := abs_pos.1 (hr.trans_le hx)
  rw [expReg, max_eq_left h1]
  congr 1
  push_cast
  have : (P x : ℂ) ≠ 0 := by exact_mod_cast h2
  field_simp

/-- Replacement of the main part by the integral of a continuous function. -/
theorem realTopMain_reg (hP : Continuous P) {r r' : ℝ} (hr : 0 < r)
    (hrr : r < r') (hμ : 0 < μ.real {x | r' ≤ |P x|}) {H : X → ℂ} (hH : Continuous H)
    (hHG : ∀ x, r ≤ |P x| → H x = Complex.exp (G x / P x)) :
    Tendsto (fun m => ((∫ x, (P x : ℂ) ^ m * H x ∂μ) - realTopMain μ P G r m) /
      (absMoment μ P m : ℂ)) atTop (𝓝 0) := by
  obtain ⟨MP, hMP⟩ := exists_abs_bound hP
  obtain ⟨MH, hMH⟩ := isCompact_univ.exists_bound_of_continuousOn hH.continuousOn
  have hMH' : ∀ x, ‖H x‖ ≤ MH := fun x => hMH x (Set.mem_univ x)
  have hms : MeasurableSet {x | r ≤ |P x|} := measurableSet_le measurable_const hP.abs.measurable
  have h1 := tendsto_small (μ := μ) hP.measurable hMP hr hrr hμ (MH * μ.real Set.univ) 0
  refine squeeze_zero_norm (fun m => ?_) h1
  have hSpos := absMoment_pos (μ := μ) hP.measurable hMP (hr.trans hrr) hμ m
  have e1 : realTopMain μ P G r m = ∫ x in {x | r ≤ |P x|}, (P x : ℂ) ^ m * H x ∂μ :=
    setIntegral_congr_fun hms fun x hx => by
      rw [hHG x hx]
  have e2 := integral_add_compl hms (integrable_ofReal_pow_mul (μ := μ) hP.measurable hMP hH.measurable hMH' m)
  rw [e1, ← e2, add_sub_cancel_left, norm_div, Complex.norm_real, Real.norm_of_nonneg hSpos.le]
  gcongr
  have h5 : ∀ x ∈ {x | r ≤ |P x|}ᶜ, ‖(P x : ℂ) ^ m * H x‖ ≤ r ^ m * MH := by
    intro x hx
    have hx' : |P x| ≤ r := (not_le.1 (show ¬ r ≤ |P x| from hx)).le
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    gcongr
    exact hMH' x
  have hX : Nonempty X := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp [Measure.eq_zero_of_isEmpty μ] at hμ
  have hMH0 : 0 ≤ MH := (norm_nonneg _).trans (hMH' hX.some)
  calc _ ≤ _ := norm_setIntegral_le_of_norm_le_const (μ := μ) (measure_lt_top _ _) h5
    _ ≤ r ^ m * MH * μ.real Set.univ :=
        mul_le_mul_of_nonneg_left (measureReal_mono (Set.subset_univ _)) (by positivity)
    _ = _ := by rw [Nat.sub_zero]; ring

/-- The asymptotic formula with a continuous integrand. -/
theorem RealTopAsymp.tendsto_reg (hB : RealTopAsymp μ P G B) (hP : Continuous P)
    {r r' : ℝ} (hr : 0 < r)
    (hrr : r < r') (hμ : 0 < μ.real {x | r' ≤ |P x|}) {H : X → ℂ} (hH : Continuous H)
    (hHG : ∀ x, r ≤ |P x| → H x = Complex.exp (G x / P x)) :
    Tendsto (fun m => (B m - ∫ x, (P x : ℂ) ^ m * H x ∂μ) / (absMoment μ P m : ℂ)) atTop (𝓝 0) := by
  have h := (hB r r' hr hrr hμ).sub (realTopMain_reg (μ := μ) hP hr hrr hμ hH hHG)
  rw [sub_zero] at h
  refine h.congr fun m => ?_
  rw [← sub_div]; congr 1; ring

theorem ofReal_pow_even (P : X → ℝ) (x : X) (l : ℕ) :
    (P x : ℂ) ^ (2 * l) = ((|P x| ^ (2 * l) : ℝ) : ℂ) := by
  rw [pow_mul, pow_mul, sq_abs]; push_cast; rfl

/-- **Half plane criterion.** If `Re (u exp(G/P)) > 0` at all maximisers of `|P|`, then
`Re (u B(2ℓ)/∫P^{2ℓ})` is bounded below by a positive constant for large `ℓ`. -/
theorem RealTopAsymp.eventually_re (hB : RealTopAsymp μ P G B) (hP : Continuous P)
    (hP0 : P ≠ 0) (hG : Continuous G) (u : ℂ)
    (hu : ∀ x, IsAbsMax P x → 0 < (u * Complex.exp (G x / P x)).re) :
    ∃ δ > 0, ∀ᶠ l : ℕ in atTop, δ ≤ (u * (B (2 * l) / (absMoment μ P (2 * l) : ℂ))).re := by
  obtain ⟨x₀, hx₀, hpos⟩ := exists_isAbsMax hP hP0
  obtain ⟨MP, hMP⟩ := exists_abs_bound hP
  -- a lower bound near the maximisers
  let ρ := |P x₀| / 2
  have hρ : 0 < ρ := by positivity
  have hcont := continuous_expReg hP hG hρ
  have hcu : Continuous fun x => (u * expReg P G ρ x).re :=
    Complex.continuous_re.comp (continuous_const.mul hcont)
  have hZ : IsCompact {x | |P x₀| ≤ |P x|} := (isClosed_le continuous_const hP.abs).isCompact
  have hZ' : ∀ x, |P x₀| ≤ |P x| → IsAbsMax P x := fun x hx y => (hx₀ y).trans hx
  obtain ⟨x₁, hx₁, hmin⟩ := hZ.exists_isMinOn ⟨x₀, le_refl |P x₀|⟩ hcu.continuousOn
  have hρle : ∀ x, |P x₀| ≤ |P x| → ρ ≤ |P x| := fun x hx => by simp only [ρ]; linarith
  set δ := (u * expReg P G ρ x₁).re with hδ
  have hδ0 : 0 < δ := by
    rw [hδ, expReg_eq hρ (hρle x₁ hx₁)]; exact hu x₁ (hZ' x₁ hx₁)
  let V : Set X := {x | δ / 2 < (u * expReg P G ρ x).re} ∩ {x | ρ < |P x|}
  have hV : IsOpen V := (isOpen_lt continuous_const hcu).inter (isOpen_lt continuous_const hP.abs)
  obtain ⟨r, r', hr, hrr, hμ, hrV⟩ := exists_level (μ := μ) hP hP0 hV fun x hx => by
    have h1 : |P x₀| ≤ |P x| := hx x₀
    have h2 : δ ≤ (u * expReg P G ρ x).re := hmin h1
    exact ⟨show δ / 2 < _ by linarith, show ρ < _ by simp only [ρ]; linarith⟩
  have hHG : ∀ x, r ≤ |P x| → expReg P G ρ x = Complex.exp (G x / P x) := fun x hx =>
    expReg_eq hρ (show ρ ≤ |P x| from le_of_lt (hrV x hx).2)
  have hlim := hB.tendsto_reg hP hr hrr hμ hcont hHG
  -- the part `|P| < r`
  obtain ⟨MH, hMH⟩ := isCompact_univ.exists_bound_of_continuousOn hcu.continuousOn
  have hMH' : ∀ x, |(u * expReg P G ρ x).re| ≤ MH := fun x => hMH x (Set.mem_univ x)
  have hMH0 : 0 ≤ MH := (abs_nonneg _).trans (hMH' x₀)
  have hsm := tendsto_small (μ := μ) hP.measurable hMP hr hrr hμ ((δ / 2 + MH) * μ.real Set.univ) 0
  have h2l : Tendsto (fun l : ℕ => 2 * l) atTop atTop :=
    tendsto_atTop_mono (fun l => by simp only [id]; omega) tendsto_id
  have hlim' := (((hlim.comp h2l).const_mul u).norm).eventually_lt_const
    (show ‖u * 0‖ < δ / 8 by rw [mul_zero, norm_zero]; linarith)
  have hsm' := (hsm.comp h2l).eventually_lt_const (show (0 : ℝ) < δ / 8 by linarith)
  refine ⟨δ / 4, by linarith, ?_⟩
  filter_upwards [hlim', hsm'] with l h1 h2
  have hSpos := absMoment_pos (μ := μ) hP.measurable hMP (hr.trans hrr) hμ (2 * l)
  simp only [Function.comp, Nat.sub_zero] at h1 h2
  rw [div_lt_iff₀ hSpos] at h2
  set I : ℂ := ∫ x, (P x : ℂ) ^ (2 * l) * expReg P G ρ x ∂μ with hI
  have hIre : (u * I).re = ∫ x, |P x| ^ (2 * l) * (u * expReg P G ρ x).re ∂μ := by
    obtain ⟨ME, hME⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
    have hint := integrable_ofReal_pow_mul (μ := μ) hP.measurable hMP hcont.measurable
      (fun x => hME x (Set.mem_univ x)) (2 * l)
    rw [hI, ← integral_const_mul]
    have := integral_re (hint.const_mul u)
    simp only [RCLike.re_eq_complex_re] at this
    rw [← this]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    beta_reduce
    rw [ofReal_pow_even, mul_left_comm, Complex.re_ofReal_mul]
  have hIlow : δ / 2 * absMoment μ P (2 * l) - (δ / 2 + MH) * μ.real Set.univ * r ^ (2 * l) ≤
      (u * I).re := by
    have e1 : δ / 2 * absMoment μ P (2 * l) - (δ / 2 + MH) * μ.real Set.univ * r ^ (2 * l) =
        ∫ x, (δ / 2 * |P x| ^ (2 * l) - (δ / 2 + MH) * r ^ (2 * l)) ∂μ := by
      rw [integral_sub ((integrable_absPow hP.measurable hMP _).const_mul _) (integrable_const _),
        integral_const_mul, integral_const, smul_eq_mul]
      simp only [absMoment]; ring
    rw [e1, hIre]
    refine integral_mono (((integrable_absPow hP.measurable hMP _).const_mul _).sub
      (integrable_const _)) ?_ fun x => ?_
    · refine Integrable.of_bound (C := MP ^ (2 * l) * MH)
        ((hP.abs.pow _).mul hcu).measurable.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
      rw [norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
      have := (abs_nonneg _).trans (hMP x)
      gcongr
      · exact hMP x
      · exact hMH' x
    · beta_reduce
      rcases le_or_gt r |P x| with h | h
      · have h3 : δ / 2 < (u * expReg P G ρ x).re := (hrV x h).1
        have h4 : 0 ≤ |P x| ^ (2 * l) := by positivity
        have h5 : 0 ≤ (δ / 2 + MH) * r ^ (2 * l) := by positivity
        nlinarith
      · have h3 := pow_le_pow_left₀ (abs_nonneg _) h.le (2 * l)
        have h4 : 0 ≤ |P x| ^ (2 * l) := by positivity
        have h5 := neg_le_of_abs_le (hMH' x)
        nlinarith
  have e3 : u * (B (2 * l) / (absMoment μ P (2 * l) : ℂ)) =
      u * ((B (2 * l) - I) / (absMoment μ P (2 * l) : ℂ)) +
        ((absMoment μ P (2 * l))⁻¹ : ℝ) * (u * I) := by
    push_cast; ring
  rw [e3, Complex.add_re, Complex.re_ofReal_mul]
  have h6 := neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans h1.le)
  have h7 : δ / 2 - δ / 8 ≤ (absMoment μ P (2 * l))⁻¹ * (u * I).re := by
    rw [inv_mul_eq_div, le_div_iff₀ hSpos]; linarith
  linarith

/-- Non-vanishing for large even `m` under the half plane condition. -/
theorem RealTopAsymp.eventually_ne_zero (hB : RealTopAsymp μ P G B) (hP : Continuous P)
    (hP0 : P ≠ 0) (hG : Continuous G) (u : ℂ)
    (hu : ∀ x, IsAbsMax P x → 0 < (u * Complex.exp (G x / P x)).re) :
    ∀ᶠ l : ℕ in atTop, B (2 * l) ≠ 0 := by
  obtain ⟨δ, hδ, h⟩ := hB.eventually_re hP hP0 hG u hu
  filter_upwards [h] with l hl h0
  rw [h0, zero_div, mul_zero, Complex.zero_re] at hl
  linarith

/-- **The limit along a weakly convergent subsequence** of the probability measures
`|P|^{2ℓ} μ/∫|P|^{2ℓ}`; the limit measure is supported on the set of the maximisers. -/
theorem RealTopAsymp.tendsto_of_weak (hB : RealTopAsymp μ P G B) (hP : Continuous P)
    (hP0 : P ≠ 0) (hG : Continuous G) {l : ℕ → ℕ} (hl : Tendsto l atTop atTop)
    {ν : Measure X} [IsFiniteMeasure ν]
    (hν : ∀ ψ : C(X, ℝ), Tendsto (fun j => (∫ x, |P x| ^ (2 * l j) * ψ x ∂μ) /
      absMoment μ P (2 * l j)) atTop (𝓝 (∫ x, ψ x ∂ν))) :
    (∀ᵐ x ∂ν, IsAbsMax P x) ∧
    Tendsto (fun j => B (2 * l j) / (absMoment μ P (2 * l j) : ℂ)) atTop
      (𝓝 (∫ x, Complex.exp (G x / P x) ∂ν)) := by
  obtain ⟨x₀, hx₀, hpos⟩ := exists_isAbsMax hP hP0
  obtain ⟨MP, hMP⟩ := exists_abs_bound hP
  have h2l : Tendsto (fun j => 2 * l j) atTop atTop :=
    tendsto_atTop_mono (fun j => by omega) hl
  have hsupp : ∀ r : ℝ, 0 < r → r < |P x₀| → ∀ᵐ x ∂ν, r ≤ |P x| := by
    intro r hr hr0
    let ψ : C(X, ℝ) := ⟨fun x => max (r - |P x|) 0, (continuous_const.sub hP.abs).max continuous_const⟩
    have hψ0 : ∀ x, 0 ≤ ψ x := fun x => le_max_right _ _
    have hμ : 0 < μ.real {x | (r + |P x₀|) / 2 ≤ |P x|} :=
      real_superlevel_pos hP (x := x₀) (by linarith)
    have h1 := (tendsto_small (μ := μ) hP.measurable hMP hr (show r < (r + |P x₀|) / 2 by linarith) hμ
      (r * μ.real Set.univ) 0).comp h2l
    have h2 : ∫ x, ψ x ∂ν ≤ 0 := by
      refine le_of_tendsto_of_tendsto' (hν ψ) h1 fun j => ?_
      have hSpos := absMoment_pos (μ := μ) hP.measurable hMP (by linarith) hμ (2 * l j)
      simp only [Function.comp, Nat.sub_zero]
      gcongr
      have h3 : ∀ x, |P x| ^ (2 * l j) * ψ x ≤ r * r ^ (2 * l j) := fun x => by
        rcases le_total r |P x| with h | h
        · have : ψ x = 0 := max_eq_right (by linarith)
          rw [this, mul_zero]; positivity
        · have h4 : ψ x ≤ r := max_le (by linarith [abs_nonneg (P x)]) hr.le
          rw [mul_comm]
          gcongr
      calc _ ≤ ∫ _, r * r ^ (2 * l j) ∂μ :=
            integral_mono_of_nonneg (Eventually.of_forall fun x => mul_nonneg (by positivity) (hψ0 x))
              (integrable_const _) (Eventually.of_forall h3)
        _ = _ := by rw [integral_const, smul_eq_mul]; ring
    obtain ⟨Mψ, hMψ⟩ := isCompact_univ.exists_bound_of_continuousOn ψ.continuous.continuousOn
    have h5 := (integral_eq_zero_iff_of_nonneg hψ0 (Integrable.of_bound (C := Mψ)
      ψ.continuous.measurable.aestronglyMeasurable
      (Eventually.of_forall fun x => hMψ x (Set.mem_univ x)))).1
      (le_antisymm h2 (integral_nonneg hψ0))
    filter_upwards [h5] with x hx
    have : r - |P x| ≤ ψ x := le_max_left _ _
    rw [hx] at this
    simp only [Pi.zero_apply] at this
    linarith
  have hmax : ∀ᵐ x ∂ν, IsAbsMax P x := by
    have h1 : ∀ᵐ x ∂ν, ∀ n : ℕ, |P x₀| * (1 - 1 / ((n : ℝ) + 2)) ≤ |P x| := by
      refine ae_all_iff.2 fun n => hsupp _ ?_ ?_
      · have : 1 / ((n : ℝ) + 2) < 1 := by
          rw [div_lt_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
        exact mul_pos hpos (by linarith)
      · have : 0 < 1 / ((n : ℝ) + 2) := by positivity
        nlinarith
    filter_upwards [h1] with x hx y
    refine (hx₀ y).trans ?_
    have h2 : Tendsto (fun n : ℕ => |P x₀| * (1 - 1 / ((n : ℝ) + 2))) atTop (𝓝 (|P x₀| * (1 - 0))) := by
      refine ((tendsto_const_nhds.div_atTop ?_).const_sub _).const_mul _
      exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    rw [sub_zero, mul_one] at h2
    exact le_of_tendsto' h2 hx
  refine ⟨hmax, ?_⟩
  let r := |P x₀| / 2
  have hr : 0 < r := by positivity
  have hμ : 0 < μ.real {x | 3 * |P x₀| / 4 ≤ |P x|} :=
    real_superlevel_pos hP (x := x₀) (by linarith)
  have hcont := continuous_expReg hP hG hr
  have h1 := (hB.tendsto_reg hP hr (show r < 3 * |P x₀| / 4 by simp only [r]; linarith) hμ hcont
    fun x hx => expReg_eq hr hx).comp h2l
  obtain ⟨ME, hME⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
  have hME' : ∀ x, ‖expReg P G r x‖ ≤ ME := fun x => hME x (Set.mem_univ x)
  have h2 : Tendsto (fun j => (∫ x, (P x : ℂ) ^ (2 * l j) * expReg P G r x ∂μ) /
      (absMoment μ P (2 * l j) : ℂ)) atTop (𝓝 (∫ x, expReg P G r x ∂ν)) := by
    have hre := hν ⟨fun x => (expReg P G r x).re, Complex.continuous_re.comp hcont⟩
    have him := hν ⟨fun x => (expReg P G r x).im, Complex.continuous_im.comp hcont⟩
    have h3 := (((Complex.continuous_ofReal.tendsto _).comp hre).add
      (((Complex.continuous_ofReal.tendsto _).comp him).mul_const Complex.I))
    have hνint : Integrable (expReg P G r) ν := Integrable.of_bound (C := ME)
      hcont.measurable.aestronglyMeasurable (Eventually.of_forall hME')
    simp only [ContinuousMap.coe_mk] at h3
    rw [show ((∫ x, (expReg P G r x).re ∂ν : ℝ) : ℂ) + ((∫ x, (expReg P G r x).im ∂ν : ℝ) : ℂ) *
      Complex.I = ∫ x, expReg P G r x ∂ν from integral_re_add_im hνint] at h3
    refine h3.congr fun j => ?_
    have hint := integrable_ofReal_pow_mul (μ := μ) hP.measurable hMP hcont.measurable hME' (2 * l j)
    have e := integral_re_add_im hint
    simp only [RCLike.re_eq_complex_re, RCLike.im_eq_complex_im,
      ofReal_pow_even, Complex.re_ofReal_mul, Complex.im_ofReal_mul] at e
    simp only [Function.comp, ofReal_pow_even]
    rw [← e]
    change _ = (_ + _ * Complex.I) / _
    simp only [Complex.coe_algebraMap]
    push_cast
    ring
  have h4 := h1.add h2
  rw [zero_add] at h4
  have e5 : ∫ x, expReg P G r x ∂ν = ∫ x, Complex.exp (G x / P x) ∂ν := by
    refine integral_congr_ae ?_
    filter_upwards [hmax] with x hx
    exact expReg_eq hr (by have := hx x₀; simp only [r]; linarith)
  rw [e5] at h4
  refine h4.congr fun j => ?_
  simp only [Function.comp]
  ring

/-- **The limit when `G/P` is constant on the set of the maximisers.** -/
theorem RealTopAsymp.tendsto_of_const (hB : RealTopAsymp μ P G B) (hP : Continuous P)
    (hP0 : P ≠ 0) (hG : Continuous G) {w : ℂ} (hw : ∀ x, IsAbsMax P x → G x / P x = w) :
    Tendsto (fun l : ℕ => B (2 * l) / (absMoment μ P (2 * l) : ℂ)) atTop (𝓝 (Complex.exp w)) := by
  obtain ⟨x₀, hx₀, hpos⟩ := exists_isAbsMax hP hP0
  obtain ⟨MP, hMP⟩ := exists_abs_bound hP
  let ρ := |P x₀| / 2
  have hρ : 0 < ρ := by positivity
  have hcont := continuous_expReg hP hG hρ
  have h2l : Tendsto (fun l : ℕ => 2 * l) atTop atTop :=
    tendsto_atTop_mono (fun l => by simp only [id]; omega) tendsto_id
  rw [Metric.tendsto_atTop']
  intro ε hε
  let V : Set X := {x | ‖expReg P G ρ x - Complex.exp w‖ < ε / 4} ∩ {x | ρ < |P x|}
  have hV : IsOpen V := (isOpen_lt (hcont.sub continuous_const).norm continuous_const).inter
    (isOpen_lt continuous_const hP.abs)
  obtain ⟨r, r', hr, hrr, hμ, hrV⟩ := exists_level (μ := μ) hP hP0 hV fun x hx => by
    have h1 : ρ < |P x| := by have := hx x₀; simp only [ρ]; linarith
    refine ⟨?_, h1⟩
    change ‖expReg P G ρ x - Complex.exp w‖ < ε / 4
    rw [expReg_eq hρ h1.le, hw x hx, sub_self, norm_zero]; linarith
  have hlim := (hB.tendsto_reg hP hr hrr hμ hcont fun x hx =>
    expReg_eq hρ (show ρ ≤ |P x| from le_of_lt (hrV x hx).2)).comp h2l
  obtain ⟨MH, hMH⟩ := isCompact_univ.exists_bound_of_continuousOn
    (hcont.sub (continuous_const (y := Complex.exp w))).continuousOn
  have hMH' : ∀ x, ‖expReg P G ρ x - Complex.exp w‖ ≤ MH := fun x => hMH x (Set.mem_univ x)
  have hMH0 : 0 ≤ MH := (norm_nonneg _).trans (hMH' x₀)
  have hsm := (tendsto_small (μ := μ) hP.measurable hMP hr hrr hμ (MH * μ.real Set.univ) 0).comp h2l
  have h1 := hlim.norm.eventually_lt_const (show ‖(0 : ℂ)‖ < ε / 4 by rw [norm_zero]; linarith)
  have h2 := hsm.eventually_lt_const (show (0 : ℝ) < ε / 4 by linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h1.and h2)
  refine ⟨N, fun l hl => ?_⟩
  obtain ⟨h3, h4⟩ := hN l hl.le
  have hSpos := absMoment_pos (μ := μ) hP.measurable hMP (hr.trans hrr) hμ (2 * l)
  simp only [Function.comp, Nat.sub_zero] at h3 h4
  obtain ⟨ME, hME⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
  have hint := integrable_ofReal_pow_mul (μ := μ) hP.measurable hMP hcont.measurable
      (fun x => hME x (Set.mem_univ x)) (2 * l)
  have hintc := integrable_ofReal_pow_mul (μ := μ) hP.measurable hMP
    (measurable_const (a := Complex.exp w)) (fun _ => le_refl _) (2 * l)
  set I : ℂ := ∫ x, (P x : ℂ) ^ (2 * l) * expReg P G ρ x ∂μ with hI
  have e1 : I - absMoment μ P (2 * l) * Complex.exp w =
      ∫ x, (P x : ℂ) ^ (2 * l) * (expReg P G ρ x - Complex.exp w) ∂μ := by
    simp only [mul_sub]
    rw [integral_sub hint hintc, hI, integral_mul_const]
    simp only [ofReal_pow_even, absMoment, integral_complex_ofReal]
  have h5 : ‖I - absMoment μ P (2 * l) * Complex.exp w‖ ≤
      ε / 4 * absMoment μ P (2 * l) + MH * μ.real Set.univ * r ^ (2 * l) := by
    rw [e1]
    have e2 : ε / 4 * absMoment μ P (2 * l) + MH * μ.real Set.univ * r ^ (2 * l) =
        ∫ x, (ε / 4 * |P x| ^ (2 * l) + MH * r ^ (2 * l)) ∂μ := by
      rw [integral_add ((integrable_absPow hP.measurable hMP _).const_mul _) (integrable_const _),
        integral_const_mul, integral_const, smul_eq_mul]
      simp only [absMoment]; ring
    rw [e2]
    refine norm_integral_le_of_norm_le (((integrable_absPow hP.measurable hMP _).const_mul _).add
      (integrable_const _)) (Eventually.of_forall fun x => ?_)
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    rcases le_or_gt r |P x| with h | h
    · have h6 : ‖expReg P G ρ x - Complex.exp w‖ < ε / 4 := (hrV x h).1
      have h7 : 0 ≤ MH * r ^ (2 * l) := by positivity
      have h8 := mul_le_mul_of_nonneg_left h6.le (show 0 ≤ |P x| ^ (2 * l) by positivity)
      linarith
    · have h6 := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h.le (2 * l)) (hMH' x)
        (norm_nonneg _) (by positivity)
      have h7 : 0 ≤ ε / 4 * |P x| ^ (2 * l) := by positivity
      linarith
  have hS0 : (absMoment μ P (2 * l) : ℂ) ≠ 0 := by exact_mod_cast hSpos.ne'
  have e3 : B (2 * l) / (absMoment μ P (2 * l) : ℂ) - Complex.exp w =
      (B (2 * l) - I) / (absMoment μ P (2 * l) : ℂ) +
      (I - absMoment μ P (2 * l) * Complex.exp w) / (absMoment μ P (2 * l) : ℂ) := by
    field_simp; ring
  rw [dist_eq_norm, e3]
  have h9 : ‖(I - absMoment μ P (2 * l) * Complex.exp w) / (absMoment μ P (2 * l) : ℂ)‖ ≤
      ε / 4 + ε / 4 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hSpos.le, div_le_iff₀ hSpos]
    rw [div_lt_iff₀ hSpos] at h4
    linarith
  linarith [norm_add_le ((B (2 * l) - I) / (absMoment μ P (2 * l) : ℂ))
    ((I - absMoment μ P (2 * l) * Complex.exp w) / (absMoment μ P (2 * l) : ℂ))]

end SemialgMoments

end
