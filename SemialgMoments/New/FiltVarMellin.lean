module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Filtered variation, the sharp test: the Mellin limit

Advice note of 20 December, §2 step 3 and §3.  Everything here is unconditional.

* `mellinJ ε w j = ∫₀^ε t^{w-1} (log t)^j dt`, with the recurrence `mellinJ_succ` (integration by
  parts) and `mellinJ_zero`.
* `tendsto_mellinJ`: `w^{j+1} ∫₀^ε t^{w-1} (log t)^j dt → (-1)^j j!` as `w ↓ 0`, for every
  `ε > 0`.  This is the note's formula `[w^{-j-1}] ∫₀^ε t^{w-β-1} t^β (log t)^j dt = (-1)^j j!`.
* `polyVar k j t = -2πi π^k (log t)^j / (j! t)`: the variation of `G = π^k Li_{j+1}(t)/t` about
  `t = 1` (see `polyG_continuation` in `FiltVarPolylog.lean`).
* `mellin_polyVar`: `w^d ∫₀^ε t^w (γG - G)(t)/(2πi) dt → (-1)^d π^k` as `w ↓ 0` (`d = j + 1`),
  the first Lean target named in §3 of the note; the sign and constant there are confirmed.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments.FiltVar

open MeasureTheory Filter Topology Set

/-- `t ↦ t^a (log t)^j` is continuous on `[0, ∞)` for `a > 0`. -/
theorem continuousOn_rpow_mul_log_pow {a : ℝ} (ha : 0 < a) (j : ℕ) :
    ContinuousOn (fun t : ℝ => t ^ a * Real.log t ^ j) (Ici 0) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simpa using (Real.continuous_rpow_const ha.le).continuousOn
  · have hj' : (0 : ℝ) < j := by exact_mod_cast hj
    set b : ℝ := a / j with hb
    have hb0 : 0 < b := div_pos ha hj'
    have hc : Continuous (fun t : ℝ => (b⁻¹ * (t ^ b * Real.log (t ^ b))) ^ j) :=
      (continuous_const.mul
        (Real.continuous_mul_log.comp (Real.continuous_rpow_const hb0.le))).pow j
    refine hc.continuousOn.congr fun t ht => ?_
    rcases eq_or_lt_of_le (show (0 : ℝ) ≤ t from ht) with rfl | ht0
    · simp [Real.zero_rpow ha.ne', Real.zero_rpow hb0.ne', hj.ne']
    · show t ^ a * Real.log t ^ j = (b⁻¹ * (t ^ b * Real.log (t ^ b))) ^ j
      rw [Real.log_rpow ht0]
      have e : b⁻¹ * (t ^ b * (b * Real.log t)) = t ^ b * Real.log t := by
        field_simp
      rw [e, mul_pow, ← Real.rpow_natCast (t ^ b) j, ← Real.rpow_mul ht0.le, hb,
        div_mul_cancel₀ _ hj'.ne']

/-- `∫₀^ε t^{w-1} (log t)^j dt`. -/
def mellinJ (ε w : ℝ) (j : ℕ) : ℝ := ∫ t in (0 : ℝ)..ε, t ^ (w - 1) * Real.log t ^ j

theorem intervalIntegrable_mellin {ε w : ℝ} (hε : 0 ≤ ε) (hw : 0 < w) (j : ℕ) :
    IntervalIntegrable (fun t : ℝ => t ^ (w - 1) * Real.log t ^ j) volume 0 ε := by
  have h1 : IntervalIntegrable (fun t : ℝ => t ^ (w / 2 - 1)) volume 0 ε :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have h2 := h1.mul_continuousOn (g := fun t : ℝ => t ^ (w / 2) * Real.log t ^ j)
    ((continuousOn_rpow_mul_log_pow (half_pos hw) j).mono (by
      rw [uIcc_of_le hε]; exact Icc_subset_Ici_self))
  refine h2.congr_ae ?_
  rw [uIoc_of_le hε]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  show t ^ (w / 2 - 1) * (t ^ (w / 2) * Real.log t ^ j) = t ^ (w - 1) * Real.log t ^ j
  rw [← mul_assoc, ← Real.rpow_add ht.1]
  congr 2
  ring

theorem mellinJ_zero {ε w : ℝ} (hw : 0 < w) : mellinJ ε w 0 = ε ^ w / w := by
  simp only [mellinJ, pow_zero, mul_one]
  rw [integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hw.ne', sub_zero]

/-- Integration by parts. -/
theorem mellinJ_succ {ε w : ℝ} (hε : 0 < ε) (hw : 0 < w) (j : ℕ) :
    mellinJ ε w (j + 1)
      = ε ^ w * Real.log ε ^ (j + 1) / w - ((j : ℝ) + 1) / w * mellinJ ε w j := by
  have hI1 := intervalIntegrable_mellin hε.le hw (j + 1)
  have hI0 := intervalIntegrable_mellin hε.le hw j
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hε.le
    (f := fun t : ℝ => t ^ w * Real.log t ^ (j + 1) / w)
    (f' := fun t : ℝ => t ^ (w - 1) * Real.log t ^ (j + 1)
      + ((j : ℝ) + 1) / w * (t ^ (w - 1) * Real.log t ^ j))
    (((continuousOn_rpow_mul_log_pow hw (j + 1)).div_const w).mono Icc_subset_Ici_self)
    (fun t ht => by
      have ht0 : t ≠ 0 := ht.1.ne'
      have h1 := Real.hasDerivAt_rpow_const (p := w) (Or.inl ht0)
      have h2 := (Real.hasDerivAt_log ht0).pow (j + 1)
      have h3 := (h1.mul h2).div_const w
      convert h3 using 1
      rw [Real.rpow_sub_one ht0]
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Pi.pow_apply]
      field_simp)
    (hI1.add (hI0.const_mul _))
  rw [intervalIntegral.integral_add hI1 (hI0.const_mul _),
    intervalIntegral.integral_const_mul] at hftc
  simp only [Real.zero_rpow hw.ne', zero_mul, zero_div, sub_zero] at hftc
  unfold mellinJ
  linarith

/-- **The Mellin limit.**  `w^{j+1} ∫₀^ε t^{w-1} (log t)^j dt → (-1)^j j!` as `w ↓ 0`. -/
theorem tendsto_mellinJ {ε : ℝ} (hε : 0 < ε) : ∀ j : ℕ,
    Tendsto (fun w : ℝ => w ^ (j + 1) * mellinJ ε w j) (𝓝[>] 0)
      (𝓝 ((-1) ^ j * (j.factorial : ℝ)))
  | 0 => by
    have h1 : Tendsto (fun w : ℝ => ε ^ w) (𝓝[>] 0) (𝓝 (ε ^ (0 : ℝ))) :=
      ((Real.continuousAt_const_rpow hε.ne').tendsto).mono_left nhdsWithin_le_nhds
    rw [Real.rpow_zero] at h1
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, zero_add, pow_one]
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hw0 : (0 : ℝ) < w := hw
    rw [mellinJ_zero hw0]
    field_simp
  | j + 1 => by
    have ih := tendsto_mellinJ hε j
    have h1 : Tendsto (fun w : ℝ => ε ^ w) (𝓝[>] 0) (𝓝 (ε ^ (0 : ℝ))) :=
      ((Real.continuousAt_const_rpow hε.ne').tendsto).mono_left nhdsWithin_le_nhds
    rw [Real.rpow_zero] at h1
    have h2 : Tendsto (fun w : ℝ => w ^ (j + 1)) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun w : ℝ => w ^ (j + 1)) (𝓝 0) (𝓝 (0 ^ (j + 1))) :=
        (continuous_pow (j + 1)).tendsto 0
      rw [zero_pow (Nat.succ_ne_zero j)] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h3 := ((h2.mul h1).mul_const (Real.log ε ^ (j + 1))).sub (ih.const_mul ((j : ℝ) + 1))
    have e : (0 : ℝ) * 1 * Real.log ε ^ (j + 1) - ((j : ℝ) + 1) * ((-1) ^ j * (j.factorial : ℝ))
        = (-1) ^ (j + 1) * ((j + 1).factorial : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    rw [e] at h3
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hw0 : (0 : ℝ) < w := hw
    rw [mellinJ_succ hε hw0]
    field_simp
    ring

/-! ## The variation of `π^k Li_d(t)/t` -/

/-- The variation of `G = π^k Li_{j+1}(t)/t` about `t = 1`:
`-2πi π^k (log t)^j / (j! t)`. -/
def polyVar (k j : ℕ) (t : ℂ) : ℂ :=
  -(2 * Real.pi * Complex.I) * (Real.pi : ℂ) ^ k * Complex.log t ^ j / ((j.factorial : ℂ) * t)

/-- **The Mellin limit for the sharp test** (`d = j + 1`):
`lim_{w ↓ 0} w^d ∫₀^ε t^w (γG - G)(t)/(2πi) dt = (-1)^d π^k`, for every `ε > 0`. -/
theorem mellin_polyVar (k j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun w : ℝ => (w : ℂ) ^ (j + 1) *
        ∫ t in (0 : ℝ)..ε, (t : ℂ) ^ (w : ℂ) * (polyVar k j t / (2 * Real.pi * Complex.I)))
      (𝓝[>] 0) (𝓝 ((-1) ^ (j + 1) * (Real.pi : ℂ) ^ k)) := by
  have hfac : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hlim := (tendsto_mellinJ hε j).const_mul (-(Real.pi ^ k) / (j.factorial : ℝ))
  have e : -(Real.pi ^ k) / (j.factorial : ℝ) * ((-1) ^ j * (j.factorial : ℝ))
      = (-1) ^ (j + 1) * Real.pi ^ k := by
    field_simp
    ring
  rw [e] at hlim
  have hlim' := (Complex.continuous_ofReal.tendsto _).comp hlim
  have e2 : (((-1) ^ (j + 1) * Real.pi ^ k : ℝ) : ℂ) = (-1) ^ (j + 1) * (Real.pi : ℂ) ^ k := by
    push_cast; ring
  rw [e2] at hlim'
  refine hlim'.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hw0 : (0 : ℝ) < w := hw
  have hint : ∫ t in (0 : ℝ)..ε, (t : ℂ) ^ (w : ℂ) * (polyVar k j t / (2 * Real.pi * Complex.I))
      = ((-(Real.pi ^ k) / (j.factorial : ℝ) * mellinJ ε w j : ℝ) : ℂ) := by
    rw [mellinJ, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_ofReal,
      intervalIntegral.integral_of_le hε.le, intervalIntegral.integral_of_le hε.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    have ht0 : (0 : ℝ) < t := ht.1
    have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
    have hfc : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    show (t : ℂ) ^ (w : ℂ) * (polyVar k j t / (2 * Real.pi * Complex.I))
      = ((-(Real.pi ^ k) / (j.factorial : ℝ) * (t ^ (w - 1) * Real.log t ^ j) : ℝ) : ℂ)
    rw [Real.rpow_sub_one ht0.ne', polyVar]
    push_cast
    rw [Complex.ofReal_cpow ht0.le, Complex.ofReal_log ht0.le]
    field_simp
  rw [hint]
  simp only [Function.comp_apply]
  push_cast
  ring
