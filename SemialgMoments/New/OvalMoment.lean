module

public import SemialgMoments.New.Transform
public import SemialgMoments.New.DiscMoments
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The even Fourier ovals: polar Fubini, Green's formula, area, and all mixed moments

The survey's sixfold oval is `O_d = {r² < 1 + d cos 6θ}` (`SemialgMoments.oval`); the notes
(`notes/quadrature/three_levels_dec18.md`, §2) treat the family
`Ω_{2h} = {r² < 1 + d cos 2hθ}`, here `ovalH h d`, with `oval d = ovalH 3 d` definitionally
(`oval_eq_ovalH`).

As for the stadium-lens (`New/LensMoment.lean`) nothing semialgebraic is needed for a concrete
curve.  The oval is star-shaped about the origin, so Mathlib's polar change of variables does
everything.

## What is proved

* `pol_mem_ovalH` — the polynomial definition `r^{2h+2} < r^{2h} + d Re z^{2h}` is the polar
  inequality `r² < 1 + d cos 2hθ`.
* `setIntegral_ovalH` — **Fubini in polar coordinates**, for every continuous integrand and
  every real `d`.
* `green_ovalH` — **Green's formula** (divergence theorem for the Euler field) on the oval:
  `∫_Ω (2F + x F_x + y F_y) dA = ∫ ρ(θ)² F(ρ(θ)e^{iθ}) dθ`, by the fundamental theorem of
  calculus on each ray.  `green_ovalH_one` cross-checks it against the area.
* `integral_ovalH_eq_mu` — **every mixed moment exactly**:
  `∫_Ω z^i z̄^j dA = π · mu h d i j`, where `mu` is the explicit finite sum
  `(1/N) [u^{j-i}] (1 + (d/2)(u^{2h} + u^{-2h}))^N`, `N = 1 + (i+j)/2` — the formula quoted at
  the end of §2.4 of the note ("radial integration followed by Laurent coefficient
  extraction"), here derived rather than assumed.  `mu_eq_zero`: the moment vanishes unless
  `2h ∣ i - j`.
* `volume_ovalH`, `volume_oval` — **the area is `π`** for every `h ≥ 1`, `|d| ≤ 1`, as the note
  and the survey state.

The hypothesis `|d| ≤ 1` is what makes `1 + d cos 2hθ ≥ 0`, so that `ρ^{2N} = (1 + d cos)^N`;
for `|d| > 1` the region is a union of petals and the formulas change.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments.Oval

open MeasureTheory Set Complex

/-! ### The ovals and their polar description -/

/-- The even Fourier oval `Ω_{2h} = {r² < 1 + d cos(2hθ)}` of `three_levels_dec18.md`, §2,
origin included, written polynomially as in `SemialgMoments.oval`:
`r^{2h+2} < r^{2h} + d · Re z^{2h}` away from the origin. -/
def ovalH (h : ℕ) (d : ℝ) : Set ℂ :=
  {z : ℂ | z = 0 ∨ ‖z‖ ^ (2 * h + 2) < ‖z‖ ^ (2 * h) + d * (z ^ (2 * h)).re}

/-- The survey's sixfold oval is the case `h = 3`. -/
theorem oval_eq_ovalH (d : ℝ) : SemialgMoments.oval d = ovalH 3 d := rfl

/-- The squared polar radius `ρ(θ)² = 1 + d cos(2hθ)` of the boundary. -/
def rhoSq (h : ℕ) (d θ : ℝ) : ℝ := 1 + d * Real.cos (2 * h * θ)

/-- The point with polar coordinates `(r, θ)`. -/
def pol (r θ : ℝ) : ℂ := r * Complex.exp (θ * I)

theorem norm_pol {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : ‖pol r θ‖ = r := by
  rw [pol, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hr]

theorem pol_pow (r θ : ℝ) (n : ℕ) : pol r θ ^ n = ((r ^ n : ℝ) : ℂ) * Complex.exp ((n * θ : ℝ) * I) := by
  rw [pol, mul_pow, ← Complex.exp_nat_mul]
  push_cast
  ring_nf

theorem conj_pol (r θ : ℝ) : (starRingEnd ℂ) (pol r θ) = r * Complex.exp (-(θ * I)) := by
  rw [pol, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  simp [Complex.conj_I]

/-- **The polar description of the oval**: for `r > 0` the point `r e^{iθ}` lies in `Ω_{2h}`
exactly when `r² < 1 + d cos(2hθ)`.  This checks the polynomial definition against the survey's
`{r² < 1 + d cos 6θ}`. -/
theorem pol_mem_ovalH {h : ℕ} {d r : ℝ} (hr : 0 < r) (θ : ℝ) :
    pol r θ ∈ ovalH h d ↔ r ^ 2 < rhoSq h d θ := by
  have hne : pol r θ ≠ 0 := by
    intro h0
    have := norm_pol hr.le θ
    rw [h0, norm_zero] at this
    exact hr.ne this
  have hre : (pol r θ ^ (2 * h)).re = r ^ (2 * h) * Real.cos (2 * h * θ) := by
    rw [pol_pow, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    push_cast
    rfl
  have hpos : 0 < r ^ (2 * h) := pow_pos hr _
  simp only [ovalH, Set.mem_ofPred_eq, hne, false_or, norm_pol hr.le, hre, rhoSq]
  rw [show r ^ (2 * h + 2) = r ^ (2 * h) * r ^ 2 from by ring,
    show r ^ (2 * h) + d * (r ^ (2 * h) * Real.cos (2 * h * θ))
      = r ^ (2 * h) * (1 + d * Real.cos (2 * h * θ)) from by ring]
  constructor
  · intro hlt; exact lt_of_mul_lt_mul_left hlt hpos.le
  · intro hlt; exact mul_lt_mul_of_pos_left hlt hpos

theorem measurableSet_ovalH (h : ℕ) (d : ℝ) : MeasurableSet (ovalH h d) := by
  have : ovalH h d = {0} ∪ {z : ℂ | ‖z‖ ^ (2 * h + 2) < ‖z‖ ^ (2 * h) + d * (z ^ (2 * h)).re} := by
    ext z; rfl
  rw [this]
  exact (measurableSet_singleton 0).union (isOpen_lt (by fun_prop) (by fun_prop)).measurableSet

theorem norm_sq_lt_of_mem {h : ℕ} {d : ℝ} {z : ℂ} (hz : z ∈ ovalH h d) : ‖z‖ ^ 2 < 1 + |d| := by
  rcases hz with rfl | hz
  · simp; positivity
  · by_cases h0 : z = 0
    · subst h0; simp; positivity
    have hpos : 0 < ‖z‖ ^ (2 * h) := pow_pos (norm_pos_iff.2 h0) _
    have h1 : |(z ^ (2 * h)).re| ≤ ‖z‖ ^ (2 * h) := by
      rw [← norm_pow]; exact Complex.abs_re_le_norm _
    have h2 : d * (z ^ (2 * h)).re ≤ |d| * ‖z‖ ^ (2 * h) := by
      calc d * (z ^ (2 * h)).re ≤ |d * (z ^ (2 * h)).re| := le_abs_self _
        _ = |d| * |(z ^ (2 * h)).re| := abs_mul _ _
        _ ≤ |d| * ‖z‖ ^ (2 * h) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    have h3 : ‖z‖ ^ (2 * h) * ‖z‖ ^ 2 < ‖z‖ ^ (2 * h) * (1 + |d|) := by
      have : ‖z‖ ^ (2 * h + 2) = ‖z‖ ^ (2 * h) * ‖z‖ ^ 2 := by ring
      nlinarith
    exact lt_of_mul_lt_mul_left h3 hpos.le

theorem ovalH_subset_closedBall (h : ℕ) (d : ℝ) : ovalH h d ⊆ Metric.closedBall 0 (1 + |d|) := by
  intro z hz
  have h1 := norm_sq_lt_of_mem hz
  rw [mem_closedBall_zero_iff]
  nlinarith [norm_nonneg z, abs_nonneg d]

/-- Continuous functions are integrable on the oval. -/
theorem integrableOn_ovalH (h : ℕ) (d : ℝ) {g : ℂ → ℂ} (hg : Continuous g) :
    IntegrableOn g (ovalH h d) :=
  (hg.continuousOn.integrableOn_compact (isCompact_closedBall 0 (1 + |d|))).mono_set
    (ovalH_subset_closedBall h d)

/-! ### Fubini in polar coordinates -/

theorem polarCoord_symm_eq_pol (p : ℝ × ℝ) : Complex.polarCoord.symm p = pol p.1 p.2 := by
  rw [Complex.polarCoord_symm_apply, pol, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

/-- The oval in polar coordinates. -/
def polRegion (h : ℕ) (d : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p ∈ (Ioi (0:ℝ)) ×ˢ (Ioo (-Real.pi) Real.pi) ∧ p.1 ^ 2 < rhoSq h d p.2}

theorem measurableSet_polRegion (h : ℕ) (d : ℝ) : MeasurableSet (polRegion h d) := by
  have h2 : IsOpen {p : ℝ × ℝ | p.1 ^ 2 < rhoSq h d p.2} := by
    simp only [rhoSq]
    exact isOpen_lt (by fun_prop) (by fun_prop)
  exact (measurableSet_Ioi.prod measurableSet_Ioo).inter h2.measurableSet

theorem polRegion_subset (h : ℕ) (d : ℝ) :
    polRegion h d ⊆ Icc (0:ℝ) (1 + |d|) ×ˢ Icc (-Real.pi) Real.pi := by
  rintro ⟨r, θ⟩ ⟨⟨hr, hθ⟩, hlt⟩
  simp only [rhoSq] at hlt
  simp only [mem_Ioi] at hr
  have hc : d * Real.cos (2 * h * θ) ≤ |d| := by
    calc d * Real.cos (2 * h * θ) ≤ |d * Real.cos (2 * h * θ)| := le_abs_self _
      _ = |d| * |Real.cos (2 * h * θ)| := abs_mul _ _
      _ ≤ |d| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
      _ = |d| := mul_one _
  refine ⟨⟨hr.le, ?_⟩, ⟨hθ.1.le, hθ.2.le⟩⟩
  nlinarith [abs_nonneg d]

/-- **Fubini for the oval, in polar coordinates.**  The integral of a continuous function over
`Ω_{2h}` is the iterated integral, angle outside, radius from `0` to `ρ(θ) = √(1 + d cos 2hθ)`.
The transfer is Mathlib's `Complex.integral_comp_polarCoord_symm`; nothing semialgebraic is
used. -/
theorem setIntegral_ovalH (h : ℕ) (d : ℝ) {g : ℂ → ℂ} (hg : Continuous g) :
    ∫ z in ovalH h d, g z
      = ∫ θ in Ioo (-Real.pi) Real.pi, ∫ r in Ioo 0 (Real.sqrt (rhoSq h d θ)),
          (r : ℂ) * g (pol r θ) := by
  set F : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) * g (pol p.1 p.2) with hF
  have hFc : Continuous F := by
    simp only [hF, pol]; fun_prop
  rw [← integral_indicator (measurableSet_ovalH h d), ← Complex.integral_comp_polarCoord_symm]
  have key : ∀ p ∈ polarCoord.target,
      p.1 • (ovalH h d).indicator g (Complex.polarCoord.symm p) = (polRegion h d).indicator F p := by
    intro p hp
    rw [polarCoord_target] at hp
    have hr : 0 < p.1 := hp.1
    rw [polarCoord_symm_eq_pol]
    by_cases hmem : p.1 ^ 2 < rhoSq h d p.2
    · rw [indicator_of_mem ((pol_mem_ovalH hr _).2 hmem), indicator_of_mem (show p ∈ polRegion h d from ⟨hp, hmem⟩)]
      simp [hF]
    · rw [indicator_of_notMem (fun hc => hmem ((pol_mem_ovalH hr _).1 hc)),
        indicator_of_notMem (fun hc : p ∈ polRegion h d => hmem hc.2)]
      simp
  rw [setIntegral_congr_fun polarCoord.open_target.measurableSet key]
  have hsub : polRegion h d ⊆ polarCoord.target := by
    rw [polarCoord_target]; exact fun p hp => hp.1
  rw [setIntegral_indicator (measurableSet_polRegion h d), inter_eq_right.2 hsub,
    ← integral_indicator (measurableSet_polRegion h d)]
  have hint : Integrable ((polRegion h d).indicator F) ((volume : Measure ℝ).prod volume) := by
    rw [integrable_indicator_iff (measurableSet_polRegion h d)]
    exact (hFc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (polRegion_subset h d)
  rw [Measure.volume_eq_prod, integral_prod_symm _ hint,
    ← integral_indicator measurableSet_Ioo]
  congr 1
  funext θ
  by_cases hθ : θ ∈ Ioo (-Real.pi) Real.pi
  · rw [indicator_of_mem hθ, ← integral_indicator measurableSet_Ioo]
    congr 1
    funext r
    by_cases hr : 0 < r
    · by_cases hlt : r ^ 2 < rhoSq h d θ
      · rw [indicator_of_mem (show (r, θ) ∈ polRegion h d from ⟨⟨hr, hθ⟩, hlt⟩),
          indicator_of_mem (show r ∈ Ioo 0 (Real.sqrt (rhoSq h d θ)) from
            ⟨hr, (Real.lt_sqrt hr.le).2 hlt⟩)]
      · rw [indicator_of_notMem (fun hc : (r, θ) ∈ polRegion h d => hlt hc.2),
          indicator_of_notMem (fun hc : r ∈ Ioo 0 (Real.sqrt (rhoSq h d θ)) =>
            hlt ((Real.lt_sqrt hr.le).1 hc.2))]
    · rw [indicator_of_notMem (fun hc : (r, θ) ∈ polRegion h d => hr hc.1.1),
        indicator_of_notMem (fun hc : r ∈ Ioo 0 (Real.sqrt (rhoSq h d θ)) => hr hc.1)]
  · rw [indicator_of_notMem hθ]
    have : ∀ r : ℝ, (polRegion h d).indicator F (r, θ) = 0 := fun r =>
      indicator_of_notMem (fun hc : (r, θ) ∈ polRegion h d => hθ hc.1.2) _
    simp [this]

/-! ### Fourier coefficients of `(1 + d cos 2hθ)^N` -/

/-- `∫_{-π}^{π} e^{imθ} dθ = 2π` for `m = 0` and `0` otherwise. -/
theorem integral_exp_int (m : ℤ) :
    ∫ θ in Ioo (-Real.pi) Real.pi, Complex.exp ((m : ℂ) * θ * I)
      = if m = 0 then 2 * (Real.pi : ℂ) else 0 := by
  have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hle]
  split_ifs with hm
  · subst hm
    simp
    ring
  · have hc : (m : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast hm) Complex.I_ne_zero
    have hrw : ∀ θ : ℝ, Complex.exp ((m : ℂ) * θ * I) = Complex.exp ((m : ℂ) * I * θ) := by
      intro θ; ring_nf
    simp_rw [hrw]
    rw [integral_exp_mul_complex hc]
    have h1 : Complex.exp ((m : ℂ) * I * (Real.pi : ℝ))
        = Complex.exp ((m : ℂ) * I * ((-Real.pi : ℝ) : ℂ)) := by
      rw [Complex.exp_eq_exp_iff_exists_int]
      refine ⟨m, ?_⟩
      push_cast
      ring
    rw [h1, sub_self, zero_div]

/-- The `a`-th Fourier coefficient of `(1 + d cos 2hθ)^N`, written as a finite sum: the
coefficient of `u^{-a}` in `(1 + (d/2)(u^{2h} + u^{-2h}))^N`. -/
def fourierCoef (h N : ℕ) (a : ℤ) (d : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (n + 1),
    if a + 2 * h * (2 * (k : ℤ) - n) = 0 then (N.choose n : ℝ) * (n.choose k : ℝ) * (d / 2) ^ n
    else 0

theorem rhoSq_pow_mul_exp (h N : ℕ) (a : ℤ) (d θ : ℝ) :
    ((rhoSq h d θ ^ N : ℝ) : ℂ) * Complex.exp ((a : ℂ) * θ * I)
      = ∑ n ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (n + 1),
          (((N.choose n : ℝ) * (n.choose k : ℝ) * (d / 2) ^ n : ℝ) : ℂ) *
            Complex.exp (((a + 2 * h * (2 * (k : ℤ) - n) : ℤ) : ℂ) * θ * I) := by
  set Ep : ℂ := Complex.exp (2 * h * θ * I) with hEp
  set Em : ℂ := Complex.exp (-(2 * h * θ * I)) with hEm
  have hcos : ((rhoSq h d θ : ℝ) : ℂ) = (d / 2 : ℂ) * (Ep + Em) + 1 := by
    have h2 : Complex.cos (2 * h * θ) = (Ep + Em) / 2 := by
      rw [Complex.cos, hEp, hEm]
      ring_nf
    rw [rhoSq]
    push_cast
    rw [h2]
    ring
  rw [Complex.ofReal_pow, hcos, add_pow, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [mul_pow, add_pow, one_pow, mul_one]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have hexp : Ep ^ k * Em ^ (n - k) * Complex.exp ((a : ℂ) * θ * I)
      = Complex.exp (((a + 2 * h * (2 * (k : ℤ) - n) : ℤ) : ℂ) * θ * I) := by
    rw [hEp, hEm, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add,
      ← Complex.exp_add]
    congr 1
    push_cast [Nat.cast_sub hkn]
    ring
  rw [← hexp]
  push_cast
  ring

/-- **The angular integral**: `∫_{-π}^{π} (1 + d cos 2hθ)^N e^{iaθ} dθ = 2π · fourierCoef`. -/
theorem integral_rhoSq_pow_exp (h N : ℕ) (a : ℤ) (d : ℝ) :
    ∫ θ in Ioo (-Real.pi) Real.pi, ((rhoSq h d θ ^ N : ℝ) : ℂ) * Complex.exp ((a : ℂ) * θ * I)
      = 2 * Real.pi * (fourierCoef h N a d : ℂ) := by
  simp_rw [rhoSq_pow_mul_exp]
  have hint : ∀ (c : ℂ) (m : ℤ), IntegrableOn
      (fun θ : ℝ => c * Complex.exp ((m : ℂ) * θ * I)) (Ioo (-Real.pi) Real.pi) := by
    intro c m
    have hc : Continuous (fun θ : ℝ => c * Complex.exp ((m : ℂ) * θ * I)) := by fun_prop
    exact (hc.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  rw [integral_finsetSum _ (fun n _ => integrable_finsetSum _ (fun k _ => hint _ _))]
  simp_rw [integral_finsetSum _ (fun k _ => hint _ _), integral_const_mul, integral_exp_int]
  rw [fourierCoef]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp
  ring

/-! ### The mixed moments -/

theorem rhoSq_nonneg {h : ℕ} {d : ℝ} (hd : |d| ≤ 1) (θ : ℝ) : 0 ≤ rhoSq h d θ := by
  have hc : |d * Real.cos (2 * h * θ)| ≤ 1 := by
    rw [abs_mul]
    calc |d| * |Real.cos (2 * h * θ)| ≤ 1 * 1 :=
          mul_le_mul hd (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one
      _ = 1 := mul_one _
  rw [rhoSq]
  linarith [(abs_le.1 hc).1]

theorem integral_Ioo_pow (ρ : ℝ) (hρ : 0 ≤ ρ) (n : ℕ) :
    ∫ r in Ioo 0 ρ, r ^ n = ρ ^ (n + 1) / (n + 1) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hρ, integral_pow]
  simp

theorem monomial_pol (i j : ℕ) (r θ : ℝ) :
    (r : ℂ) * (pol r θ ^ i * (starRingEnd ℂ) (pol r θ) ^ j)
      = ((r ^ (i + j + 1) : ℝ) : ℂ) * Complex.exp ((((i : ℤ) - j : ℤ) : ℂ) * θ * I) := by
  rw [conj_pol, pol, mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  rw [show (r : ℂ) * ((r : ℂ) ^ i * Complex.exp (i * (θ * I)) *
      ((r : ℂ) ^ j * Complex.exp (j * -(θ * I))))
      = (r : ℂ) ^ (i + j + 1) * (Complex.exp (i * (θ * I)) * Complex.exp (j * -(θ * I))) from by
    ring, ← Complex.exp_add]
  push_cast
  congr 2
  ring

/-- **The mixed moments of the oval**, exactly: for `i + j + 2 = 2N`,
`∫_{Ω_{2h}} z^i z̄^j dA = (π/N) · [u^{j-i}] (1 + (d/2)(u^{2h} + u^{-2h}))^N`.
This is the formula quoted at the end of `three_levels_dec18.md`, §2.4, "radial integration
followed by Laurent coefficient extraction". -/
theorem integral_ovalH_monomial {h : ℕ} {d : ℝ} (hd : |d| ≤ 1) {i j N : ℕ}
    (hN : i + j + 2 = 2 * N) :
    ∫ z in ovalH h d, z ^ i * (starRingEnd ℂ) z ^ j
      = (Real.pi / N : ℝ) * (fourierCoef h N ((i : ℤ) - j) d : ℂ) := by
  have hcont : Continuous (fun z : ℂ => z ^ i * (starRingEnd ℂ) z ^ j) :=
    (continuous_id.pow i).mul (Complex.continuous_conj.pow j)
  rw [setIntegral_ovalH h d hcont]
  have hN0 : (N : ℝ) ≠ 0 := by
    have : 1 ≤ N := by omega
    positivity
  have inner : ∀ θ : ℝ, ∫ r in Ioo 0 (Real.sqrt (rhoSq h d θ)),
      (r : ℂ) * (pol r θ ^ i * (starRingEnd ℂ) (pol r θ) ^ j)
      = ((1 / (2 * N) : ℝ) : ℂ) * (((rhoSq h d θ ^ N : ℝ) : ℂ) *
          Complex.exp ((((i : ℤ) - j : ℤ) : ℂ) * θ * I)) := by
    intro θ
    simp_rw [monomial_pol]
    rw [integral_mul_const, integral_complex_ofReal, integral_Ioo_pow _ (Real.sqrt_nonneg _),
      show i + j + 1 + 1 = 2 * N from by omega, pow_mul, Real.sq_sqrt (rhoSq_nonneg hd θ)]
    rw [← mul_assoc]
    congr 1
    have : ((i + j + 1 : ℕ) : ℝ) + 1 = 2 * N := by
      have := congrArg (Nat.cast : ℕ → ℝ) hN
      push_cast at this ⊢
      linarith
    rw [this]
    push_cast
    field_simp
  simp_rw [inner]
  rw [integral_const_mul, integral_rhoSq_pow_exp]
  push_cast
  field_simp

theorem neg_mem_ovalH {h : ℕ} {d : ℝ} {z : ℂ} : -z ∈ ovalH h d ↔ z ∈ ovalH h d := by
  simp only [ovalH, Set.mem_ofPred_eq, neg_eq_zero, norm_neg]
  rw [show (-z) ^ (2 * h) = z ^ (2 * h) from by rw [pow_mul, neg_sq, ← pow_mul]]

/-- Moments of odd total order vanish: the oval is symmetric about the origin. -/
theorem integral_ovalH_monomial_odd (h : ℕ) (d : ℝ) {i j : ℕ} (hodd : (i + j) % 2 = 1) :
    ∫ z in ovalH h d, z ^ i * (starRingEnd ℂ) z ^ j = 0 := by
  set f : ℂ → ℂ := (ovalH h d).indicator (fun z => z ^ i * (starRingEnd ℂ) z ^ j) with hf
  have hneg : ∀ z : ℂ, f (-z) = -f z := by
    intro z
    have hs : (-1 : ℂ) ^ (i + j) = -1 := by
      rw [← Nat.div_add_mod (i + j) 2, hodd, pow_succ, pow_mul]; simp
    by_cases hz : z ∈ ovalH h d
    · rw [hf, indicator_of_mem (neg_mem_ovalH.2 hz), indicator_of_mem hz, map_neg, neg_pow,
        neg_pow ((starRingEnd ℂ) z)]
      linear_combination (z ^ i * (starRingEnd ℂ) z ^ j) * hs
    · rw [hf, indicator_of_notMem (fun hc => hz (neg_mem_ovalH.1 hc)), indicator_of_notMem hz,
        neg_zero]
  have h1 : ∫ z, f (-z) = ∫ z, f z := integral_neg_eq_self f volume
  simp_rw [hneg] at h1
  rw [integral_neg] at h1
  rw [← integral_indicator (measurableSet_ovalH h d)]
  have h2 : (2 : ℂ) * ∫ z, f z = 0 := by linear_combination -h1
  simpa using h2

/-- The normalised mixed moment `⟨z^i z̄^j⟩ = (1/π) ∫_{Ω_{2h}} z^i z̄^j dA` as an explicit finite
sum (a polynomial in `d` with rational coefficients). -/
def mu (h : ℕ) (d : ℝ) (i j : ℕ) : ℝ :=
  if (i + j) % 2 = 0 then
    fourierCoef h ((i + j) / 2 + 1) ((i : ℤ) - j) d / (((i + j) / 2 + 1 : ℕ) : ℝ)
  else 0

/-- **All mixed moments of the oval**: `∫_{Ω_{2h}} z^i z̄^j dA = π · mu h d i j`. -/
theorem integral_ovalH_eq_mu (h : ℕ) {d : ℝ} (hd : |d| ≤ 1) (i j : ℕ) :
    ∫ z in ovalH h d, z ^ i * (starRingEnd ℂ) z ^ j = Real.pi * (mu h d i j : ℂ) := by
  rw [mu]
  split_ifs with hpar
  · rw [integral_ovalH_monomial hd (N := (i + j) / 2 + 1) (by omega)]
    push_cast
    ring
  · rw [integral_ovalH_monomial_odd h d (by omega)]
    simp

theorem fourierCoef_eq_zero {h N : ℕ} {a : ℤ} (d : ℝ) (ha : ¬ (2 * h : ℤ) ∣ a) :
    fourierCoef h N a d = 0 := by
  rw [fourierCoef]
  refine Finset.sum_eq_zero fun n _ => Finset.sum_eq_zero fun k _ => ?_
  split_ifs with hc
  · exact absurd ⟨(n : ℤ) - 2 * k, by linear_combination hc⟩ ha
  · rfl

/-- Moments whose angular frequency `i - j` is not a multiple of `2h` vanish. -/
theorem mu_eq_zero {h : ℕ} (d : ℝ) {i j : ℕ} (hij : i % (2 * h) ≠ j % (2 * h)) :
    mu h d i j = 0 := by
  rw [mu]
  split_ifs
  · rw [fourierCoef_eq_zero, zero_div]
    intro hdvd
    apply hij
    have : (i : ℤ) % (2 * h) = (j : ℤ) % (2 * h) :=
      Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd hdvd)
    exact_mod_cast this
  · rfl

/-- The frequency-zero Fourier coefficient does not depend on `h ≥ 1`. -/
theorem fourierCoef_zero_eq {h : ℕ} (hh : 1 ≤ h) (N : ℕ) (d : ℝ) :
    fourierCoef h N 0 d = fourierCoef 1 N 0 d := by
  rw [fourierCoef, fourierCoef]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun k _ => ?_
  have hh' : h ≠ 0 := by omega
  have : ((0 : ℤ) + 2 * h * (2 * (k : ℤ) - n) = 0)
      ↔ ((0 : ℤ) + 2 * (1 : ℕ) * (2 * (k : ℤ) - n) = 0) := by
    simp [hh']
  rw [if_congr this rfl rfl]

/-- The diagonal moments `⟨|z|^{2i}⟩` do not depend on `h ≥ 1`. -/
theorem mu_diag_eq {h : ℕ} (hh : 1 ≤ h) (d : ℝ) (i : ℕ) : mu h d i i = mu 1 d i i := by
  simp only [mu, sub_self, fourierCoef_zero_eq hh]

/-- **The area of every oval `Ω_{2h}`, `h ≥ 1`, `|d| ≤ 1`, is `π`** (as stated in
`three_levels_dec18.md`, §2).  Computed here from the polar Fubini formula. -/
theorem integral_ovalH_one {h : ℕ} (hh : 1 ≤ h) {d : ℝ} (hd : |d| ≤ 1) :
    ∫ _z in ovalH h d, (1 : ℂ) = Real.pi := by
  have := integral_ovalH_eq_mu h hd 0 0
  simp only [pow_zero, mul_one] at this
  rw [this, mu_diag_eq hh]
  simp [mu, fourierCoef, Finset.sum_range_succ]

theorem volume_ovalH {h : ℕ} (hh : 1 ≤ h) {d : ℝ} (hd : |d| ≤ 1) :
    volume (ovalH h d) = ENNReal.ofReal Real.pi := by
  have hfin : volume (ovalH h d) ≠ ⊤ :=
    ((measure_mono (ovalH_subset_closedBall h d)).trans_lt
      (isCompact_closedBall (0:ℂ) (1 + |d|)).measure_lt_top).ne
  have h1 := integral_ovalH_one hh hd
  rw [setIntegral_const] at h1
  have h2 : volume.real (ovalH h d) = Real.pi := by
    have := congrArg Complex.re h1
    simpa using this
  rw [← h2, Measure.real, ENNReal.ofReal_toReal hfin]

/-- **The survey's sixfold oval has area `π`.** -/
theorem volume_oval {d : ℝ} (hd : |d| ≤ 1) :
    volume (SemialgMoments.oval d) = ENNReal.ofReal Real.pi :=
  volume_ovalH (h := 3) (by norm_num) hd

/-! ### Green's formula on the oval, radial direction -/

/-- **Green's formula on the oval** (the divergence theorem for the Euler field `F · (x, y)`):
`∫_Ω (2F + x ∂F/∂x + y ∂F/∂y) dA = ∫_{-π}^{π} ρ(θ)² F(ρ(θ)e^{iθ}) dθ`, the right-hand side being
the flux `∮ F · (x dy - y dx)` through the boundary curve `r = ρ(θ)`.  As for the lens
(`Lens.green_lens`) no Stokes theorem for semialgebraic chains is needed: the oval is star-shaped
about the origin, so polar Fubini and the fundamental theorem of calculus on each ray suffice. -/
theorem green_ovalH (h : ℕ) {d : ℝ} (hd : |d| ≤ 1) {F : ℂ → ℂ} (hF : ContDiff ℝ 1 F) :
    ∫ z in ovalH h d, (2 * F z + fderiv ℝ F z z)
      = ∫ θ in Ioo (-Real.pi) Real.pi,
          (rhoSq h d θ : ℂ) * F (pol (Real.sqrt (rhoSq h d θ)) θ) := by
  have hF' : Continuous (fun z => fderiv ℝ F z z) :=
    (hF.continuous_fderiv one_ne_zero).clm_apply continuous_id
  have hg : Continuous (fun z => 2 * F z + fderiv ℝ F z z) :=
    (continuous_const.mul hF.continuous).add hF'
  rw [setIntegral_ovalH h d hg]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
  have hρ0 : 0 ≤ Real.sqrt (rhoSq h d θ) := Real.sqrt_nonneg _
  have hpol : ∀ r : ℝ, HasDerivAt (fun r : ℝ => pol r θ) (Complex.exp (θ * I)) r := by
    intro r
    have := (Complex.ofRealCLM.hasDerivAt (x := r)).mul_const (Complex.exp (θ * I))
    simpa [pol] using this
  have hpolc : Continuous (fun r : ℝ => pol r θ) := by
    simp only [pol]; fun_prop
  have hderiv : ∀ r : ℝ, HasDerivAt (fun r : ℝ => (r : ℂ) ^ 2 * F (pol r θ))
      ((r : ℂ) * (2 * F (pol r θ) + fderiv ℝ F (pol r θ) (pol r θ))) r := by
    intro r
    have h1 : HasDerivAt (fun r : ℝ => F (pol r θ))
        (fderiv ℝ F (pol r θ) (Complex.exp (θ * I))) r :=
      ((hF.differentiable one_ne_zero).differentiableAt.hasFDerivAt).comp_hasDerivAt r (hpol r)
    have h2 : HasDerivAt (fun r : ℝ => (r : ℂ) ^ 2) (2 * (r : ℂ)) r := by
      have h0 : HasDerivAt (fun r : ℝ => (r : ℂ)) 1 r := by
        simpa using (hasDerivAt_id r).ofReal_comp
      have := h0.fun_pow 2
      simpa using this
    have h3 := h2.mul h1
    have hlin : fderiv ℝ F (pol r θ) (pol r θ)
        = (r : ℂ) * fderiv ℝ F (pol r θ) (Complex.exp (θ * I)) := by
      have hsm : r • Complex.exp (θ * I) = pol r θ := by
        rw [Complex.real_smul, pol]
      have := (fderiv ℝ F (pol r θ)).map_smul r (Complex.exp (θ * I))
      rw [hsm, Complex.real_smul] at this
      exact this
    convert h3 using 1
    rw [hlin]; ring
  have hcont : Continuous (fun r : ℝ =>
      (r : ℂ) * (2 * F (pol r θ) + fderiv ℝ F (pol r θ) (pol r θ))) :=
    Complex.continuous_ofReal.mul (hg.comp hpolc)
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hρ0,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hderiv r)
      (hcont.intervalIntegrable _ _)]
  simp only [Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_mul, sub_zero]
  rw [← Complex.ofReal_pow, Real.sq_sqrt (rhoSq_nonneg hd θ)]

/-- Cross-check of `green_ovalH` against the area: with `F = 1` the flux is `∫ ρ² dθ = 2π`. -/
theorem green_ovalH_one {h : ℕ} (hh : 1 ≤ h) {d : ℝ} (hd : |d| ≤ 1) :
    ∫ θ in Ioo (-Real.pi) Real.pi, (rhoSq h d θ : ℂ) = 2 * Real.pi := by
  have h1 := green_ovalH h hd (F := fun _ => (1 : ℂ)) contDiff_const
  simp only [mul_one] at h1
  rw [← h1]
  have h2 : ∀ z : ℂ, (2 : ℂ) + fderiv ℝ (fun _ : ℂ => (1 : ℂ)) z z = 2 * 1 := by
    intro z; simp
  simp_rw [h2]
  rw [integral_const_mul, integral_ovalH_one hh hd]

end SemialgMoments.Oval

end
end
