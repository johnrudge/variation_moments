module

public import SemialgMoments.New.OvalTrace
public import SemialgMoments.New.RationalRecurrence
public import SemialgMoments.Cauchy

/-!
# The logarithmic tail of §2.3, case 2

`New/OvalTrace.lean` formalises §2.1–§2.3 of `notes/quadrature/three_levels_dec18.md` except
for one step of case 2 (a double root and a simple root of `A`), which it declined as separate
work:

> A double root and a simple root give `A = L²(L-a)` with `a ≠ 0`.  We have `V(0) = 0`.  If
> `V(a) ≠ 0` then `ρ_k = V(a)^k/a²` for all `k ≥ 2`.  By (4) this would give a nonzero
> logarithmic tail in `H` since the coefficients are proportional to `V(a)^k/k`.  Equivalently
> `H'` would have a simple pole with nonzero residue.  Hence `V(a) = 0`.

`New/RationalRecurrence.lean` supplies the missing classical input — the coefficients of a
rational germ satisfy a linear recurrence, and `λ^k/k` satisfies none — and this file spends it.

## What is proved

### The Cauchy transform as a power series in `1/s`

* `momentSeriesPhi` — the formal transform `Σ_m M_m X^{m+1}` of `Phi μ f g` of
  `SemialgMoments/Cauchy.lean`, with `M_m = ∫ fᵐ g dμ`.
* `absConv_momentSeriesPhi`, `eval_momentSeriesPhi` — it converges for `Rρ < 1` and sums to
  `Phi μ f g (1/t)`, from `hasSum_Phi`.
* `eventualLinRec_moments_of_rational` — **if `Phi μ f g` is rational at infinity then its
  moment sequence satisfies a linear recurrence.**  Unconditional: no hypothesis beyond
  boundedness of `f` and integrability of `g`, which `Cauchy.lean` already needs.
* `cauchy_eq_Phi` — `cauchy` of `New/Transform.lean` is the case `g = 1`.

### The residue shape of case 2 (faithfulness of `hrho`)

The note's `ρ_k = V(a)^k/a²` for `k ≥ 2` is the sum of two residues of `V(u)^k/A(u)` at the
roots of `A = L²(L-a)`.  Two polynomial identities say it is the right value:

* `derivative_cubic_eval` — `A'(a) = a²`, so the simple pole at `a` contributes `V(a)^k/a²`.
* `sq_dvd_pow_of_eval_zero` — `V(0) = 0` and `k ≥ 2` give `X² ∣ V^k`, so `V^k/A` is regular at
  the double root and contributes nothing.

### The step itself

* `logTail_moment_shape` — **the trace identity (4) with `ρ_k = λ^k/a²` gives
  `M_k = C λ^k / k` for `k ≥ 2`**, with `C = -(2πi)(ℓ_0 - qℓ)/(J a²)`, which is nonzero as soon
  as `ℓ_0 ≠ qℓ` (i.e. as soon as the mass is nonzero, by `traceCoef_ne_zero`).  This is the
  "coefficients proportional to `V(a)^k/k`" of the note.
* `logTail_contradiction` — a logarithmic tail is incompatible with a linear recurrence, so
  `λ = 0`: the note's `V(a) = 0`.
* `quartic_double_simple_log` — the same with the recurrence supplied by rationality of the
  transform, so the only analytic input is `RationalAtInfty (Phi μ f g)` itself.

### Hypotheses

No new *analytic* hypothesis is introduced.  `GreenHyp`, `FullHyp`, `AvgHyp` are reused from
`New/OvalTrace.lean` with their guards.  The new data clauses are `hrho` (the case-2 residue
shape), `ha` (`a ≠ 0`, the simple root is not the double root) and `hmom` (the abstract moment
sequence is the moment sequence of the transform) — all equations identifying the abstract data,
in the style of `lastQuartic_constant`.  `logTail_nonvacuous` proves the whole set satisfiable,
and `guard_logTail_rho`, `guard_logTail_a`, `guard_logTail_rec`, `guard_logTail_mass`,
`guard_logTail_J` drop one clause each and exhibit a counterexample.  `logTail_shape_check`
cross-checks `logTail_moment_shape` against a directly computed model, and
`logTail_moment_vanish` records its `λ = 0` case — "all `ρ_k` with `k ≥ 2` vanish", the
normalisation under which `lastQuartic_constant` operates.

## What is still not proved

The geometry feeding `GreenHyp`/`FullHyp`/`AvgHyp` (unchanged), and the identification of the
abstract `ρ` with the residue sum of the note: `derivative_cubic_eval` and
`sq_dvd_pow_of_eval_zero` check the two ingredients of that computation, but no residue
calculus is formalised here.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments

open MeasureTheory Complex PowerSeries SemialgMoments.PSEval SemialgMoments.RatRec

/-! ## A. The Cauchy transform as a power series in `1/s` -/

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ] {f g : α → ℂ} {R : ℝ}

/-- The formal transform `Σ_m M_m X^{m+1}` of `Phi μ f g`, a power series in `X = 1/s`. -/
def momentSeriesPhi (μ : Measure α) (f g : α → ℂ) : PowerSeries ℂ :=
  PowerSeries.X * PowerSeries.mk fun m => ∫ x, f x ^ m * g x ∂μ

theorem coeff_momentSeriesPhi_succ (m : ℕ) :
    coeff (m + 1) (momentSeriesPhi μ f g) = ∫ x, f x ^ m * g x ∂μ := by
  rw [momentSeriesPhi, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]

theorem coeff_momentSeriesPhi_zero : coeff 0 (momentSeriesPhi μ f g) = 0 := by
  rw [momentSeriesPhi, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
    PowerSeries.constantCoeff_X, zero_mul]

/-- The moment series of a bounded `f` converges absolutely on `‖t‖ ≤ ρ` whenever `Rρ < 1`. -/
theorem absConv_momentSeriesPhi (hR : 0 ≤ R) (hf : Measurable f) (hfR : ∀ x, ‖f x‖ ≤ R)
    (hg : Integrable g μ) {ρ : ℝ} (hρ : 0 ≤ ρ) (hRρ : R * ρ < 1) :
    AbsConv (momentSeriesPhi μ f g) ρ := by
  rw [AbsConv, ← summable_nat_add_iff 1]
  have hbd : ∀ n : ℕ, ‖coeff (n + 1) (momentSeriesPhi μ f g)‖ * ρ ^ (n + 1)
      ≤ ((∫ x, ‖g x‖ ∂μ) * ρ) * (R * ρ) ^ n := by
    intro n
    rw [coeff_momentSeriesPhi_succ]
    calc ‖∫ x, f x ^ n * g x ∂μ‖ * ρ ^ (n + 1)
        ≤ (R ^ n * ∫ x, ‖g x‖ ∂μ) * ρ ^ (n + 1) :=
          mul_le_mul_of_nonneg_right (norm_moment_le hf hfR hg n) (by positivity)
      _ = ((∫ x, ‖g x‖ ∂μ) * ρ) * (R * ρ) ^ n := by rw [mul_pow]; ring
  refine Summable.of_nonneg_of_le (fun n => by positivity) hbd ?_
  exact (summable_geometric_of_lt_one (mul_nonneg hR hρ) hRρ).mul_left _

/-- **The sum of the moment series is the Cauchy transform.** -/
theorem eval_momentSeriesPhi (hR : 0 ≤ R) (hf : Measurable f) (hfR : ∀ x, ‖f x‖ ≤ R)
    (hg : Integrable g μ) {ρ : ℝ} (hρ : 0 ≤ ρ) (hRρ : R * ρ < 1) {t : ℂ} (ht0 : t ≠ 0)
    (ht : ‖t‖ ≤ ρ) : eval (momentSeriesPhi μ f g) t = Phi μ f g t⁻¹ := by
  have hpos : (0 : ℝ) < ‖t‖ := norm_pos_iff.2 ht0
  have h1 : R * ‖t‖ < 1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_left ht hR) hRρ
  have hRt : R < ‖t⁻¹‖ := by
    rw [norm_inv]
    calc R = R * ‖t‖ / ‖t‖ := by field_simp
      _ < 1 / ‖t‖ := by gcongr
      _ = ‖t‖⁻¹ := one_div _
  have hsum := hasSum_Phi hf hfR hg hRt
  rw [inv_inv] at hsum
  have hg2 : HasSum (fun n => coeff n (momentSeriesPhi μ f g) * t ^ n) (Phi μ f g t⁻¹) := by
    rw [← hasSum_nat_add_iff' 1]
    simpa [coeff_momentSeriesPhi_zero, coeff_momentSeriesPhi_succ] using hsum
  exact (hasSum_eval (absConv_momentSeriesPhi hR hf hfR hg hρ hRρ) ht).unique hg2

/-- **The moments of a rational Cauchy transform satisfy a linear recurrence.**  This is
`RatRec.eventualLinRec_of_rationalAtInfty` fed with the expansion of `Phi` at infinity; there is
no hypothesis here beyond the ones `Cauchy.lean` already needs. -/
theorem eventualLinRec_moments_of_rational (hR : 0 ≤ R) (hf : Measurable f)
    (hfR : ∀ x, ‖f x‖ ≤ R) (hg : Integrable g μ) (hrat : RationalAtInfty (Phi μ f g)) :
    EventualLinRec fun k => coeff k (momentSeriesPhi μ f g) := by
  have hR1 : (0 : ℝ) < R + 1 := by linarith
  have hρpos : (0 : ℝ) < (R + 1)⁻¹ := inv_pos.2 hR1
  have hRρ : R * (R + 1)⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one hR1]; linarith
  refine eventualLinRec_of_rationalAtInfty hρpos
    (absConv_momentSeriesPhi hR hf hfR hg hρpos.le hRρ) (fun s hs => ?_) hrat
  rw [inv_inv] at hs
  have hspos : (0 : ℝ) < ‖s‖ := by linarith
  have hs0 : s ≠ 0 := norm_pos_iff.1 hspos
  have hsnorm : ‖s⁻¹‖ ≤ (R + 1)⁻¹ := by
    rw [norm_inv]
    exact (inv_le_inv₀ hspos hR1).2 hs
  rw [eval_momentSeriesPhi hR hf hfR hg hρpos.le hRρ (inv_ne_zero hs0) hsnorm, inv_inv]

/-- `cauchy` of `New/Transform.lean` is `Phi` with `g = 1`. -/
theorem cauchy_eq_Phi (Ω : Set ℂ) (F : MvPolynomial (Fin 2) ℂ) :
    cauchy Ω F = Phi (volume.restrict Ω) (fun z => evC F z) 1 := by
  funext s
  rw [cauchy, Phi]
  simp

namespace Oval

/-! ## B. The residue shape of case 2

`A = L²(L - a)` with `a ≠ 0`, and `V(0) = 0`.  The note's `ρ_k = V(a)^k/a²` for `k ≥ 2` is the
sum of the residues of `V(u)^k/A(u)` over the distinct roots of `A`.  Two polynomial identities
check the two contributions. -/

/-- **The simple root.**  `A = X²(X - a)` has `A'(a) = a²`, so the residue of `V^k/A` at the
simple root `a` is `V(a)^k/a²`. -/
theorem derivative_cubic_eval (a : ℂ) :
    Polynomial.eval a (Polynomial.derivative
      (Polynomial.X ^ 2 * (Polynomial.X - Polynomial.C a))) = a ^ 2 := by
  simp only [Polynomial.derivative_mul, Polynomial.derivative_X_pow, Polynomial.derivative_sub,
    Polynomial.derivative_X, Polynomial.derivative_C, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_one, sub_zero, sub_self]
  ring

/-- **The double root.**  `V(0) = 0` and `k ≥ 2` give `X² ∣ V^k`, so `V^k/A` is regular at the
double root of `A = X²(X - a)` and contributes no residue there. -/
theorem sq_dvd_pow_of_eval_zero {V : Polynomial ℂ} (hV : V.eval 0 = 0) {k : ℕ} (hk : 2 ≤ k) :
    (Polynomial.X : Polynomial ℂ) ^ 2 ∣ V ^ k := by
  have h1 : (Polynomial.X : Polynomial ℂ) ∣ V :=
    Polynomial.X_dvd_iff.2 (by rw [Polynomial.coeff_zero_eq_eval_zero]; exact hV)
  obtain ⟨W, rfl⟩ := h1
  have hk2 : 2 + (k - 2) = k := by omega
  exact ⟨Polynomial.X ^ (k - 2) * W ^ k, by rw [mul_pow, ← mul_assoc, ← pow_add, hk2]⟩

/-! ## C. The step -/

/-- The constant of the logarithmic tail: `C = -(2πi)(ℓ_0 - qℓ)/(J a²)`. -/
def logTailConst (J a : ℂ) (tc : ℚ) : ℂ := -(2 * (Real.pi : ℂ) * I) * (tc : ℂ) / (J * a ^ 2)

theorem logTailConst_ne_zero {J a : ℂ} {tc : ℚ} (hJ : J ≠ 0) (ha : a ≠ 0) (htc : tc ≠ 0) :
    logTailConst J a tc ≠ 0 := by
  have htcC : ((tc : ℚ) : ℂ) ≠ 0 := by exact_mod_cast htc
  exact div_ne_zero (mul_ne_zero (neg_ne_zero.2 two_pi_I_ne_zero) htcC)
    (mul_ne_zero hJ (pow_ne_zero 2 ha))

/-- **The trace identity (4) with the case-2 residues gives a logarithmic tail.**  With
`ρ_k = λ^k/a²` for `k ≥ 2`, equation (4) reads `M_k = C λ^k / k` with
`C = -(2πi)(ℓ_0 - qℓ)/(J a²)`.  These are the note's "coefficients proportional to
`V(a)^k/k`". -/
theorem logTail_moment_shape {J : ℂ} {l0 linf : ℤ} {q : ℚ} {rho mom tr0 trFull : ℕ → ℂ}
    {a lam : ℂ} (green : GreenHyp J l0 rho mom tr0) (full : FullHyp l0 linf rho trFull)
    (avg : AvgHyp q tr0 trFull) (hJ : J ≠ 0) (ha : a ≠ 0)
    (hrho : ∀ k, 2 ≤ k → rho k = lam ^ k / a ^ 2) :
    ∀ k, 2 ≤ k → mom k = logTailConst J a (traceCoef q l0 linf) * lam ^ k / (k : ℂ) := by
  intro k hk
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hpi := two_pi_I_ne_zero
  have h := trace_identity green full avg k (by omega)
  rw [hrho k hk] at h
  have hcoef : -((k : ℂ) * J / (2 * (Real.pi : ℂ) * I)) ≠ 0 :=
    neg_ne_zero.2 (div_ne_zero (mul_ne_zero hk0 hJ) hpi)
  have hmomk : mom k = ((traceCoef q l0 linf : ℚ) : ℂ) * (lam ^ k / a ^ 2)
      / (-((k : ℂ) * J / (2 * (Real.pi : ℂ) * I))) :=
    (eq_div_iff hcoef).2 (by linear_combination h)
  rw [hmomk, logTailConst]
  field_simp

/-- The `λ = 0` case: "all `ρ_k` with `k ≥ 2` vanish" forces every moment past the first to
vanish.  This is the normalisation under which `lastQuartic_constant` reads off `c = -2` from
`k = 1` alone. -/
theorem logTail_moment_vanish {J : ℂ} {l0 linf : ℤ} {q : ℚ} {rho mom tr0 trFull : ℕ → ℂ}
    (green : GreenHyp J l0 rho mom tr0) (full : FullHyp l0 linf rho trFull)
    (avg : AvgHyp q tr0 trFull) (hJ : J ≠ 0) (hrho : ∀ k, 2 ≤ k → rho k = 0) :
    ∀ k, 2 ≤ k → mom k = 0 := by
  intro k hk
  have h := logTail_moment_shape (a := 1) (lam := 0) green full avg hJ one_ne_zero
    (fun j hj => by rw [hrho j hj, zero_pow (by omega : j ≠ 0), one_pow, zero_div]) k hk
  rw [h, zero_pow (by omega : k ≠ 0), mul_zero, zero_div]

/-- **§2.3, case 2: `V(a) = 0`.**  A double root and a simple root of `A`, with `V(0) = 0` and
`ρ_k = V(a)^k/a²` for `k ≥ 2`, make the moment sequence a logarithmic tail `C V(a)^k/k` with
`C ≠ 0` (because the mass is nonzero, so `ℓ_0 ≠ qℓ`).  A sequence with a logarithmic tail
satisfies no linear recurrence, so if the moments do satisfy one — which they must when the
transform is rational — then `V(a) = 0`. -/
theorem logTail_contradiction {J : ℂ} {l0 linf : ℤ} {q : ℚ} {rho mom tr0 trFull c : ℕ → ℂ}
    {a lam : ℂ} (green : GreenHyp J l0 rho mom tr0) (full : FullHyp l0 linf rho trFull)
    (avg : AvgHyp q tr0 trFull) (hJ : J ≠ 0) (hmass : mom 1 ≠ 0) (ha : a ≠ 0)
    (hrho : ∀ k, 2 ≤ k → rho k = lam ^ k / a ^ 2)
    (hc : ∀ k, 2 ≤ k → c k = mom k) (hrec : EventualLinRec c) : lam = 0 := by
  by_contra hlam
  have htc : traceCoef q l0 linf ≠ 0 := traceCoef_ne_zero green full avg hJ hmass
  refine not_eventualLinRec_log (k₀ := 2) (logTailConst_ne_zero hJ ha htc) hlam
    (fun k hk => ?_) hrec
  rw [hc k hk]
  exact logTail_moment_shape green full avg hJ ha hrho k hk

/-- **The same with the recurrence supplied by rationality.**  The only analytic input beyond
the three trace hypotheses is `RationalAtInfty (Phi μ f g)`: the transform of the bounded `f`
against the integrable density `g`, whose moments `∫ fᵐ g` are the sequence `mom`. -/
theorem quartic_double_simple_log {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
    {f g : α → ℂ} {R : ℝ} (hR : 0 ≤ R) (hf : Measurable f) (hfR : ∀ x, ‖f x‖ ≤ R)
    (hg : Integrable g μ) (hrat : RationalAtInfty (Phi μ f g))
    {J : ℂ} {l0 linf : ℤ} {q : ℚ} {rho mom tr0 trFull : ℕ → ℂ} {a lam : ℂ}
    (hmom : ∀ m : ℕ, mom (m + 1) = ∫ x, f x ^ m * g x ∂μ)
    (green : GreenHyp J l0 rho mom tr0) (full : FullHyp l0 linf rho trFull)
    (avg : AvgHyp q tr0 trFull) (hJ : J ≠ 0) (hmass : mom 1 ≠ 0) (ha : a ≠ 0)
    (hrho : ∀ k, 2 ≤ k → rho k = lam ^ k / a ^ 2) : lam = 0 := by
  refine logTail_contradiction green full avg hJ hmass ha hrho
    (c := fun k => coeff k (momentSeriesPhi μ f g)) (fun k hk => ?_)
    (eventualLinRec_moments_of_rational hR hf hfR hg hrat)
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [coeff_momentSeriesPhi_succ, hmom]

/-! ## D. Non-vacuity, cross-check and guards

The model: `J = 1`, `ℓ_0 = ℓ_∞ = 1`, `q = 0` (so `ℓ_0 - qℓ = 1`), `T_0 ≡ 0`, `T = 2ρ`, and
`ρ_k = λ^k/a²` for `k ≠ 1` with `ρ_1 = 1` normalising the mass.  Green's identity then forces
`M_k = -(2πi) ρ_k / k`. -/

/-- The residue sequence of the model: `ρ_1 = 1` and `ρ_k = λ^k/a²` otherwise. -/
def modelRho (lam a : ℂ) : ℕ → ℂ := fun k => if k = 1 then 1 else lam ^ k / a ^ 2

/-- The moment sequence of the model, forced by Green's identity. -/
def modelMomL (lam a : ℂ) : ℕ → ℂ :=
  fun k => -(2 * (Real.pi : ℂ) * I) * modelRho lam a k / (k : ℂ)

theorem modelRho_one (lam a : ℂ) : modelRho lam a 1 = 1 := by rw [modelRho, ite_eq_left rfl]

theorem modelRho_of_two_le (lam a : ℂ) {k : ℕ} (hk : 2 ≤ k) :
    modelRho lam a k = lam ^ k / a ^ 2 := by
  rw [modelRho, ite_eq_right (by omega)]

theorem modelMomL_green (lam a : ℂ) : GreenHyp 1 1 (modelRho lam a) (modelMomL lam a)
    (fun _ => 0) := by
  intro k hk
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hpi := two_pi_I_ne_zero
  rw [modelMomL]
  push_cast
  field_simp
  ring

theorem modelMomL_full (lam a : ℂ) :
    FullHyp 1 1 (modelRho lam a) (fun k => 2 * modelRho lam a k) := by
  intro k _
  push_cast
  ring

theorem modelMomL_avg (lam a : ℂ) :
    AvgHyp 0 (fun _ => (0 : ℂ)) (fun k => 2 * modelRho lam a k) := by
  intro k _
  rw [Rat.cast_zero, zero_mul]

theorem modelMomL_one_ne (lam a : ℂ) : modelMomL lam a 1 ≠ 0 := by
  rw [modelMomL, modelRho_one]
  simp only [Nat.cast_one, div_one, mul_one, neg_ne_zero]
  exact two_pi_I_ne_zero

theorem traceCoef_model : traceCoef 0 1 1 = 1 := by rw [traceCoef]; norm_num

/-- **Cross-check of `logTail_moment_shape`.**  In the model the moments are
`-(2πi) ρ_k / k` by construction; the general formula predicts
`logTailConst 1 1 (ℓ_0 - qℓ) · λ^k / k = -(2πi) λ^k / k`.  The two agree, computed
independently. -/
theorem logTail_shape_check (lam : ℂ) {k : ℕ} (hk : 2 ≤ k) :
    modelMomL lam 1 k = logTailConst 1 1 (traceCoef 0 1 1) * lam ^ k / (k : ℂ) := by
  rw [modelMomL, modelRho_of_two_le lam 1 hk, logTailConst, traceCoef_model]
  push_cast
  ring

/-- With `λ = 0` the model's moments vanish past the first, so the hypothesis set of
`logTail_contradiction` is satisfiable together with its conclusion. -/
theorem modelMomL_zero_of_two_le (a : ℂ) {k : ℕ} (hk : 2 ≤ k) : modelMomL 0 a k = 0 := by
  rw [modelMomL, modelRho_of_two_le 0 a hk, zero_pow (by omega : k ≠ 0), zero_div, mul_zero,
    zero_div]

/-- **The hypotheses of `logTail_contradiction` are non-vacuous.** -/
theorem logTail_nonvacuous :
    ∃ (J : ℂ) (l0 linf : ℤ) (q : ℚ) (rho mom tr0 trFull c : ℕ → ℂ) (a lam : ℂ),
      GreenHyp J l0 rho mom tr0 ∧ FullHyp l0 linf rho trFull ∧ AvgHyp q tr0 trFull ∧
        J ≠ 0 ∧ mom 1 ≠ 0 ∧ a ≠ 0 ∧ (∀ k, 2 ≤ k → rho k = lam ^ k / a ^ 2) ∧
        (∀ k, 2 ≤ k → c k = mom k) ∧ EventualLinRec c := by
  refine ⟨1, 1, 1, 0, modelRho 0 1, modelMomL 0 1, fun _ => 0,
    fun k => 2 * modelRho 0 1 k, modelMomL 0 1, 1, 0, modelMomL_green 0 1, modelMomL_full 0 1,
    modelMomL_avg 0 1, one_ne_zero, modelMomL_one_ne 0 1, one_ne_zero,
    fun k hk => modelRho_of_two_le 0 1 hk, fun _ _ => rfl, ?_⟩
  exact eventualLinRec_of_eventually_zero (N := 2) fun n hn => modelMomL_zero_of_two_le 1 hn

/-- **`hrho` is load-bearing.**  Drop the case-2 residue shape and `ρ` is unconstrained: the
model with `ρ_k = 0` for `k ≥ 2` satisfies everything else with `λ = 1 ≠ 0`. -/
theorem guard_logTail_rho :
    ∃ (J : ℂ) (l0 linf : ℤ) (q : ℚ) (rho mom tr0 trFull c : ℕ → ℂ) (a lam : ℂ),
      GreenHyp J l0 rho mom tr0 ∧ FullHyp l0 linf rho trFull ∧ AvgHyp q tr0 trFull ∧
        J ≠ 0 ∧ mom 1 ≠ 0 ∧ a ≠ 0 ∧ (∀ k, 2 ≤ k → c k = mom k) ∧ EventualLinRec c ∧
        lam ≠ 0 := by
  refine ⟨1, 1, 1, 0, modelRho 0 1, modelMomL 0 1, fun _ => 0,
    fun k => 2 * modelRho 0 1 k, modelMomL 0 1, 1, 1, modelMomL_green 0 1, modelMomL_full 0 1,
    modelMomL_avg 0 1, one_ne_zero, modelMomL_one_ne 0 1, one_ne_zero, fun _ _ => rfl, ?_,
    one_ne_zero⟩
  exact eventualLinRec_of_eventually_zero (N := 2) fun n hn => modelMomL_zero_of_two_le 1 hn

/-- **`ha` is load-bearing.**  At `a = 0` the shape `ρ_k = λ^k/a²` degenerates to `ρ_k = 0`,
which carries no information: the same model satisfies `hrho` with `λ = 1 ≠ 0`. -/
theorem guard_logTail_a :
    ∃ (J : ℂ) (l0 linf : ℤ) (q : ℚ) (rho mom tr0 trFull c : ℕ → ℂ) (a lam : ℂ),
      GreenHyp J l0 rho mom tr0 ∧ FullHyp l0 linf rho trFull ∧ AvgHyp q tr0 trFull ∧
        J ≠ 0 ∧ mom 1 ≠ 0 ∧ (∀ k, 2 ≤ k → rho k = lam ^ k / a ^ 2) ∧
        (∀ k, 2 ≤ k → c k = mom k) ∧ EventualLinRec c ∧ lam ≠ 0 := by
  refine ⟨1, 1, 1, 0, modelRho 1 0, modelMomL 1 0, fun _ => 0,
    fun k => 2 * modelRho 1 0 k, modelMomL 1 0, 0, 1, modelMomL_green 1 0, modelMomL_full 1 0,
    modelMomL_avg 1 0, one_ne_zero, modelMomL_one_ne 1 0,
    fun k hk => modelRho_of_two_le 1 0 hk, fun _ _ => rfl, ?_, one_ne_zero⟩
  refine eventualLinRec_of_eventually_zero (N := 2) fun n hn => ?_
  rw [modelMomL, modelRho_of_two_le 1 0 hn]
  norm_num

/-- **The recurrence is load-bearing.**  Drop it and the logarithmic model itself — `ρ ≡ 1`,
`M_k = -(2πi)/k` — satisfies every other hypothesis with `λ = 1 ≠ 0`. -/
theorem guard_logTail_rec :
    ∃ (J : ℂ) (l0 linf : ℤ) (q : ℚ) (rho mom tr0 trFull : ℕ → ℂ) (a lam : ℂ),
      GreenHyp J l0 rho mom tr0 ∧ FullHyp l0 linf rho trFull ∧ AvgHyp q tr0 trFull ∧
        J ≠ 0 ∧ mom 1 ≠ 0 ∧ a ≠ 0 ∧ (∀ k, 2 ≤ k → rho k = lam ^ k / a ^ 2) ∧ lam ≠ 0 :=
  ⟨1, 1, 1, 0, modelRho 1 1, modelMomL 1 1, fun _ => 0, fun k => 2 * modelRho 1 1 k, 1, 1,
    modelMomL_green 1 1, modelMomL_full 1 1, modelMomL_avg 1 1, one_ne_zero,
    modelMomL_one_ne 1 1, one_ne_zero, fun k hk => modelRho_of_two_le 1 1 hk, one_ne_zero⟩

/-- **`hmass` is load-bearing.**  Without a nonzero mass the coefficient `ℓ_0 - qℓ` of (4) may
vanish — here `q = 1/2`, `ℓ_0 = ℓ_∞ = 1` — and then every moment is zero whatever `ρ` is. -/
theorem guard_logTail_mass :
    ∃ (J : ℂ) (l0 linf : ℤ) (q : ℚ) (rho mom tr0 trFull c : ℕ → ℂ) (a lam : ℂ),
      GreenHyp J l0 rho mom tr0 ∧ FullHyp l0 linf rho trFull ∧ AvgHyp q tr0 trFull ∧
        J ≠ 0 ∧ a ≠ 0 ∧ (∀ k, 2 ≤ k → rho k = lam ^ k / a ^ 2) ∧
        (∀ k, 2 ≤ k → c k = mom k) ∧ EventualLinRec c ∧ lam ≠ 0 := by
  refine ⟨1, 1, 1, 1 / 2, fun _ => 1, fun _ => 0, fun _ => 1, fun _ => 2, fun _ => 0, 1, 1,
    ?_, ?_, ?_, one_ne_zero, one_ne_zero, ?_, fun _ _ => rfl, ?_, one_ne_zero⟩
  · intro k _; push_cast; ring
  · intro k _; push_cast; ring
  · intro k _; norm_num
  · intro k _; norm_num
  · exact eventualLinRec_of_eventually_zero (N := 0) fun _ _ => rfl

/-- **`hJ` is load-bearing.**  At `J = 0` Green's identity says nothing about the moments: with
`ℓ_0 = 0`, `ℓ_∞ = 2`, `q = 0` the model admits `M ≡ 1`, which does satisfy a recurrence, with
`λ = 1 ≠ 0`. -/
theorem guard_logTail_J :
    ∃ (J : ℂ) (l0 linf : ℤ) (q : ℚ) (rho mom tr0 trFull c : ℕ → ℂ) (a lam : ℂ),
      GreenHyp J l0 rho mom tr0 ∧ FullHyp l0 linf rho trFull ∧ AvgHyp q tr0 trFull ∧
        mom 1 ≠ 0 ∧ a ≠ 0 ∧ (∀ k, 2 ≤ k → rho k = lam ^ k / a ^ 2) ∧
        (∀ k, 2 ≤ k → c k = mom k) ∧ EventualLinRec c ∧ lam ≠ 0 := by
  refine ⟨0, 0, 2, 0, fun _ => 1, fun _ => 1, fun _ => 0, fun _ => 2, fun _ => 1, 1, 1,
    ?_, ?_, ?_, one_ne_zero, one_ne_zero, ?_, fun _ _ => rfl, ?_, one_ne_zero⟩
  · intro k _; push_cast; ring
  · intro k _; push_cast; ring
  · intro k _; norm_num
  · intro k _; norm_num
  · exact (eventualLinRec_geom 1).congr fun n => one_pow n

end Oval

end SemialgMoments

end
end

#print axioms SemialgMoments.eventualLinRec_moments_of_rational
#print axioms SemialgMoments.eval_momentSeriesPhi
#print axioms SemialgMoments.cauchy_eq_Phi
#print axioms SemialgMoments.Oval.derivative_cubic_eval
#print axioms SemialgMoments.Oval.sq_dvd_pow_of_eval_zero
#print axioms SemialgMoments.Oval.logTail_moment_shape
#print axioms SemialgMoments.Oval.logTail_moment_vanish
#print axioms SemialgMoments.Oval.logTail_contradiction
#print axioms SemialgMoments.Oval.quartic_double_simple_log
#print axioms SemialgMoments.Oval.logTail_nonvacuous
#print axioms SemialgMoments.Oval.logTail_shape_check
#print axioms SemialgMoments.Oval.guard_logTail_rho
#print axioms SemialgMoments.Oval.guard_logTail_a
#print axioms SemialgMoments.Oval.guard_logTail_rec
#print axioms SemialgMoments.Oval.guard_logTail_mass
#print axioms SemialgMoments.Oval.guard_logTail_J
