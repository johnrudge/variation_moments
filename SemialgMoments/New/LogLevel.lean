module

public import SemialgMoments.New.HodgeLevel
public import SemialgMoments.New.ZetaUpper
public import SemialgMoments.OAIExt.KummerInstance

/-!
# The level of `log α`

* **Profile.**  For every non-zero algebraic `α`, `log α` (principal branch) is exhibited along
  the Hodge cocharacter by `t · log α` (`exhibits_log`).  The system is the rank-two Kummer
  system of `OAIExt/KummerInstance.lean` (the extension of `ℚ(-1)` by `ℚ(0)` given by
  `H¹(𝔾ₘ, {1, α})`); its cocharacter entry `c(1-t)` with `c = -log α/2πi` combines with the
  periods `log α`, `2πi` to give `log α + c·2πi·(1-t) = t log α`.
* **Upper bound.**  For real algebraic `α > 0`,
  `log α = ∫_0^1 (α-1)/(1+(α-1)x) dx ∈ 𝒦_1` (`log_mem_kzSpan`).
* Hence `ℓ(log α) = 1` for real algebraic `α > 0`, `α ≠ 1` (`ell_log`).
-/

@[expose] public section
noncomputable section

namespace SemialgMoments.LogLevel

open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.KZ
open OAI.NumberTheory.Transcendence.KZ.Degree
open OAI.NumberTheory.Transcendence.MumfordTate
open OAI.NumberTheory.Transcendence.Groups
open SemialgMoments.ArithVar (ell)
open SemialgMoments.OAIExt

/-! ## The profile -/

/-- **`log α` is exhibited by `t · log α`** for every non-zero algebraic `α`. -/
theorem exhibits_log (α : qbarˣ) :
    Exhibits HGeometric (Complex.log ((α : qbar) : ℂ))
      (Polynomial.C (Complex.log ((α : qbar) : ℂ)) * Polynomial.X ^ 1) := by
  obtain ⟨X, h⟩ := isKummerShape_kummerA α
  refine ⟨.of (Option (Fin 1)), X, h.geo, MvPolynomial.X (false, some 0, none), h.read_one,
    fun t => ?_⟩
  have hr : Degree.read X (X.T (t, 1)) (MvPolynomial.X (false, some 0, none))
      = ((X.T (t, 1)) * X.P⁻¹).val (some 0) none := by simp [Degree.read]
  rw [hr, Units.val_mul, Matrix.mul_apply, h.univ, Finset.sum_pair h.ne, h.act_00, h.act_01,
    h.period_01, h.period_11]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    pow_one]
  field_simp [tatePeriod_ne_zero]
  ring

/-- The unit of `qbar` given by a non-zero real algebraic number. -/
def realUnit (α : ℝ) (hα : IsAlgebraic ℚ α) (h0 : α ≠ 0) : qbarˣ :=
  Units.mk0 ⟨(α : ℂ), mem_algebraicClosure_iff.mpr hα.algebraMap⟩ (by
    intro h; apply h0
    simpa using congrArg (fun x : qbar => (x : ℂ)) h)

theorem realUnit_coe (α : ℝ) (hα : IsAlgebraic ℚ α) (h0 : α ≠ 0) :
    ((realUnit α hα h0 : qbar) : ℂ) = (α : ℂ) := rfl

/-- **`log α` is exhibited by `t · log α`** for real algebraic `α > 0`. -/
theorem exhibits_real_log {α : ℝ} (hα : IsAlgebraic ℚ α) (h0 : 0 < α) :
    Exhibits HGeometric (Real.log α : ℂ)
      (Polynomial.C (Real.log α : ℂ) * Polynomial.X ^ 1) := by
  have h := exhibits_log (realUnit α hα h0.ne')
  rwa [realUnit_coe, ← Complex.ofReal_log h0.le] at h

/-! ## The upper bound -/

open MeasureTheory Set
open SemialgMoments.ZetaUpper
open Problem26.KZ (RealAlg ev)

/-- The integrand `(α-1)/(1+(α-1)y)`. -/
def g (α y : ℝ) : ℝ := (α - 1) / (1 + (α - 1) * y)

theorem denom_pos {α y : ℝ} (h0 : 0 < α) (hy : y ∈ Icc (0 : ℝ) 1) : 0 < 1 + (α - 1) * y := by
  obtain ⟨hy0, hy1⟩ := hy
  rcases eq_or_lt_of_le hy1 with rfl | hlt
  · linarith
  · nlinarith [mul_nonneg h0.le hy0]

theorem integral_g {α : ℝ} (h0 : 0 < α) : ∫ y in Ioc (0 : ℝ) 1, g α y = Real.log α := by
  rw [← intervalIntegral.integral_of_le zero_le_one]
  have hderiv : ∀ y ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun y => Real.log (1 + (α - 1) * y)) (g α y) y := by
    intro y hy
    rw [uIcc_of_le zero_le_one] at hy
    have hd := (((hasDerivAt_id y).const_mul (α - 1)).const_add 1).log (denom_pos h0 hy).ne'
    convert hd using 1
    all_goals (try simp only [g, id, mul_one])
  have hcont : ContinuousOn (g α) (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact continuousOn_const.div (by fun_prop) fun y hy => (denom_pos h0 hy).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)]
  simp

theorem integrableOn_g {α : ℝ} (h0 : 0 < α) : IntegrableOn (g α) (Ioc (0 : ℝ) 1) := by
  have hcont : ContinuousOn (g α) (Icc (0 : ℝ) 1) :=
    continuousOn_const.div (by fun_prop) fun y hy => (denom_pos h0 hy).ne'
  exact (hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self

/-- **`log α ∈ 𝒦_1`**: a KZ integral in one variable, for real algebraic `α > 0`. -/
theorem isKZRealIn_log {α : ℝ} (hα : IsAlgebraic ℚ α) (h0 : 0 < α) :
    IsKZRealIn 1 (Real.log α) := by
  let a : RealAlg := ⟨α - 1, sub_mem (mem_algebraicClosure_iff.mpr hα) (one_mem _)⟩
  let Q : MvPolynomial (Fin 1) RealAlg := 1 + MvPolynomial.C a * MvPolynomial.X 0
  have hP : ∀ x : Fin 1 → ℝ, ev (MvPolynomial.C a) x = α - 1 := fun x => by simp [ev, a]
  have hQ : ∀ x : Fin 1 → ℝ, ev Q x = 1 + (α - 1) * x 0 := fun x => by simp [ev, Q, a]
  have hfun : (fun x => ev (MvPolynomial.C a) x / ev Q x) = g α ∘ MeasurableEquiv.funUnique (Fin 1) ℝ := by
    funext x; simp only [hP, hQ, g, Function.comp_apply]; rfl
  have hmp := MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
  have hemb := (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding
  have hcube : cube 1 = MeasurableEquiv.funUnique (Fin 1) ℝ ⁻¹' Ioc 0 1 := by
    ext x; simp [cube, mem_pi, Fin.forall_fin_one]
  refine ⟨[clause 1], MvPolynomial.C a, Q, ?_, ?_, ?_⟩
  · intro h
    have := congrArg (fun p => ev p (0 : Fin 1 → ℝ)) h
    simp only [hQ] at this
    simp [ev] at this
  · rw [hfun, domain_eq, hcube]
    exact (hmp.integrableOn_comp_preimage hemb).mpr (integrableOn_g h0)
  · rw [hfun, domain_eq, hcube]
    exact (hmp.setIntegral_preimage_emb hemb (g α) (Ioc 0 1)).trans (integral_g h0)

theorem log_mem_kzSpan {α : ℝ} (hα : IsAlgebraic ℚ α) (h0 : 0 < α) :
    (Real.log α : ℂ) ∈ kzSpan 1 :=
  Submodule.subset_span ⟨_, ⟨1, le_rfl, isKZRealIn_log hα h0⟩, rfl⟩

theorem log_mem_saSpan {α : ℝ} (hα : IsAlgebraic ℚ α) (h0 : 0 < α) :
    (Real.log α : ℂ) ∈ saSpan 1 :=
  kzSpan_le_saSpan 1 (log_mem_kzSpan hα h0)

theorem log_ne_zero {α : ℝ} (h0 : 0 < α) (h1 : α ≠ 1) : (Real.log α : ℂ) ≠ 0 := by
  exact_mod_cast Real.log_ne_zero_of_pos_of_ne_one h0 h1

/-- **`ℓ(log α) = 1`** for real algebraic `α > 0`, `α ≠ 1`. -/
theorem ell_log {α : ℝ} (hα : IsAlgebraic ℚ α) (h0 : 0 < α) (h1 : α ≠ 1) :
    ell (Real.log α : ℂ) = 1 := by
  have := ell_eq_of_exhibits_monomial (log_ne_zero h0 h1) (exhibits_real_log hα h0)
    (log_mem_saSpan hα h0)
  exact_mod_cast this

/-- `log α ∉ 𝒮_0`: in particular `log α` is not algebraic-valued at a point. -/
theorem log_not_mem_saSpan_zero {α : ℝ} (hα : IsAlgebraic ℚ α) (h0 : 0 < α) (h1 : α ≠ 1) :
    (Real.log α : ℂ) ∉ saSpan 0 :=
  not_mem_saSpan_of_exhibits_monomial (log_ne_zero h0 h1) (exhibits_real_log hα h0)
    (by norm_num)

end SemialgMoments.LogLevel
