module

public import SemialgMoments.New.RealTopFactorialCor
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# Removing the weak-convergence hypothesis from the asymptotic theorem

`RealTopLimits.tendsto_of_weak` and `factorial_realTop_weak` take the weak convergence of the
normalised measures `|P|^{2ℓ} dμ / ∫ |P|^{2ℓ} dμ` as a hypothesis.  On a compact space that
hypothesis is never needed: the normalised measures are probability measures, and the space of
probability measures on a compact metrisable space is itself compact and metrisable, so some
subsequence converges.  This is Prokhorov's theorem in the form Mathlib provides
(`MeasureTheory.ProbabilityMeasure.instCompactSpace` together with
`instMetrizableSpaceProbabilityMeasure`).

`factorial_realTop_subseq` below is therefore the theorem on the factorial functional with no
hypothesis on the measures at all.
-/

set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology MvPolynomial
open scoped Nat ENNReal NNReal

@[expose] public section
noncomputable section

namespace SemialgMoments

section Normalised

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [CompactSpace X]
  {μ : Measure X} [IsFiniteMeasure μ] {P : X → ℝ} {m : ℕ}

/-- `|P|^m dμ`, normalised to total mass one. -/
def normMeasure (μ : Measure X) (P : X → ℝ) (m : ℕ) : Measure X :=
  (ENNReal.ofReal (absMoment μ P m))⁻¹ • μ.withDensity fun x => ENNReal.ofReal (|P x| ^ m)

variable [BorelSpace X]

theorem integrable_abs_pow (hP : Continuous P) (m : ℕ) : Integrable (fun x => |P x| ^ m) μ :=
  (hP.abs.pow m).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem withDensity_abs_pow_univ (hP : Continuous P) :
    (μ.withDensity fun x => ENNReal.ofReal (|P x| ^ m)) Set.univ
      = ENNReal.ofReal (absMoment μ P m) := by
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, absMoment,
    ofReal_integral_eq_lintegral_ofReal (integrable_abs_pow hP m)
      (Eventually.of_forall fun x => by positivity)]

theorem isProbabilityMeasure_normMeasure (hP : Continuous P) (hm : 0 < absMoment μ P m) :
    IsProbabilityMeasure (normMeasure μ P m) := by
  constructor
  rw [normMeasure, Measure.smul_apply, smul_eq_mul, withDensity_abs_pow_univ hP,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hm).ne' ENNReal.ofReal_ne_top]

/-- Integration against the normalised measure. -/
theorem integral_normMeasure (hP : Continuous P) (hm : 0 < absMoment μ P m) (g : X → ℝ) :
    ∫ x, g x ∂(normMeasure μ P m) = (∫ x, |P x| ^ m * g x ∂μ) / absMoment μ P m := by
  have hd : (fun x => ENNReal.ofReal (|P x| ^ m))
      = fun x => ((Real.toNNReal (|P x| ^ m) : ℝ≥0) : ℝ≥0∞) := rfl
  have hmeas : Measurable fun x => Real.toNNReal (|P x| ^ m) :=
    (hP.abs.pow m).measurable.real_toNNReal
  rw [normMeasure, integral_smul_measure, hd, integral_withDensity_eq_integral_smul hmeas,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal hm.le, smul_eq_mul, div_eq_inv_mul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg (abs_nonneg _) m), smul_eq_mul]

end Normalised

section Extract

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [CompactSpace X] [BorelSpace X]
  [T2Space X] [TopologicalSpace.MetrizableSpace X] [TopologicalSpace.SeparableSpace X]
  {μ : Measure X} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] {P : X → ℝ}

/-- **Prokhorov extraction.**  On a compact metrisable space, some subsequence of the normalised
measures `|P|^{2ℓ} dμ / ∫ |P|^{2ℓ} dμ` converges weakly to a probability measure. -/
theorem exists_subseq_weak_limit (hP : Continuous P) (hP0 : P ≠ 0) :
    ∃ (l : ℕ → ℕ) (ν : Measure X), StrictMono l ∧ IsProbabilityMeasure ν ∧
      ∀ ψ : C(X, ℝ), Tendsto (fun j => (∫ x, |P x| ^ (2 * l j) * ψ x ∂μ) /
        absMoment μ P (2 * l j)) atTop (𝓝 (∫ x, ψ x ∂ν)) := by
  obtain ⟨x₀, hx₀, hx₀pos⟩ := exists_isAbsMax hP hP0
  obtain ⟨MP, hMP⟩ := exists_abs_bound hP
  have hlev : 0 < μ.real {x | |P x₀| / 2 ≤ |P x|} :=
    real_superlevel_pos hP (x := x₀) (by linarith)
  have hpos : ∀ m, 0 < absMoment μ P m :=
    absMoment_pos hP.measurable hMP (by linarith) hlev
  haveI : ∀ m, IsProbabilityMeasure (normMeasure μ P (2 * m)) :=
    fun m => isProbabilityMeasure_normMeasure hP (hpos _)
  set Pm : ℕ → ProbabilityMeasure X := fun m => ⟨normMeasure μ P (2 * m), inferInstance⟩ with hPm
  obtain ⟨ν₀, -, l, hl, hconv⟩ :=
    (isCompact_univ (X := ProbabilityMeasure X)).tendsto_subseq (x := Pm) fun n => Set.mem_univ _
  refine ⟨l, ν₀, hl, ν₀.2, fun ψ => ?_⟩
  have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hconv)
    (BoundedContinuousFunction.mkOfCompact ψ)
  refine h.congr fun j => ?_
  simpa [hPm, Function.comp] using integral_normMeasure (μ := μ) hP (hpos (2 * l j)) ψ

end Extract

variable {a b : ℕ}

/-- **Real top layer, factorial functional, with no hypothesis on the measures.**  There is a
subsequence `ℓ_j` and a probability measure `ν` on the simplex, carried by the maximisers of `|R|`,
with `L(f^{2ℓ_j}) / (c^{2ℓ_j} L(R^{2ℓ_j})) → ∫ exp(q_{d-1}(τ, 0) / (d c R(τ))) dν(τ)`.

This is `factorial_realTop_weak` with its weak-convergence hypothesis discharged by Prokhorov's
theorem rather than assumed. -/
theorem factorial_realTop_subseq {d : ℕ} (hd : 1 ≤ d) {R : MvPolynomial (Fin a) ℝ}
    (hR : R.IsHomogeneous d) (hR0 : R ≠ 0) {c : ℂ} (hc : c ≠ 0)
    {q : MvPolynomial (Fin a ⊕ Fin b) ℂ} (hq : q.totalDegree < d) :
    ∃ (l : ℕ → ℕ) (ν : Measure (simplex a)), StrictMono l ∧ IsProbabilityMeasure ν ∧
      (∀ᵐ τ ∂ν, IsAbsMax (fcP R) τ) ∧
      Tendsto (fun j => realTopRatio c R q (2 * l j)) atTop
        (𝓝 (∫ τ, Complex.exp (evalR (topPart (d - 1) q) τ / (d * c * fcP R τ)) ∂ν)) := by
  obtain ⟨l, ν, hl, hν1, hν⟩ :=
    exists_subseq_weak_limit (μ := simplexMeasure a) (continuous_fcP R) (fcP_ne_zero hd hR hR0)
  have : IsFiniteMeasure ν := by haveI := hν1; infer_instance
  have hν' : ∀ ψ : C(simplex a, ℝ),
      Tendsto (fun j => (∫ τ, fcP R τ ^ (2 * l j) * ψ τ ∂simplexMeasure a) /
        ∫ τ, fcP R τ ^ (2 * l j) ∂simplexMeasure a) atTop (𝓝 (∫ τ, ψ τ ∂ν)) := by
    intro ψ
    have h := hν ψ
    simp only [← integral_fcP_pow_even, pow_mul, sq_abs] at h ⊢
    exact h
  obtain ⟨h1, h2⟩ := factorial_realTop_weak hd hR hR0 hc hq hl.tendsto_atTop hν'
  exact ⟨l, ν, hl, hν1, h1, h2⟩

end SemialgMoments
