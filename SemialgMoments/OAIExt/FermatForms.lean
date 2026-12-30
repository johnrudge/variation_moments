module

public import SemialgMoments.OAIExt.LindemannWeierstrass
public import SemialgMoments.New.RealTopFactorialCor

/-!
# Bridge 5, Corollary 1.2D: tied maximisers and Fermat forms

`New/RealTopFactorialCor.lean` proves Bridge 5 Theorem 1.2 and Corollaries 1.2A–C.
Corollary 1.2D was left out because its proof ends in Lindemann–Weierstrass, which
Mathlib does not have.  `OAIExt/LindemannWeierstrass.lean` now supplies it, and this
file completes the corollary.

The arithmetic content is `sum_exp_pos_ne_zero`: a sum `∑ w_j exp(λ_j)` with algebraic
exponents `λ_j` and positive algebraic weights `w_j` cannot vanish.  The exponents need
*not* be distinct — the grouping by distinct values, which is the step the note performs
in one line, is carried out here, and positivity of the weights is what makes each
grouped coefficient non-zero.

This is what settles the tied-maximiser case: for a Fermat form `R_d = ∑ xᵢ^d` the
maximisers `e₁, …, e_a` all have the same critical value, so the distinct-critical-value
tests do not apply, but the weights `1/a` are positive and algebraic.

## What is assumed

The corollary is stated in the weak-limit form of `factorial_realTop_weak`, with the
limit measure given as an explicit finite atomic measure with positive weights.  Two
steps of the note are hypotheses rather than conclusions here:

* that the `λ_j` are algebraic — in the note this follows because each maximiser `τ_j` is
  an isolated point of a semialgebraic set over `ℝ_alg`, hence has algebraic coordinates;
* the Nullstellensatz descent replacing an arbitrary complex `q` by one over `ℚ̄`.

Both are recorded as hypotheses; neither is formalised.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments.OAIExt

open OAI.NumberTheory.Transcendence SemialgMoments
open MeasureTheory Filter Topology MvPolynomial

/-! ## The Lindemann–Weierstrass input -/

/-- **No non-trivial `ℚ̄`-linear relation among exponentials of algebraic numbers.** -/
theorem sum_exp_ne_zero {s : Finset qbar} {g : qbar → qbar} {μ : qbar}
    (hμ : μ ∈ s) (hg : g μ ≠ 0) :
    ∑ lam ∈ s, (g lam : ℂ) * Complex.exp (lam : ℂ) ≠ 0 := by
  intro h
  refine hg (linearIndependent_iff'.mp lindemannWeierstrass s g ?_ μ hμ)
  rw [← h]
  exact Finset.sum_congr rfl fun lam _ => Algebra.smul_def _ _

/-- **Positive algebraic weights, possibly repeated exponents.**  Grouping by the distinct
values of `lam` turns the sum into a `ℚ̄`-linear relation whose coefficients are sums of
positive reals, hence non-zero. -/
theorem sum_exp_pos_ne_zero {ι : Type} [DecidableEq ι] {t : Finset ι} (ht : t.Nonempty)
    {w lam : ι → qbar} {wr : ι → ℝ}
    (hw : ∀ j, ((w j : ℂ)) = (wr j : ℂ)) (hpos : ∀ j, 0 < wr j) :
    ∑ j ∈ t, (w j : ℂ) * Complex.exp ((lam j : ℂ)) ≠ 0 := by
  classical
  obtain ⟨j₀, hj₀⟩ := ht
  set s : Finset qbar := t.image lam with hs
  have hmaps : ∀ j ∈ t, lam j ∈ s := fun j hj => Finset.mem_image_of_mem _ hj
  set G : qbar → qbar := fun L => ∑ j ∈ t with lam j = L, w j with hG
  -- the grouped coefficient at `lam j₀` is a sum of positive reals
  have hfib : j₀ ∈ (t.filter fun j => lam j = lam j₀) := Finset.mem_filter.mpr ⟨hj₀, rfl⟩
  have hGne : G (lam j₀) ≠ 0 := by
    intro h0
    have hc : ((G (lam j₀) : qbar) : ℂ) = ((∑ j ∈ t with lam j = lam j₀, wr j : ℝ) : ℂ) := by
      rw [hG]
      push_cast
      exact Finset.sum_congr rfl fun j _ => hw j
    rw [h0] at hc
    have hzero : (∑ j ∈ t with lam j = lam j₀, wr j) = 0 := by
      have : ((∑ j ∈ t with lam j = lam j₀, wr j : ℝ) : ℂ) = 0 := by simpa using hc.symm
      exact_mod_cast this
    have : 0 < ∑ j ∈ t with lam j = lam j₀, wr j :=
      Finset.sum_pos (fun j _ => hpos j) ⟨j₀, hfib⟩
    rw [hzero] at this
    exact lt_irrefl _ this
  have heq : ∑ j ∈ t, (w j : ℂ) * Complex.exp ((lam j : ℂ))
      = ∑ L ∈ s, (G L : ℂ) * Complex.exp ((L : ℂ)) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun L _ => ?_
    rw [hG]
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]
  rw [heq]
  exact sum_exp_ne_zero (hmaps _ hj₀) hGne

/-! ## Integration against a finite atomic measure -/

lemma integral_atomic {ι : Type} {α : Type} [MeasurableSpace α] [MeasurableSingletonClass α]
    {t : Finset ι} {wr : ι → ℝ} (hwr : ∀ j, 0 ≤ wr j) {pt : ι → α} (F : α → ℂ) :
    ∫ τ, F τ ∂(∑ j ∈ t, ENNReal.ofReal (wr j) • Measure.dirac (pt j))
      = ∑ j ∈ t, (wr j : ℂ) * F (pt j) := by
  rw [integral_finsetSum_measure fun j _ =>
    (integrable_dirac (f := F) (by simp)).smul_measure (by simp)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hwr j)]
  simp [Complex.real_smul]

/-! ## The corollary -/

variable {a b : ℕ}

/-- **Bridge 5, Corollary 1.2D.**  Suppose the normalised measures converge along `l` to a
finite atomic measure `∑ w_j δ_{τ_j}` with strictly positive algebraic weights, and that the
exponents `λ_j = q_{d-1}(τ_j, 0) / (d c R(τ_j))` are algebraic.  Then `L(f^{2ℓ})` does not
vanish along that subsequence, for all large indices — *even when several maximisers are
tied*, as they are for a Fermat form `R = ∑ xᵢ^d`. -/
theorem factorial_realTop_lindemann {d : ℕ} (hd : 1 ≤ d) {R : MvPolynomial (Fin a) ℝ}
    (hR : R.IsHomogeneous d) (hR0 : R ≠ 0) {c : ℂ} (hc : c ≠ 0)
    {q : MvPolynomial (Fin a ⊕ Fin b) ℂ} (hq : q.totalDegree < d)
    {l : ℕ → ℕ} (hl : Tendsto l atTop atTop)
    {ι : Type} [DecidableEq ι] {t : Finset ι} (ht : t.Nonempty)
    {wr : ι → ℝ} (hpos : ∀ j, 0 < wr j) {pt : ι → simplex a}
    {w lam : ι → qbar} (hw : ∀ j, ((w j : ℂ)) = (wr j : ℂ))
    (hlam : ∀ j, ((lam j : ℂ))
      = evalR (topPart (d - 1) q) (pt j) / (d * c * fcP R (pt j)))
    {ν : Measure (simplex a)} [IsFiniteMeasure ν]
    (hatom : ν = ∑ j ∈ t, ENNReal.ofReal (wr j) • Measure.dirac (pt j))
    (hν : ∀ ψ : C(simplex a, ℝ),
      Tendsto (fun j => (∫ τ, fcP R τ ^ (2 * l j) * ψ τ ∂simplexMeasure a) /
        ∫ τ, fcP R τ ^ (2 * l j) ∂simplexMeasure a) atTop (𝓝 (∫ τ, ψ τ ∂ν))) :
    ∀ᶠ j in atTop, factorialL _ (realTopPoly c R q ^ (2 * l j)) ≠ 0 := by
  obtain ⟨-, h2⟩ := factorial_realTop_weak hd hR hR0 hc hq hl hν
  have hval : ∫ τ, Complex.exp (evalR (topPart (d - 1) q) τ / (d * c * fcP R τ)) ∂ν
      = ∑ j ∈ t, (w j : ℂ) * Complex.exp ((lam j : ℂ)) := by
    rw [hatom, integral_atomic (fun j => (hpos j).le)]
    exact Finset.sum_congr rfl fun j _ => by rw [hw j, hlam j]
  have hne : ∫ τ, Complex.exp (evalR (topPart (d - 1) q) τ / (d * c * fcP R τ)) ∂ν ≠ 0 := by
    rw [hval]; exact sum_exp_pos_ne_zero ht hw hpos
  filter_upwards [h2.eventually_ne hne] with j hj h0
  rw [realTopRatio, h0, zero_div] at hj
  exact hj rfl

end SemialgMoments.OAIExt
