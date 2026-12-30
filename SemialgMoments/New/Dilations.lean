module

public import SemialgMoments.New.SurveyStatements
public import SemialgMoments.Independence.Dilations

/-!
# Dilation independence, separation and powers: encodings, and the reduction to disjoint
singular sets

* `PositiveDilationsNaive`, `SeparationPowersNaive`: the earlier encodings of the two results,
  which quantified over an arbitrary nonzero function `G : ℂ → ℂ`.  Both are **false**
  (`not_positiveDilationsNaive`, `not_separationPowersNaive`): the constant function `1`
  satisfies `G(t) - 1 = 0`.  The hypothesis that `G` is a moment series with nonconstant
  observables is essential, since it is what makes `G` transcendental.
* `positiveDilationsStatement_of_separated`: the dilation independence theorem follows from its
  special case in which the scales have pairwise ratios outside a finite set (for a function with
  finite singular set `S`: the sets `S/a` are pairwise disjoint).  This is the second half of the
  proof.

The special case itself needs analytic continuation of the moment series, which the library
does not have; `Independence.algebraicIndependent_of_infinite_conjugates` and
`Independence.exists_smul_eq_of_normal_sup` are its algebraic and group-theoretic steps.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments

/-- The earlier, unfaithful encoding of the dilation independence theorem: any nonzero function. -/
def PositiveDilationsNaive : Prop :=
  ∀ (G : ℂ → ℂ), (∃ z, G z ≠ 0) →
    ∀ (k : ℕ) (a : Fin k → ℝ), (∀ i, 0 < a i) → Function.Injective a →
    ∀ P : MvPolynomial (Fin k) (Polynomial ℂ), P ≠ 0 →
      ∃ t : ℂ, MvPolynomial.eval₂ (Polynomial.evalRingHom t)
        (fun i => G ((a i : ℂ) * t)) P ≠ 0

/-- The earlier, unfaithful encoding of the separation and powers claim: any nonzero function. -/
def SeparationPowersNaive : Prop :=
  ∀ (G : ℂ → ℂ), (∃ z, G z ≠ 0) →
    ∀ (k : ℕ) (a : Fin k → ℝ) (e : Fin k → ℕ),
      (∀ i, 0 < a i) → (∀ i, 1 ≤ e i) → Function.Injective (fun i => (a i, e i)) →
    ∀ P : MvPolynomial (Fin k) (Polynomial ℂ), P ≠ 0 →
      ∃ t : ℂ, MvPolynomial.eval₂ (Polynomial.evalRingHom t)
        (fun i => G ((a i : ℂ) * t ^ (e i))) P ≠ 0

private lemma X_sub_one_ne_zero :
    (MvPolynomial.X 0 - 1 : MvPolynomial (Fin 1) (Polynomial ℂ)) ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.eval fun _ => (2 : Polynomial ℂ)) h
  simp only [map_sub, MvPolynomial.eval_X, map_one, map_zero] at this
  have h2 := congrArg (Polynomial.eval 0) this
  norm_num at h2

/-- The naive encoding of the dilation independence theorem is false: the constant function `1` is
algebraic. -/
theorem not_positiveDilationsNaive : ¬ PositiveDilationsNaive := by
  intro H
  obtain ⟨t, ht⟩ := H (fun _ => 1) ⟨0, one_ne_zero⟩ 1 (fun _ => 1) (fun _ => one_pos)
    (fun i j _ => Subsingleton.elim i j) (MvPolynomial.X 0 - 1) X_sub_one_ne_zero
  simp at ht

/-- The naive encoding of the separation and powers claim is false, for the same reason. -/
theorem not_separationPowersNaive : ¬ SeparationPowersNaive := by
  intro H
  obtain ⟨t, ht⟩ := H (fun _ => 1) ⟨0, one_ne_zero⟩ 1 (fun _ => 1) (fun _ => 1)
    (fun _ => one_pos) (fun _ => le_rfl) (fun i j _ => Subsingleton.elim i j)
    (MvPolynomial.X 0 - 1) X_sub_one_ne_zero
  simp at ht

/-- **The dilation independence theorem from its separated case.**  Suppose that for every
polynomial moment series `G` as in the proposition there is a finite set `C` of positive reals such
that all finite families `G(at)` with pairwise scale ratios outside `C` are algebraically
independent.  Then the dilation independence theorem holds. -/
theorem positiveDilationsStatement_of_separated
    (hsep : ∀ (r : ℕ) (n : Fin r → ℕ) (f h : ∀ i, MvPolynomial (Fin (n i)) ℂ),
      (∀ i c, f i ≠ MvPolynomial.C c) → (∃ m, polyMoment f h m ≠ 0) →
      ∃ C : Finset {a : ℝ // 0 < a}, ∀ W : Finset {a : ℝ // 0 < a},
        (∀ w ∈ W, ∀ w' ∈ W, w ≠ w' → w / w' ∉ C) →
        AlgebraicIndependent (Polynomial ℂ) (fun w : W =>
          PowerSeries.rescale (((w : {a : ℝ // 0 < a}) : ℝ) : ℂ)
            (PowerSeries.mk (polyMoment f h)))) :
    PositiveDilationsStatement := by
  intro r n f h hf hne
  obtain ⟨C, hC⟩ := hsep r n f h hf hne
  exact Independence.algebraicIndependent_rescale_of_separated _ C hC

end SemialgMoments
