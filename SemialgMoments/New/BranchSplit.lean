module

public import SemialgMoments.New.BranchCandidate

/-!
# The branch space claim: an algebraic part cannot hide inside a transcendental moment series

`New/BranchCandidate.lean` shows that an *algebraic* semialgebraic moment series over `ℝ_alg` with
algebraic moments is rational, so a counterexample to the branch space claim must be transcendental.
The natural transcendental candidates are sums

  (a transcendental moment series, e.g. `-log(1-t)/t`) + (an algebraic function with nontrivial
  monodromy, e.g. `1/√(1-t)`),

whose branch representation has a nontrivial simple quotient that splits off (for the example:
`V = ⟨G, 1/t, 1/√(1-t)⟩`, the differences span `⟨1/t, 1/√(1-t)⟩`, and `⟨-log(1-t)/t, 1/t⟩` is a
second maximal invariant subspace, with quotient the sign character).

This file settles all such sums.

* `SemialgPair.add`, `SemialgPair.neg`, `exists_pair_sub`: moment sequences of semialgebraic
  pairs over `ℝ_alg` are closed under sums and differences.
* `not_moment_add_algebraic` — **the split case.**  If `Q` is *any* semialgebraic pair and `a` is
  a sequence of algebraic numbers whose generating function is algebraic and not rational, then
  `Q.moment + a` is not the moment sequence of a semialgebraic pair.  Theorem 1.10(i) therefore
  does forbid the algebraic part inside a transcendental sum, as soon as the transcendental
  summand is itself a moment series.
* `logSqrt_not_moment`: `1/(m+1) + C(2m,m)/4^m` (the series `-log(1-t)/t + 1/√(1-t)`) is not a
  semialgebraic moment sequence over `ℝ_alg`.
* `logSqrt_moment_R`: over `ℝ` it is one — the observable `x` on `(0,1)` against the density
  `1 + 1/(π√(x(1-x)))`.  So the restriction to `ℝ_alg` is essential for transcendental series as
  well, again through the single constant `1/π`.

Not formalised: the identification of the analytic branch space of `-log(1-t)/t + 1/√(1-t)` with
the three-dimensional representation described above (elementary; docstring level only).
-/

open MeasureTheory Set Filter Problem26 PowerSeries
open OAI.NumberTheory.Transcendence

@[expose] public section
noncomputable section

namespace SemialgMoments

namespace SemialgPair

/-! ## Sums and differences of pairs -/

section Add

variable (P Q : SemialgPair)

/-- Dimensions of the terms of `P + Q`, indexed by the disjoint union. -/
def addN : Fin P.r ⊕ Fin Q.r → ℕ := Sum.elim P.N Q.N

/-- Observables of `P + Q`. -/
def addF : ∀ s, (Fin (addN P Q s) → ℝ) → ℂ
  | .inl a => P.f a
  | .inr b => Q.f b

/-- Densities of `P + Q`. -/
def addG : ∀ s, (Fin (addN P Q s) → ℝ) → ℂ
  | .inl a => P.g a
  | .inr b => Q.g b

/-- The sum of two semialgebraic pairs: all terms of both. -/
def add : SemialgPair where
  r := P.r + Q.r
  N i := addN P Q (finSumFinEquiv.symm i)
  f i := addF P Q (finSumFinEquiv.symm i)
  g i := addG P Q (finSumFinEquiv.symm i)
  semialg_f i := by
    rcases finSumFinEquiv.symm i with a | b
    · exact P.semialg_f a
    · exact Q.semialg_f b
  semialg_g i := by
    rcases finSumFinEquiv.symm i with a | b
    · exact P.semialg_g a
    · exact Q.semialg_g b
  integrable i m := by
    rcases finSumFinEquiv.symm i with a | b
    · exact P.integrable a m
    · exact Q.integrable b m

theorem add_moment (m : ℕ) : (P.add Q).moment m = P.moment m + Q.moment m := by
  exact (Equiv.sum_comp finSumFinEquiv.symm
    (fun s => ∫ x, addF P Q s x ^ m * addG P Q s x)).trans (Fintype.sum_sum_type _)

end Add

/-- The pair with the opposite densities. -/
def neg (P : SemialgPair) : SemialgPair where
  r := P.r
  N := P.N
  f := P.f
  g i x := -P.g i x
  semialg_f := P.semialg_f
  semialg_g i := by
    have h := semialgFun_iff.1 (P.semialg_g i)
    exact semialgFun_iff.2 (by sadef)
  integrable i m := by
    have := (P.integrable i m).neg
    refine this.congr (Filter.Eventually.of_forall fun x => ?_)
    simp

theorem neg_moment (P : SemialgPair) (m : ℕ) : P.neg.moment m = -P.moment m := by
  simp only [moment, neg, mul_neg]
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => integral_neg _

end SemialgPair

/-- Moment sequences of semialgebraic pairs are closed under differences. -/
theorem exists_pair_sub (P Q : SemialgPair) :
    ∃ R : SemialgPair, ∀ m, R.moment m = P.moment m - Q.moment m :=
  ⟨P.add Q.neg, fun m => by rw [SemialgPair.add_moment, SemialgPair.neg_moment, sub_eq_add_neg]⟩

/-- **The split case of the branch space claim.**  Adding to the moment sequence of any
semialgebraic pair a sequence of algebraic numbers with algebraic, non-rational generating function
never gives a semialgebraic moment sequence (over `ℝ_alg`).  No hypothesis on `Q`: its moments may
be transcendental numbers and its series transcendental. -/
theorem not_moment_add_algebraic (Q : SemialgPair) {a : ℕ → ℂ} (ha : ∀ m, a m ∈ KZ.Qbar)
    (halg : IsAlgebraic (Polynomial ℂ) (mk a))
    (hrat : ¬ ∃ p q : Polynomial ℂ, q ≠ 0 ∧ (q : ℂ⟦X⟧) * mk a = p) :
    ¬ ∃ P : SemialgPair, ∀ m, P.moment m = Q.moment m + a m := by
  rintro ⟨P, hP⟩
  obtain ⟨R, hR⟩ := exists_pair_sub P Q
  exact not_moment_of_not_rational ha halg hrat ⟨R, fun m => by rw [hR, hP]; ring⟩

namespace BranchCandidate

/-! ## The example `-log(1-t)/t + 1/√(1-t)` -/

/-- The moments of `x` on `(0,1)`: `∫₀¹ x^m dx = 1/(m+1)`. -/
theorem unitG_obs_moment (m : ℕ) :
    Integrable (fun x : Fin 1 → ℝ => obsF x ^ m * unitG x) ∧
      ∫ x : Fin 1 → ℝ, obsF x ^ m * unitG x = 1 / ((m : ℂ) + 1) := by
  have hI : Integrable (fun y : ℝ => (Ioo (0 : ℝ) 1).indicator (fun y : ℝ => ((y : ℝ) : ℂ) ^ m) y) :=
    (integrable_indicator_iff measurableSet_Ioo).2
      (((by fun_prop : Continuous fun y : ℝ => ((y : ℝ) : ℂ) ^ m).integrableOn_Icc).mono_set
        Ioo_subset_Icc_self)
  obtain ⟨k1, k2⟩ := lift_one hI
  have hfun : (fun x : Fin 1 → ℝ => obsF x ^ m * unitG x) =
      fun x : Fin 1 → ℝ => (Ioo (0 : ℝ) 1).indicator (fun y : ℝ => ((y : ℝ) : ℂ) ^ m) (x 0) := by
    funext x
    by_cases h : 0 < x 0 ∧ x 0 < 1 <;> simp [obsF, unitG, Set.indicator, Set.mem_Ioo, h]
  rw [hfun]
  refine ⟨k1, ?_⟩
  rw [k2, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one]
  have h1 : ∫ y in (0 : ℝ)..1, ((y : ℝ) : ℂ) ^ m = ((∫ y in (0 : ℝ)..1, y ^ m : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    exact intervalIntegral.integral_congr fun y _ => by push_cast; rfl
  rw [h1, integral_pow]
  push_cast
  simp

/-- The moments `1/(m+1) + C(2m,m)/4^m` of `-log(1-t)/t + 1/√(1-t)`. -/
def logSqrtCoeff (m : ℕ) : ℂ := 1 / ((m : ℂ) + 1) + sqrtCoeff m

/-- The uniform law on `(0,1)` with observable `x`, as a semialgebraic pair over `ℝ_alg`. -/
def uniformPair : SemialgPair where
  r := 1
  N _ := 1
  f _ := obsF
  g _ := unitG
  semialg_f _ := semialgFun_iff.2 (by unfold obsF; sadef)
  semialg_g _ := semialgFun_iff.2 (by unfold unitG; sadef)
  integrable _ m := (unitG_obs_moment m).1

theorem uniformPair_moment (m : ℕ) : uniformPair.moment m = 1 / ((m : ℂ) + 1) := by
  show ∑ _i : Fin 1, (∫ x : Fin 1 → ℝ, obsF x ^ m * unitG x) = _
  simp [(unitG_obs_moment m).2]

/-- **`-log(1-t)/t + 1/√(1-t)` is not a semialgebraic moment series over `ℝ_alg`**, although its
moments `1/(m+1) + C(2m,m)/4^m` are rational, it is transcendental, and its first summand is a
moment series. -/
theorem logSqrt_not_moment : ¬ ∃ P : SemialgPair, ∀ m, P.moment m = logSqrtCoeff m := by
  rintro ⟨P, hP⟩
  exact not_moment_add_algebraic uniformPair sqrtCoeff_mem sqrt_algebraic sqrt_not_rational
    ⟨P, fun m => by rw [hP, uniformPair_moment, logSqrtCoeff]⟩

/-- **Over `ℝ` it is a semialgebraic moment series**: the observable `x` on `(0,1)` against the
density `1 + 1/(π√(x(1-x)))`.  The only non-algebraic datum is `1/π`. -/
theorem logSqrt_moment_R : ∃ P : SemialgPairR, ∀ m, P.moment m = logSqrtCoeff m := by
  let P : SemialgPairR :=
    { r := 2
      N := fun _ => 1
      f := ![obsF, obsF]
      g := ![unitG, arcG]
      semialg_f := Fin.forall_fin_two.2
        ⟨semialgFunR_iff.2 (by simpa using sa_obsF), semialgFunR_iff.2 (by simpa using sa_obsF)⟩
      semialg_g := Fin.forall_fin_two.2
        ⟨semialgFunR_iff.2 (by simpa using sa_unitG), semialgFunR_iff.2 (by simpa using sa_arcG)⟩
      integrable := Fin.forall_fin_two.2
        ⟨fun m => by simpa using (unitG_obs_moment m).1,
          fun m => by simpa using (arcG_moment m).1⟩ }
  refine ⟨P, fun m => ?_⟩
  simp only [SemialgPairR.moment, P, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [(unitG_obs_moment m).2, (arcG_moment m).2, logSqrtCoeff]

end BranchCandidate

end SemialgMoments

end
end

#print axioms SemialgMoments.SemialgPair.add_moment
#print axioms SemialgMoments.exists_pair_sub
#print axioms SemialgMoments.not_moment_add_algebraic
#print axioms SemialgMoments.BranchCandidate.logSqrt_not_moment
#print axioms SemialgMoments.BranchCandidate.logSqrt_moment_R
