module

public import SemialgMoments.New.BranchSpace
public import SemialgMoments.New.BinomSuff
public import SemialgMoments.New.Conseq1
public import SemialgMoments.R.Pair

/-!
# Survey Claim 11.4: the candidate counterexample `1/(1-t) + 1/√(1-t)` is settled

`New/BranchSpace.lean` proves that the representation `mixedRep` (recorded there as the monodromy
of `1/(1-t) + 1/√(1-t)`) violates the uniqueness conclusion of survey Claim 11.4, and
`scalarRep` (the monodromy of `1/√(1-t)`) violates its properness conclusion.  Both functions are
algebraic with rational Taylor coefficients.  The question left open there: is either one a
*semialgebraic moment series* in the survey's sense?

**The survey's sense.**  A semialgebraic moment series is `G(t) = Σ M_m t^m`, where `M_m` are the
moments of a *semialgebraic pair* (survey §2 "The class of measures"; here `SemialgPair`), and the
survey fixes "coefficients in `ℝ_alg` unless explicitly stated otherwise".  The source of Claim
11.4 (`notes/questions/q1_globally_bounded_collapse.md`, Theorem 1) says the same explicitly: "any
semialgebraic pair over `ℝ_alg` in arbitrary dimension with algebraic moments".  The Cauchy
transform `H(s) = G(1/s)/s` differs from `G` by a single-valued factor and a change of variable, so
the choice between the two conventions does not affect the branch representation.

**Answer, over `ℝ_alg`: NO.**  `mixed_not_moment` and `sqrt_not_moment`: neither
`1 + C(2m,m)/4^m` nor `C(2m,m)/4^m` is the moment sequence of a `SemialgPair`.  The proof is the
survey's own Theorem "Algebraic moments" ([sa, Theorem 1.10(i)], here `prop1`): an algebraic
generating function with algebraic coefficients comes from a semialgebraic pair only if it is
rational.  So the candidate does not refute Claim 11.4.

More is true (`rational_of_algebraic_moments`): *every* semialgebraic moment series with algebraic
moments that is algebraic over `ℂ(t)` is rational, so its branch space is the line `ℂ·Y` with
trivial action, where Claim 11.4 holds trivially (`trivialCosocle_of_fixed`, `branchDiff_of_fixed`).
Hence no counterexample to Claim 11.4 can have finite monodromy at all: a counterexample, if one
exists, is transcendental.

**Answer, over `ℝ`: YES.**  `mixed_moment_R` and `sqrt_moment_R`: with real (transcendental)
coefficients allowed, both sequences *are* moment sequences of a `SemialgPairR`: a unit atom (the
constant observable `1` against the uniform density on `(0,1)`) plus the arcsine probability
density `1/(π √(x(1-x)))` on `(0,1)` with observable `x`.  The only non-algebraic datum is the
constant `1/π`.  So the restriction to `ℝ_alg` in Claim 11.4 is
essential: for real-coefficient semialgebraic data with algebraic (even rational) moments the
claim's conclusion fails, in both of the ways exhibited in `BranchSpace.lean`.

What is *not* formalised: the identification of the analytic branch space of the function
`1/(1-t) + 1/√(1-t)` with `mixedRep`.  That identification (the two summands are linearly
independent, a loop around `t = 1` fixes the first and negates the second) is elementary but is
recorded in `BranchSpace.lean` only as a docstring.
-/

open MeasureTheory Set Filter Problem26 PowerSeries
open OAI.NumberTheory.Transcendence

@[expose] public section
noncomputable section

namespace SemialgMoments

namespace BranchCandidate

/-- The Taylor coefficients of `1/√(1-t)`: `C(2m,m)/4^m`. -/
def sqrtCoeff (m : ℕ) : ℂ := (Nat.centralBinom m : ℂ) / 4 ^ m

/-- The Taylor coefficients of `1/(1-t) + 1/√(1-t)`. -/
def mixedCoeff (m : ℕ) : ℂ := 1 + sqrtCoeff m

theorem sqrtCoeff_mem (m : ℕ) : sqrtCoeff m ∈ KZ.Qbar :=
  div_mem (natCast_mem _ _) (pow_mem (by exact_mod_cast natCast_mem KZ.Qbar 4) _)

theorem mixedCoeff_mem (m : ℕ) : mixedCoeff m ∈ KZ.Qbar :=
  add_mem (one_mem _) (sqrtCoeff_mem m)

/-- `(Σ C(2m,m)/4^m t^m)² (1 - t) = 1`: the series is `1/√(1-t)`. -/
theorem sqrtSeries_sq : (mk sqrtCoeff) ^ 2 * (1 - X) = 1 := by
  have h4 : (4 : ℂ⟦X⟧) = C (4 : ℂ) := (map_ofNat C 4).symm
  have h' : (mk fun m => (Nat.centralBinom m : ℂ)) ^ 2 * (1 - C (4 : ℂ) * X) = 1 := by
    rw [← h4]; exact centralBinom_sq
  have h := congrArg (rescale (4⁻¹ : ℂ)) h'
  have hB : rescale (4⁻¹ : ℂ) (mk fun m => (Nat.centralBinom m : ℂ)) = mk sqrtCoeff := by
    ext m
    simp [sqrtCoeff, div_eq_mul_inv, mul_comm]
  have hX : rescale (4⁻¹ : ℂ) (1 - C (4 : ℂ) * X) = 1 - X := by
    ext m
    rw [coeff_rescale, map_sub, map_sub, coeff_C_mul, coeff_one, coeff_X]
    rcases m with _ | _ | m <;> simp
  rw [map_mul, map_pow, hB, hX, map_one] at h
  exact h

theorem one_sub_X_ne_zero : (1 - X : ℂ⟦X⟧) ≠ 0 := fun h => by
  have := congrArg (constantCoeff (R := ℂ)) h
  simp at this

theorem poly_one_sub : ((1 - Polynomial.X : Polynomial ℂ) : ℂ⟦X⟧) = 1 - X := by
  rw [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X]

/-- The geometric series, `(1 - t) Σ t^m = 1`. -/
theorem geom_mul : (1 - X : ℂ⟦X⟧) * mk (fun _ => (1 : ℂ)) = 1 := by
  rw [mul_comm]
  exact PowerSeries.mk_one_mul_one_sub_eq_one ℂ

theorem mixedSeries_eq : mk mixedCoeff = mk (fun _ => (1 : ℂ)) + mk sqrtCoeff := by
  ext m; simp [mixedCoeff]

/-- The defining equation of `G = 1/(1-t) + 1/√(1-t)`: `((1-t) G - 1)² = 1 - t`. -/
theorem mixedSeries_sq : ((1 - X) * mk mixedCoeff - 1) ^ 2 = 1 - X := by
  rw [mixedSeries_eq, mul_add, geom_mul]
  linear_combination (1 - X) * sqrtSeries_sq

theorem sqrt_algebraic : IsAlgebraic (Polynomial ℂ) (mk sqrtCoeff) := by
  refine IsAlgebraic.of_pow (n := 2) (by norm_num) (PS.alg_of_mul (φ := 1 - X) ?_ ?_ ?_)
  · exact one_sub_X_ne_zero
  · rw [← poly_one_sub]; exact PS.alg_coe _
  · rw [mul_comm, sqrtSeries_sq]; exact isAlgebraic_one

theorem geom_algebraic : IsAlgebraic (Polynomial ℂ) (mk fun _ => (1 : ℂ)) := by
  refine PS.alg_of_mul (φ := 1 - X) one_sub_X_ne_zero ?_ ?_
  · rw [← poly_one_sub]; exact PS.alg_coe _
  · rw [geom_mul]; exact isAlgebraic_one

/-- `1/(1-t) + 1/√(1-t)` is algebraic over `ℂ(t)`. -/
theorem mixed_algebraic : IsAlgebraic (Polynomial ℂ) (mk mixedCoeff) := by
  rw [mixedSeries_eq]; exact geom_algebraic.add sqrt_algebraic

theorem natDegree_one_sub : (1 - Polynomial.X : Polynomial ℂ).natDegree = 1 := by
  rw [show (1 - Polynomial.X : Polynomial ℂ) = Polynomial.C (-1) * Polynomial.X + Polynomial.C 1 by
    simp only [map_neg, map_one]; ring]
  exact Polynomial.natDegree_linear (by norm_num)

/-- `1 - t` is not a square in `ℂ(t)`. -/
theorem not_sq_one_sub {p q : Polynomial ℂ} (hq : q ≠ 0) :
    p ^ 2 ≠ q ^ 2 * (1 - Polynomial.X) := fun h => by
  have h0 : (1 - Polynomial.X : Polynomial ℂ) ≠ 0 := fun h => by
    have := natDegree_one_sub; rw [h] at this; simp at this
  have := congrArg Polynomial.natDegree h
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_mul (pow_ne_zero _ hq) h0,
    Polynomial.natDegree_pow, natDegree_one_sub] at this
  omega

/-- `1/√(1-t)` is not rational. -/
theorem sqrt_not_rational : ¬ ∃ p q : Polynomial ℂ, q ≠ 0 ∧ (q : ℂ⟦X⟧) * mk sqrtCoeff = p := by
  rintro ⟨p, q, hq, h⟩
  have hp : p ≠ 0 := fun h0 => by
    rw [h0, Polynomial.coe_zero] at h
    refine mul_ne_zero (by simpa using hq) (fun h1 => ?_) h
    have := congrArg (constantCoeff (R := ℂ)) h1
    simp [sqrtCoeff] at this
  refine not_sq_one_sub (p := q) hp (Polynomial.coe_inj.1 ?_)
  rw [Polynomial.coe_mul, poly_one_sub, Polynomial.coe_pow, Polynomial.coe_pow, ← h]
  linear_combination (-(q : ℂ⟦X⟧) ^ 2) * sqrtSeries_sq

/-- `1/(1-t) + 1/√(1-t)` is not rational. -/
theorem mixed_not_rational :
    ¬ ∃ p q : Polynomial ℂ, q ≠ 0 ∧ (q : ℂ⟦X⟧) * mk mixedCoeff = p := by
  rintro ⟨p, q, hq, h⟩
  refine not_sq_one_sub (p := (1 - Polynomial.X) * p - q) hq (Polynomial.coe_inj.1 ?_)
  rw [Polynomial.coe_mul, poly_one_sub, Polynomial.coe_pow, Polynomial.coe_pow,
    Polynomial.coe_sub, Polynomial.coe_mul, poly_one_sub, ← h]
  linear_combination (q : ℂ⟦X⟧) ^ 2 * mixedSeries_sq

/-! ## Over `ℝ_alg`: not a semialgebraic moment series -/

/-- **The candidate counterexample to survey Claim 11.4 is not a semialgebraic moment series.**
No semialgebraic pair over `ℝ_alg` (any dimension, signed or complex densities, complex
observables) has moments `1 + C(2m,m)/4^m`, i.e. generating function `1/(1-t) + 1/√(1-t)`. -/
theorem mixed_not_moment : ¬ ∃ P : SemialgPair, ∀ m, P.moment m = mixedCoeff m :=
  not_moment_of_not_rational mixedCoeff_mem mixed_algebraic mixed_not_rational

/-- The same for `1/√(1-t)` (the sign character `scalarRep` of `BranchSpace.lean`). -/
theorem sqrt_not_moment : ¬ ∃ P : SemialgPair, ∀ m, P.moment m = sqrtCoeff m :=
  not_moment_of_not_rational sqrtCoeff_mem sqrt_algebraic sqrt_not_rational

/-- **No algebraic counterexample exists.**  A semialgebraic moment series with algebraic moments
which is algebraic over `ℂ(t)` is rational.  Its branch space is therefore a line with trivial
action, where Claim 11.4 holds trivially. -/
theorem rational_of_algebraic_moments (P : SemialgPair) (hm : ∀ m, P.moment m ∈ KZ.Qbar)
    (halg : IsAlgebraic (Polynomial ℂ) (mk P.moment)) :
    ∃ p q : Polynomial ℂ, q ≠ 0 ∧ (q : ℂ⟦X⟧) * mk P.moment = p :=
  let ⟨_, _, _, h⟩ := (prop1 hm halg).1 ⟨P, fun _ => rfl⟩
  rational_of_finsum h

open BranchSpace Submodule in
/-- For a single-valued `Y` (every loop fixes it) the difference space is zero. -/
theorem branchDiff_of_fixed {k V G : Type*} [Field k] [AddCommGroup V] [Module k V] [Monoid G]
    (ρ : G →* Module.End k V) (Y : V) (hfix : ∀ g, ρ g Y = Y) : branchDiff ρ Y = ⊥ := by
  rw [eq_bot_iff, branchDiff, span_le]
  rintro _ ⟨g, rfl⟩
  simp [hfix g]

open BranchSpace Submodule in
/-- For a single-valued `Y` the cosocle condition of `branchSpace_iff` holds: Claim 11.4 is
trivially true for rational series. -/
theorem trivialCosocle_of_fixed {k V G : Type*} [Field k] [AddCommGroup V] [Module k V] [Monoid G]
    (ρ : G →* Module.End k V) (Y : V) (hfix : ∀ g, ρ g Y = Y) : TrivialCosocle ρ Y := by
  intro U _ _ _
  rw [branchDiff_of_fixed ρ Y hfix]
  exact bot_le

/-! ## Over `ℝ`: a semialgebraic moment series -/

/-- The arcsine moments on `(0,1)`: `∫₀¹ y^m dy/√(y(1-y)) = π C(2m,m)/4^m`. -/
theorem arcD_moment (m : ℕ) :
    Integrable (fun y : ℝ => ((y : ℝ) : ℂ) ^ m * arcD y) ∧
      ∫ y : ℝ, ((y : ℝ) : ℂ) ^ m * arcD y = (Real.pi : ℂ) * sqrtCoeff m := by
  obtain ⟨h1, h2⟩ := one_dim zero_le_one (by norm_num : (0 : ℝ) < 1 / 2) arcD_eq m
  have hfun : (fun y : ℝ => ((y : ℝ) : ℂ) ^ m * arcD y) =
      fun y : ℝ => (4 ^ m : ℂ)⁻¹ * (((4 * y : ℝ) : ℂ) ^ m * arcD y) := by
    funext y
    push_cast
    rw [mul_pow]
    field_simp
  rw [hfun]
  refine ⟨h1.const_mul _, ?_⟩
  rw [integral_const_mul, h2, binom_gamma, sqrtCoeff, Nat.centralBinom]
  push_cast
  field_simp

/-- Integrals over `ℝ¹` are integrals over `ℝ`. -/
theorem lift_one {h : ℝ → ℂ} (hh : Integrable h) :
    Integrable (fun x : Fin 1 → ℝ => h (x 0)) ∧ ∫ x : Fin 1 → ℝ, h (x 0) = ∫ y, h y := by
  have hmp := MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
  have hemb := (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding
  exact ⟨(hmp.integrable_comp_emb hemb).2 hh, hmp.integral_comp hemb h⟩

/-- The observable `x` on `ℝ¹`. -/
def obsF (x : Fin 1 → ℝ) : ℂ := ((x 0 : ℝ) : ℂ)

/-- The arcsine probability density `1/(π √(x(1-x)))` on `(0,1)`, on `ℝ¹`. -/
def arcG (x : Fin 1 → ℝ) : ℂ := ((Real.pi⁻¹ : ℝ) : ℂ) * arcD (x 0)

/-- The uniform density on `(0,1)`, on `ℝ¹`. -/
def unitG (x : Fin 1 → ℝ) : ℂ := if 0 < x 0 ∧ x 0 < 1 then 1 else 0

theorem arcG_moment (m : ℕ) :
    Integrable (fun x : Fin 1 → ℝ => obsF x ^ m * arcG x) ∧
      ∫ x : Fin 1 → ℝ, obsF x ^ m * arcG x = sqrtCoeff m := by
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  obtain ⟨h1, h2⟩ := arcD_moment m
  obtain ⟨k1, k2⟩ := lift_one (h1.const_mul ((Real.pi⁻¹ : ℝ) : ℂ))
  have hfun : (fun x : Fin 1 → ℝ => obsF x ^ m * arcG x) =
      fun x : Fin 1 → ℝ => ((Real.pi⁻¹ : ℝ) : ℂ) * (((x 0 : ℝ) : ℂ) ^ m * arcD (x 0)) := by
    funext x
    simp only [obsF, arcG]
    ring
  rw [hfun]
  refine ⟨k1, ?_⟩
  rw [k2, integral_const_mul, h2]
  push_cast
  field_simp

/-- The constant observable `1` against the uniform density on `(0,1)`: an atom of mass `1` at
the value `1`. -/
theorem unitG_moment (m : ℕ) :
    Integrable (fun x : Fin 1 → ℝ => (1 : ℂ) ^ m * unitG x) ∧
      ∫ x : Fin 1 → ℝ, (1 : ℂ) ^ m * unitG x = 1 := by
  have hI : Integrable (fun y : ℝ => (Ioo (0 : ℝ) 1).indicator (fun _ => (1 : ℂ)) y) :=
    (integrable_indicator_iff measurableSet_Ioo).2 (integrableOn_const (by simp))
  obtain ⟨k1, k2⟩ := lift_one hI
  have hfun : (fun x : Fin 1 → ℝ => (1 : ℂ) ^ m * unitG x) =
      fun x : Fin 1 → ℝ => (Ioo (0 : ℝ) 1).indicator (fun _ => (1 : ℂ)) (x 0) := by
    funext x
    simp [unitG, Set.indicator, Set.mem_Ioo]
  rw [hfun]
  refine ⟨k1, ?_⟩
  rw [k2, integral_indicator measurableSet_Ioo]
  simp

theorem sa_obsF : Geo.SA Set.univ obsF := by
  unfold obsF; sadef

theorem sa_unitG : Geo.SA Set.univ unitG := by
  unfold unitG; sadef

theorem sa_arcG : Geo.SA Set.univ arcG := by
  have h1 : Geo.SA Set.univ (fun x : Fin 1 → ℝ => arcD (x 0)) :=
    (sa_arcD (0 : Fin 1)).mono (Set.empty_subset _)
  have h2 : Geo.SA.Const Set.univ (Real.pi⁻¹ : ℝ) := R.constR _
  unfold arcG
  sadef

/-- **Over `ℝ` the sign-character example is a semialgebraic moment series**: the arcsine
probability law on `(0,1)`.  Its series `1/√(1-t)` has rational moments and `W = V`, violating
the properness conclusion of Claim 11.4 (`branchDiff_scalarRep`). -/
theorem sqrt_moment_R : ∃ P : SemialgPairR, ∀ m, P.moment m = sqrtCoeff m := by
  let P : SemialgPairR :=
    { r := 1
      N := fun _ => 1
      f := fun _ => obsF
      g := fun _ => arcG
      semialg_f := fun _ => semialgFunR_iff.2 sa_obsF
      semialg_g := fun _ => semialgFunR_iff.2 sa_arcG
      integrable := fun _ m => (arcG_moment m).1 }
  refine ⟨P, fun m => ?_⟩
  simp only [SemialgPairR.moment, P, Finset.univ_unique, Finset.sum_singleton]
  exact (arcG_moment m).2

/-- **Over `ℝ` the candidate is a semialgebraic moment series.**  On the interval `(0,1)` take
two terms: the constant observable `1` against the uniform density (a unit atom at the value
`1`), and the observable `x` against the arcsine probability density `1/(π √(x(1-x)))`.  The
moments are `1 + C(2m,m)/4^m`, all rational.  The generating function is
`1/(1-t) + 1/√(1-t)`, whose branch representation (`mixedRep`) violates the uniqueness
conclusion of Claim 11.4 (`exists_proper_not_unique_maximal`).  The only transcendental datum is
the constant `1/π`. -/
theorem mixed_moment_R : ∃ P : SemialgPairR, ∀ m, P.moment m = mixedCoeff m := by
  let P : SemialgPairR :=
    { r := 2
      N := fun _ => 1
      f := ![fun _ => 1, obsF]
      g := ![unitG, arcG]
      semialg_f := Fin.forall_fin_two.2
        ⟨semialgFunR_iff.2 (by simp only [Matrix.cons_val_zero]; sadef),
          semialgFunR_iff.2 (by simpa using sa_obsF)⟩
      semialg_g := Fin.forall_fin_two.2
        ⟨semialgFunR_iff.2 (by simpa using sa_unitG), semialgFunR_iff.2 (by simpa using sa_arcG)⟩
      integrable := Fin.forall_fin_two.2
        ⟨fun m => by simpa using (unitG_moment m).1, fun m => by simpa using (arcG_moment m).1⟩ }
  refine ⟨P, fun m => ?_⟩
  simp only [SemialgPairR.moment, P, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [(unitG_moment m).2, (arcG_moment m).2, mixedCoeff]

end BranchCandidate

end SemialgMoments

end
end

#print axioms SemialgMoments.BranchCandidate.mixed_not_moment
#print axioms SemialgMoments.BranchCandidate.sqrt_not_moment
#print axioms SemialgMoments.BranchCandidate.rational_of_algebraic_moments
#print axioms SemialgMoments.BranchCandidate.trivialCosocle_of_fixed
#print axioms SemialgMoments.BranchCandidate.mixed_moment_R
#print axioms SemialgMoments.BranchCandidate.sqrt_moment_R
