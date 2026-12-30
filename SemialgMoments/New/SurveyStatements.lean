module

public import SemialgMoments.New.Transform
public import SemialgMoments.New.SASpan
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Expand

/-!
# Statements of the survey's remaining results

Everything in this file is a `Prop`-valued **definition**, not a theorem.  Each records one
result of the survey that is not proved in the formalisation, so that its meaning is fixed
precisely and any future proof can be checked against the intended claim.  Nothing here is
asserted, and nothing here is used by any theorem elsewhere in the library.

Why each is unproved is recorded in its docstring: either the survey itself calls the result
*proposed*, or the proof needs infrastructure the library does not have.
-/

@[expose] public section
noncomputable section

namespace SemialgMoments

open MeasureTheory Complex MvPolynomial

/-- The transform of a semialgebraic pair, `H(s) = Σ_i ∫ g_i/(s - f_i)`. -/
def pairCauchy (P : SemialgPair) (s : ℂ) : ℂ :=
  ∑ i, ∫ x, P.g i x * (s - P.f i x)⁻¹

/-- `M*_m = M_m - Σ_b b^m ν({b})`: the `m`-th moment with the point masses of the value
distribution removed (survey §10, "Removing the point masses").  The sum is finite by
`mass_support_finite`. -/
def SemialgPair.momentStar (P : SemialgPair) (m : ℕ) : ℂ :=
  P.moment m - ∑ᶠ a : ℂ, P.mass {a} * a ^ m

/-- "`H` is algebraic over `ℂ(s)`", in the library's convention (the one of `thm_1_10_i`): the
generating function `Σ_m M_m t^m = s H(s)`, `t = 1/s`, is algebraic over `ℂ[t]`. -/
def SemialgPair.AlgebraicGerm (P : SemialgPair) : Prop :=
  IsAlgebraic (Polynomial ℂ) (PowerSeries.mk P.moment)

/-- **Survey Claim 10.3 (Bridge 2, the unfiltered statement).**  If `H` is algebraic over `ℂ(s)`
then every `M*_m` lies in `π𝒫`, with no assumption that the moments themselves are algebraic.

The point masses **must** be removed: an earlier encoding with `P.moment m` in place of
`P.momentStar m` is refuted in `New/BridgeTwo.lean` (`not_bridgeTwo_naive`) by a single point
mass.  Not proved in general.  Proved there: the rational case (`bridgeTwo_rational`), the case of
algebraic moments (`bridgeTwo_of_qbar_moments`), and the reduction to atom-free pairs
(`bridgeTwoStatement_iff_atomfree`).  The general case needs the fact that an algebraic `H` is a
`ℂ`-combination of functions algebraic over `ℚ̄(s)`, which the note derives from a Gauss–Manin
differential equation over `ℚ̄`; the library has no such equation.

Gauss–Manin regularity itself is stated in `New/GaussManin.lean` as `GaussManinRegularity`, and
`bridgeTwo_of_gaussManin` proves this claim conditionally on it for pairs whose germ at `∞` is
single-valued (holomorphic off some finite set, which need not be algebraic: removability
elsewhere is derived there as the paper's `cor:poles`). -/
def BridgeTwoStatement : Prop :=
  ∀ P : SemialgPair, P.AlgebraicGerm → ∀ m : ℕ, piP (P.momentStar m)

/-- **Survey Claim 10.4 (fixed dimension), first row, moments.**  With at most `n ≥ 1` real
variables in each summand and `H` algebraic, each `M*_m` lies in `π 𝒮_{n-1}`.

The clause of the claim about principal coefficients of the branches of `H_*` at finite points is
not encoded.  Not proved: the survey calls the table *proposed*, and the proposed proof rests on
Lemma 10.5 (`FilteredPrincipalPartsStatement`).  It implies `BridgeTwoStatement`
(`bridgeTwo_of_fixedDimension`). -/
def FixedDimensionStatement : Prop :=
  ∀ (n : ℕ) (P : SemialgPair), 1 ≤ n → (∀ i, P.N i ≤ n) →
    P.AlgebraicGerm →
    ∀ m : ℕ, ∃ y ∈ saSpan (n - 1), P.momentStar m = (Real.pi : ℂ) * y

/-- Polynomial data: every summand is a bounded semialgebraic domain with a polynomial density
and a polynomial observable, all over `ℚ̄`. -/
def SemialgPair.IsPolyData (P : SemialgPair) : Prop :=
  ∀ i, ∃ (A : Set (Fin (P.N i) → ℝ)) (f h : MvPolynomial (Fin (P.N i)) ℂ),
    SemialgSet A ∧ Bornology.IsBounded A ∧
    (∀ d, f.coeff d ∈ Problem26.KZ.Qbar) ∧ (∀ d, h.coeff d ∈ Problem26.KZ.Qbar) ∧
    P.f i = evR f ∧ P.g i = A.indicator (evR h)

/-- **Survey Claim 10.4 (fixed dimension), second row, moments.**  For bounded semialgebraic
domains, polynomial densities and polynomial observables, each `M*_m` lies in `π 𝒮_{n-2}`; since
`𝒮_j = 0` for `j < 0`, this means `M*_m = 0` when `n = 1`.  Not proved. -/
def FixedDimensionPolyStatement : Prop :=
  ∀ (n : ℕ) (P : SemialgPair), 1 ≤ n → (∀ i, P.N i ≤ n) → P.IsPolyData →
    P.AlgebraicGerm →
    ∀ m : ℕ, (n = 1 → P.momentStar m = 0) ∧
      (2 ≤ n → ∃ y ∈ saSpan (n - 2), P.momentStar m = (Real.pi : ℂ) * y)

/-- **Survey Lemma 10.5 (filtered principal parts).**  In `N` variables the `w^{-j}` coefficient
of the Mellin integral `∫ r^w g` lies in `𝒮_{N-j}`.

Stated against a supplied Laurent coefficient `c`, so that the statement does not presuppose a
formalisation of meromorphic continuation.

**This encoding is false**: `not_filteredPrincipalPartsStatement` in
`New/FilteredPrincipalParts.lean` refutes it (`N = j = 1`, `r = |x|`, `g = π x⁻¹ 1_{(0,1]}`,
coefficient `π ∉ 𝒮_0`).  It omits the hypothesis that `r` and `g` are semialgebraic.  The
corrected statement is `FilteredPrincipalParts`, and it is **proved**
(`filteredPrincipalParts`, `filtered_principal_parts`): rectilinearisation is available in the
vendored cube library (`Rect.complete`).  The definition is kept unchanged only so that the
refutation has something to refer to. -/
def FilteredPrincipalPartsStatement : Prop :=
  ∀ (N j : ℕ) (r : (Fin N → ℝ) → ℝ) (g : (Fin N → ℝ) → ℂ) (c : ℂ),
    1 ≤ j →
    (∀ x, 0 ≤ r x) →
    -- `c` is the `w^{-j}` Laurent coefficient of `w ↦ ∫ r^w g` at `w = 0`
    (Filter.Tendsto (fun w : ℝ => (w : ℂ) ^ j * ∫ x, ((Real.rpow (r x) w : ℝ) : ℂ) * g x)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds c)) →
    c ∈ saSpan (N - j)

/-- **Survey Proposition 11.1 (positive dilations).**  For a nonzero polynomial moment series
`G = Σ_m M_m t^m` (Theorem `th:poly`, `polyMoment`) with every `f_i` nonconstant, the family
`(G(at))_{a>0}` is algebraically independent over `ℂ(t)`.

`G(at)` is `PowerSeries.rescale a G`.  Independence is stated over `ℂ[t]` inside `ℂ⟦t⟧`, which
is equivalent to independence over `ℂ(t)` inside `ℂ((t))` by clearing denominators.

An earlier encoding quantified over an arbitrary nonzero function `G : ℂ → ℂ` and is false
(`not_positiveDilationsNaive` in `New/Dilations.lean`).

Not proved.  The survey's argument is correct granted its analytic input: `G` continues along
every path avoiding a finite set, with moderate growth, so that a transcendental `G` has
infinitely many branches.  That input (Gauss–Manin regularity for cube integrals) is not in the
library.  Every other step is formalised: the orbit-generation step
(`Independence.exists_smul_eq_of_normal_sup`), independence when the singular sets are disjoint
(`Independence.algebraicIndependent_of_infinite_conjugates`), and the removal of overlaps
(`Independence.algebraicIndependent_rescale_of_separated`, whence
`positiveDilationsStatement_of_separated`).

That analytic input is stated in `New/GaussManin.lean` as `GaussManinRegularity`, and
`polyPair_not_germSingleValued` derives from it the one-branch case of the branch count: over
`ℚ̄` the germ of a nonzero polynomial moment series admits no single-valued holomorphic
continuation to the complement of any finite set. -/
def PositiveDilationsStatement : Prop :=
  ∀ (r : ℕ) (n : Fin r → ℕ) (f h : ∀ i, MvPolynomial (Fin (n i)) ℂ),
    (∀ i c, f i ≠ MvPolynomial.C c) → (∃ m, polyMoment f h m ≠ 0) →
    AlgebraicIndependent (Polynomial ℂ)
      (fun a : {a : ℝ // 0 < a} =>
        PowerSeries.rescale ((a : ℝ) : ℂ) (PowerSeries.mk (polyMoment f h)))

/-- **Survey Claim 11.3 (separation and powers), the power theorem over `K = ℂ(t)`.**  For `G`
as in Proposition 11.1 the family `(G(at^m))_{a>0, m≥1}` is algebraically independent over
`ℂ(t)`.  Here `G(at^m)` is `PowerSeries.expand m (PowerSeries.rescale a G)`.

An earlier encoding quantified over an arbitrary nonzero function `G : ℂ → ℂ` and is false
(`not_separationPowersNaive` in `New/Dilations.lean`).

Not proved.  Granted the same analytic input as Proposition 11.1, the notes contain a proof
which survives checking (the normal-subgroup orbit bound, formalised as
`Independence.finite_orbit_finset_sup_of_normal`, and a counting argument over boxes of degrees
and scales, not formalised).  The other half of the claim, the *separation theorem* (linear
disjointness of `ℳ` from the algebraic closure of the diagonal field `𝒟`, and independence with
coefficients algebraic over `𝒟`) is not encoded here: it rests on unproved arithmetic input
and remains open. -/
def SeparationPowersStatement : Prop :=
  ∀ (r : ℕ) (n : Fin r → ℕ) (f h : ∀ i, MvPolynomial (Fin (n i)) ℂ),
    (∀ i c, f i ≠ MvPolynomial.C c) → (∃ m, polyMoment f h m ≠ 0) →
    AlgebraicIndependent (Polynomial ℂ)
      (fun p : {a : ℝ // 0 < a} × {m : ℕ // m ≠ 0} =>
        PowerSeries.expand p.2.1 p.2.2
          (PowerSeries.rescale ((p.1 : ℝ) : ℂ) (PowerSeries.mk (polyMoment f h))))

/-- **Survey Claim 11.4 (branch space).**  For a nonzero semialgebraic moment series with
algebraic moments, the span of `γY - Y` over all continuation loops is the unique maximal proper
invariant subspace of the span `V` of the branches, with one-dimensional trivial quotient.

Stated for an abstract monodromy action on a finite-dimensional space.

**This encoding is false**: `not_branchSpaceStatement` in `New/BranchSpace.lean` refutes it
(`V = ℂ`, one loop acting by `-1`).  It drops three hypotheses of the survey: that `V` is spanned
by the branches of `Y`, that loops compose, and the arithmetic hypothesis (a semialgebraic pair
over the real algebraic numbers with algebraic moments).  Restoring the first two is still not
enough (`not_branchSpaceStatementSpan`, `exists_proper_not_unique_maximal`).  The exact missing
hypothesis is that every simple quotient of `V` is trivial: `BranchSpace.branchSpace_iff` and
`BranchSpace.branchSpace_of_trivialCosocle`.  That hypothesis for moment series is the
arithmetic content of the claim and is not formalised.  The definition is kept unchanged only
so that the refutation has something to refer to. -/
def BranchSpaceStatement : Prop :=
  ∀ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : Module.Finite ℂ V)
    (Γ : Type) (act : Γ → V ≃ₗ[ℂ] V) (Y : V),
    Y ≠ 0 →
    let W : Submodule ℂ V := Submodule.span ℂ {v | ∃ γ : Γ, v = act γ Y - Y}
    (W ≠ ⊤ ∧ (∀ γ : Γ, ∀ w ∈ W, act γ w ∈ W) ∧
      (∀ U : Submodule ℂ V, U ≠ ⊤ → (∀ γ : Γ, ∀ u ∈ U, act γ u ∈ U) → U ≤ W) ∧
      Module.rank ℂ (V ⧸ W) = 1)

end SemialgMoments

end
end
