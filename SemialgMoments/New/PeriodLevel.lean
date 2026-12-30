module

public import SemialgMoments.New.KZDegreeBase
public import Problem26.ThmZ.Main

/-!
# The higher-dimensional period level obstruction

`integralSpan k ∩ π^(k+1) · 𝒫 = {0}`: a `ℚ̄`-linear combination of absolutely convergent
Kontsevich–Zagier integrals in at most `k` variables is never of the form `π^(k+1) y` with
`y` a period, unless it is zero.

This is **unconditional** (no "period orbit hypothesis"): it is derived from the degree
filtration of `OAI.NumberTheory.Transcendence.KZ.Degree`, whose geometric inputs
(`HComparisonTheorem`, `CellCapture`, …) are all discharged by the `assembled` theorems of
the OAI library.

Main statements:
* `natDegree_profile_le`: a number of cost `≤ d` has Hodge profile of degree `≤ d`.
* `period_level`: `z ∈ integralSpan k`, `y ∈ periodRing`, `z = π^(k+1) * y` imply `z = 0`.
* `pi_pow_not_mem_integralSpan`: `π^(k+1) ∉ integralSpan k`.
* `kzSpan_eq_integralSpan` / `period_level_kz` / `pi_pow_not_mem_kzSpan`: the same, phrased
  with the self-contained `Problem26.KZPeriods`-style definition `IsKZRealIn`.
-/

open MeasureTheory

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

namespace SemialgMoments

open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.KZ
open OAI.NumberTheory.Transcendence.KZ.Degree
open OAI.NumberTheory.Transcendence.MumfordTate
open OAI.NumberTheory.Transcendence.Groups

section General

variable {geo : HPred} [Closed geo] [Comparison geo] [Capture geo]

variable (hpi : Exhibits geo (Real.pi : ℂ) (Polynomial.X * Polynomial.C (Real.pi : ℂ)))

include hpi

/-- The profile of `π ^ n` is `(X * C π) ^ n`; in particular it has degree exactly `n`. -/
theorem natDegree_profile_pi_pow (n : ℕ) :
    (profile geo ((Real.pi : ℂ) ^ n)).natDegree = n := by
  have hne : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [Exhibits.profile_eq (exhibitsPow hpi n), Polynomial.natDegree_pow]
  simp [Polynomial.natDegree_mul, hne]

/-- **Period level obstruction, abstract form.** If `z` has cost at most `k` and
`z = π^(k+1) * y` with `y` a period, then `z = 0`. -/
theorem period_level_cost {k : ℕ} {z y : ℂ} (hz : z ∈ cost geo k)
    (hy : y ∈ periodRing) (h : z = (Real.pi : ℂ) ^ (k + 1) * y) : z = 0 := by
  by_contra hz0
  have hy0 : y ≠ 0 := by rintro rfl; simp at h; exact hz0 h
  have hpy : Exhibits geo y (profile geo y) := exhibits_profile geo hy
  have hmul : Exhibits geo z
      ((Polynomial.X * Polynomial.C (Real.pi : ℂ)) ^ (k + 1) * profile geo y) := by
    rw [h]; exact Exhibits.mul (exhibitsPow hpi (k + 1)) hpy
  have hne : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h1 : ((Polynomial.X * Polynomial.C (Real.pi : ℂ)) ^ (k + 1)) ≠ 0 := by
    refine pow_ne_zero _ ?_
    simp [Polynomial.X_ne_zero, hne]
  have h2 : profile geo y ≠ 0 := Exhibits.ne_zero hpy hy0
  have hdeg : (profile geo z).natDegree = (k + 1) + (profile geo y).natDegree := by
    rw [Exhibits.profile_eq hmul, Polynomial.natDegree_mul h1 h2, Polynomial.natDegree_pow]
    simp [Polynomial.natDegree_mul, hne]
  have := natDegree_profile_le (geo := geo) hz
  omega

end General

/-! ## Target 1: the period level obstruction -/

/-- **Period level obstruction (unconditional).**
If `z` is a `ℚ̄`-linear combination of absolutely convergent Kontsevich–Zagier integrals in at
most `k` variables, `y` is a Kontsevich–Zagier period, and `z = π^(k+1) * y`, then `z = 0`.

Equivalently: `integralSpan k ⊓ π^(k+1) • periodRing = 0`. -/
theorem period_level {k : ℕ} {z y : ℂ} (hz : z ∈ integralSpan k)
    (hy : y ∈ periodRing) (h : z = (Real.pi : ℂ) ^ (k + 1) * y) : z = 0 :=
  period_level_cost (geo := HGeometric) exhibitsPi (integralSpan_le hz) hy h

/-- Set-theoretic form of `period_level`. -/
theorem integralSpan_inter_pi_pow (k : ℕ) :
    (integralSpan k : Set ℂ) ∩ {z | ∃ y ∈ periodRing, z = (Real.pi : ℂ) ^ (k + 1) * y}
      = {0} := by
  ext z
  constructor
  · rintro ⟨hz, y, hy, h⟩
    exact period_level hz hy h
  · rintro rfl
    exact ⟨zero_mem _, 0, zero_mem _, by simp⟩

/-- **Corollary.** `π^(k+1)` is not a `ℚ̄`-linear combination of absolutely convergent
Kontsevich–Zagier integrals in at most `k` variables. -/
theorem pi_pow_not_mem_integralSpan (k : ℕ) :
    ((Real.pi : ℂ) ^ (k + 1)) ∉ integralSpan k := by
  intro h
  have := period_level h (one_mem _) (by ring)
  exact pow_ne_zero _ (by exact_mod_cast Real.pi_ne_zero) this

/-- The case `k = 0`: `π` is not a `ℚ̄`-linear combination of `0`-variable KZ integrals
(which are exactly the real algebraic numbers, so this is `π ∉ ℚ̄`). -/
theorem pi_not_mem_integralSpan_zero : (Real.pi : ℂ) ∉ integralSpan 0 := by
  simpa using pi_pow_not_mem_integralSpan 0

/-- Powers: `cost geo k` is multiplicative in the degree. -/
theorem pow_mem_cost {geo : HPred} [Closed geo] [Capture geo] {k : ℕ} {z : ℂ}
    (hz : z ∈ cost geo k) : ∀ n : ℕ, z ^ n ∈ cost geo (n * k)
  | 0 => by simpa using alg_mem_cost (geo := geo) (d := 0 * k) 1
  | (n + 1) => by
      have := mul_cost (pow_mem_cost hz n) hz
      rw [← pow_succ] at this
      exact cost_mono (by rw [Nat.succ_mul]) this

/-- **`π`-valuation bound** (Corollary 1.2(3) of `diagonal_separation_conjecture.md`).
If `z` is a `ℚ̄`-linear combination of Kontsevich–Zagier integrals in at most `k` variables and
`z^n ∈ π^m·𝒫` for some `m > n·k`, then `z = 0`.  Equivalently
`ν_π(z) := sup {m/n : z^n ∈ π^m 𝒫} ≤ k` on `integralSpan k \ {0}`. -/
theorem pi_valuation_bound {k n m : ℕ} (hn : 1 ≤ n) {z y : ℂ} (hz : z ∈ integralSpan k)
    (hy : y ∈ periodRing) (hm : n * k < m) (h : z ^ n = (Real.pi : ℂ) ^ m * y) : z = 0 := by
  have hpi : (Real.pi : ℂ) ∈ periodRing := PiPeriod.assembled
  have hcost : z ^ n ∈ cost HGeometric (n * k) :=
    pow_mem_cost (integralSpan_le hz) n
  have hsplit : z ^ n = (Real.pi : ℂ) ^ (n * k + 1) * ((Real.pi : ℂ) ^ (m - (n * k + 1)) * y) := by
    rw [h, ← mul_assoc, ← pow_add]
    congr 2
    omega
  have hzero : z ^ n = 0 :=
    period_level_cost (geo := HGeometric) exhibitsPi hcost
      (mul_mem (pow_mem hpi _) hy) hsplit
  exact pow_eq_zero_iff (by omega) |>.mp hzero

/-! ## A self-contained (Mathlib-only) restatement

We repeat `Problem26.KZ.IsKZReal` keeping track of the number of variables. -/

/-- `r` is an absolutely convergent integral, in exactly `n` variables, of a rational function
with real algebraic coefficients over a semialgebraic set given by real algebraic polynomials.
This is `Problem26.KZ.IsKZReal` with the number of variables exposed. -/
def IsKZRealIn (n : ℕ) (r : ℝ) : Prop :=
  ∃ (region : List (List (MvPolynomial (Fin n) Problem26.KZ.RealAlg × Bool)))
    (P Q : MvPolynomial (Fin n) Problem26.KZ.RealAlg),
    Q ≠ 0 ∧
    IntegrableOn (fun x => Problem26.KZ.ev P x / Problem26.KZ.ev Q x)
      (Problem26.KZ.Domain region) volume ∧
    ∫ x in Problem26.KZ.Domain region, Problem26.KZ.ev P x / Problem26.KZ.ev Q x = r

theorem isKZReal_iff_exists (r : ℝ) :
    Problem26.KZ.IsKZReal r ↔ ∃ n, IsKZRealIn n r := by
  constructor
  · rintro ⟨n, region, P, Q, h⟩; exact ⟨n, region, P, Q, h⟩
  · rintro ⟨n, region, P, Q, h⟩; exact ⟨n, region, P, Q, h⟩

/-- The self-contained definition agrees with OAI's `IsRealPeriodIn`. -/
theorem isKZRealIn_iff (n : ℕ) (r : ℝ) : IsKZRealIn n r ↔ IsRealPeriodIn n r := by
  constructor
  · rintro ⟨region, P, Q, hQ, hint, hval⟩
    have hd := P26ThmZBridge.domain_eq (⟨region, P, Q⟩ : Presentation n)
    have hi := P26ThmZBridge.integrand_eq (⟨region, P, Q⟩ : Presentation n)
    refine ⟨⟨region, P, Q⟩, ⟨hQ, ?_⟩, ?_⟩
    · rw [← hd, ← hi]; exact hint
    · rw [Presentation.value, ← hd, ← hi]; exact hval
  · rintro ⟨p, ⟨hQ, hint⟩, hval⟩
    have hd := P26ThmZBridge.domain_eq p
    have hi := P26ThmZBridge.integrand_eq p
    refine ⟨p.region, p.numerator, p.denominator, hQ, ?_, ?_⟩
    · rw [hd, hi]; exact hint
    · rw [hd, hi]; exact hval

/-- The `ℚ̄`-span of the Kontsevich–Zagier integrals in at most `k` variables, defined from
scratch with `Problem26.KZPeriods`-style data. -/
def kzSpan (k : ℕ) : Submodule Problem26.KZ.Qbar ℂ :=
  Submodule.span Problem26.KZ.Qbar
    (Complex.ofReal '' {r : ℝ | ∃ n ≤ k, IsKZRealIn n r})

theorem kzSpan_eq_integralSpan (k : ℕ) : kzSpan k = integralSpan k := by
  unfold kzSpan integralSpan
  congr 2
  ext r
  exact exists_congr fun n => and_congr_right fun _ => isKZRealIn_iff n r

/-- **Period level obstruction, self-contained form.** -/
theorem period_level_kz {k : ℕ} {z y : ℂ} (hz : z ∈ kzSpan k)
    (hy : y ∈ Problem26.KZ.periodRing) (h : z = (Real.pi : ℂ) ^ (k + 1) * y) : z = 0 :=
  period_level ((kzSpan_eq_integralSpan k) ▸ hz)
    (P26ThmZBridge.periodRing_eq ▸ hy) h

/-- **Corollary, self-contained form.** -/
theorem pi_pow_not_mem_kzSpan (k : ℕ) : ((Real.pi : ℂ) ^ (k + 1)) ∉ kzSpan k := by
  rw [kzSpan_eq_integralSpan]
  exact pi_pow_not_mem_integralSpan k

end SemialgMoments

end
end

#print axioms SemialgMoments.period_level
#print axioms SemialgMoments.pi_pow_not_mem_integralSpan
#print axioms SemialgMoments.period_level_kz
#print axioms SemialgMoments.pi_pow_not_mem_kzSpan
#print axioms SemialgMoments.kzSpan_eq_integralSpan
#print axioms SemialgMoments.integralSpan_inter_pi_pow
#print axioms SemialgMoments.pi_valuation_bound
#print axioms SemialgMoments.pow_mem_cost
