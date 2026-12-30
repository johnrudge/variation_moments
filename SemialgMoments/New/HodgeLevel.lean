module

public import SemialgMoments.New.KZDegreeBase
public import SemialgMoments.New.SASpan
public import SemialgMoments.New.ArithVarDefs

/-!
# The level is bounded below by the Hodge degree

If a period `z` is exhibited along the Hodge cocharacter by a polynomial `P`
(`Degree.Exhibits HGeometric z P`), then

* `z ∈ 𝒦_q` forces `deg P ≤ q` (`natDegree_le_of_mem_kzSpan`, the OAI degree bound);
* `z ∈ 𝒮_q` forces `deg P ≤ q` (`natDegree_le_of_mem_saSpan`), by squaring:
  `z² ∈ 𝒮_{2q} ⊆ 𝒦_{2q+1}` is exhibited by `P²`, so `2 deg P ≤ 2q + 1`;
* hence `deg P ≤ ℓ(z)` (`natDegree_le_ell`).

No hypothesis `z ≠ 0` is needed. Profiles of the form `c·t^w` with `c ≠ 0` give
`ℓ(z) ≥ w` (`le_ell_of_exhibits_monomial`), and an upper bound `z ∈ 𝒮_w` then gives
`ℓ(z) = w` (`ell_eq_of_exhibits_monomial`). As a check, this recovers `ℓ(π^j) = j`
(`ell_pi_pow`, for `j ≥ 1`). Everything here is unconditional, with the standard axioms only.
-/

set_option linter.unusedSectionVars false

@[expose] public section

noncomputable section

namespace SemialgMoments

open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.KZ
open OAI.NumberTheory.Transcendence.KZ.Degree
open OAI.NumberTheory.Transcendence.MumfordTate
open OAI.NumberTheory.Transcendence.Groups
open SemialgMoments.ArithVar (ell)

variable {z : ℂ} {P : Polynomial ℂ}

/-- **Hodge degree bound on `𝒦_q`.** -/
theorem natDegree_le_of_mem_kzSpan (h : Exhibits HGeometric z P) {q : ℕ}
    (hz : z ∈ kzSpan q) : P.natDegree ≤ q := by
  rw [kzSpan_eq_integralSpan] at hz
  have := natDegree_profile_le (geo := HGeometric) (integralSpan_le hz)
  rwa [Exhibits.profile_eq h] at this

/-- **Hodge degree bound on `𝒮_q`**, by the squaring argument. -/
theorem natDegree_le_of_mem_saSpan (h : Exhibits HGeometric z P) {q : ℕ}
    (hz : z ∈ saSpan q) : P.natDegree ≤ q := by
  have hk : z ^ 2 ∈ kzSpan (q + q + 1) := saSpan_le_kzSpan (q + q) (sq_mem_saSpan hz)
  have := natDegree_le_of_mem_kzSpan (exhibitsPow h 2) hk
  rw [Polynomial.natDegree_pow] at this
  omega

/-- **The level is at least the Hodge degree.** -/
theorem natDegree_le_ell (h : Exhibits HGeometric z P) : (P.natDegree : ℕ∞) ≤ ell z :=
  le_iInf₂ fun q hq => by exact_mod_cast natDegree_le_of_mem_saSpan h hq

/-- A profile `c·t^w` with `c ≠ 0` keeps `z` out of `𝒮_q` for `q < w`. -/
theorem not_mem_saSpan_of_exhibits_monomial {c : ℂ} (hc : c ≠ 0) {w : ℕ}
    (h : Exhibits HGeometric z (Polynomial.C c * Polynomial.X ^ w)) {q : ℕ} (hq : q < w) :
    z ∉ saSpan q := fun hz => by
  have := natDegree_le_of_mem_saSpan h hz
  rw [Polynomial.natDegree_C_mul_X_pow _ _ hc] at this
  omega

/-- The same for `𝒦_q`. -/
theorem not_mem_kzSpan_of_exhibits_monomial {c : ℂ} (hc : c ≠ 0) {w : ℕ}
    (h : Exhibits HGeometric z (Polynomial.C c * Polynomial.X ^ w)) {q : ℕ} (hq : q < w) :
    z ∉ kzSpan q := fun hz =>
  not_mem_saSpan_of_exhibits_monomial hc h hq (kzSpan_le_saSpan q hz)

theorem le_ell_of_exhibits_monomial {c : ℂ} (hc : c ≠ 0) {w : ℕ}
    (h : Exhibits HGeometric z (Polynomial.C c * Polynomial.X ^ w)) : (w : ℕ∞) ≤ ell z := by
  have := natDegree_le_ell h
  rwa [Polynomial.natDegree_C_mul_X_pow _ _ hc] at this

/-- **Exact level from a monomial profile and a matching presentation.** -/
theorem ell_eq_of_exhibits_monomial {c : ℂ} (hc : c ≠ 0) {w : ℕ}
    (h : Exhibits HGeometric z (Polynomial.C c * Polynomial.X ^ w)) (hz : z ∈ saSpan w) :
    ell z = w :=
  le_antisymm (iInf₂_le w hz) (le_ell_of_exhibits_monomial hc h)

/-- Monomial profiles multiply. -/
theorem Exhibits.mul_monomial {z' : ℂ} {a b : ℕ}
    (h : Exhibits HGeometric z (Polynomial.C z * Polynomial.X ^ a))
    (h' : Exhibits HGeometric z' (Polynomial.C z' * Polynomial.X ^ b)) :
    Exhibits HGeometric (z * z') (Polynomial.C (z * z') * Polynomial.X ^ (a + b)) := by
  have := Exhibits.mul h h'
  convert this using 1
  rw [map_mul, pow_add]; ring

theorem exhibitsPi_monomial :
    Exhibits HGeometric (Real.pi : ℂ) (Polynomial.C (Real.pi : ℂ) * Polynomial.X ^ 1) := by
  rw [pow_one, mul_comm]; exact exhibitsPi

/-- **Check: `ℓ(π^j) = j`**, now as a corollary of `ell_eq_of_exhibits_monomial`. -/
theorem ell_pi_pow {j : ℕ} (hj : 1 ≤ j) : ell ((Real.pi : ℂ) ^ j) = j := by
  have hex : Exhibits HGeometric ((Real.pi : ℂ) ^ j)
      (Polynomial.C ((Real.pi : ℂ) ^ j) * Polynomial.X ^ j) := by
    have := exhibitsPow exhibitsPi_monomial j
    rwa [mul_pow, ← map_pow, ← pow_mul, one_mul] at this
  exact ell_eq_of_exhibits_monomial (pow_ne_zero _ (by exact_mod_cast Real.pi_ne_zero)) hex
    ((pi_pow_mem_saSpan_iff hj).mpr le_rfl)

end SemialgMoments

end
