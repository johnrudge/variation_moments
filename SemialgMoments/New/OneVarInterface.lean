module

public import SemialgMoments.New.OneVarPieces

/-!
# One-variable pairs: the interface between milestones B1 and B3–B7

`ArcDecompQ` strengthens `ArcDecomp` by the two arithmetic facts that hold for pairs over
`ℝ_alg`: the curves `p_k` have coefficients in `ℚ̄`, and the single-valued part `R` is a rational
function (point masses and constant pieces).  Milestone B1 is to produce an `ArcDecompQ` for every
`SemialgPair` with all `N i ≤ 1`; milestones B3–B7 are to deduce `ClaimFor` from an `ArcDecompQ`
of a sequence of algebraic numbers, not all zero.
-/

@[expose] public section
noncomputable section

open Polynomial

namespace SemialgMoments.OneVar

/-- An arc decomposition with `ℚ̄` curves and rational single-valued part. -/
structure ArcDecompQ (M : ℕ → ℂ) (r : ℝ) {K : ℕ} (φ ρ : Fin K → ℂ → ℂ) (a b : Fin K → ℝ)
    (p : Fin K → ℂ[X][X]) (R : ℂ → ℂ) (S₀ : Set ℂ) : Prop where
  decomp : ArcDecomp M r φ ρ a b p R S₀
  qbar : ∀ k i j, ((p k).coeff i).coeff j ∈ Problem26.KZ.Qbar
  rational : ∃ P Q : ℂ[X], Q ≠ 0 ∧ ∀ t, t ∉ S₀ → R t * Q.eval t = P.eval t

end SemialgMoments.OneVar
