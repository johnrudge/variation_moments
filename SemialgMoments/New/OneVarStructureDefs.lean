module

public import SemialgMoments.New.OneVarInterface
public import SemialgMoments.Bridge

/-!
# One-variable structure theorem (milestone B1): shared definitions

* `CxAn h x`: the function `h : ℝ → ℂ` has a holomorphic extension near the real point `x`.
* `QPoly2 P`: the bivariate polynomial `P ∈ ℂ[x][y]` has coefficients in `ℚ̄`.
* `AlgRel h`: `P(x, h x) = 0` for all real `x`, for some nonzero `P` with `ℚ̄` coefficients
  (inner variable `x`, outer variable `y`, as for `Monodromy.spec`).
-/

@[expose] public section
noncomputable section

open Polynomial Filter Topology

namespace SemialgMoments.OneVar

open Monodromy

/-- `h : ℝ → ℂ` has a holomorphic extension near the real point `x`. -/
def CxAn (h : ℝ → ℂ) (x : ℝ) : Prop :=
  ∃ H : ℂ → ℂ, AnalyticAt ℂ H (x : ℂ) ∧ ∀ᶠ y : ℝ in 𝓝 x, H (y : ℂ) = h y

/-- A bivariate polynomial with coefficients in `ℚ̄`. -/
def QPoly2 (P : ℂ[X][X]) : Prop := ∀ i j, (P.coeff i).coeff j ∈ Problem26.KZ.Qbar

/-- `h` satisfies a nontrivial polynomial relation `P(x, h x) = 0` over `ℚ̄`, for all real `x`. -/
def AlgRel (h : ℝ → ℂ) : Prop :=
  ∃ P : ℂ[X][X], P ≠ 0 ∧ QPoly2 P ∧ ∀ x : ℝ, (spec P (x : ℂ)).eval (h x) = 0

end SemialgMoments.OneVar
