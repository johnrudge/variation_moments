module

public import SemialgMoments.Families.LiftProof
public import SemialgMoments.New.MassHypCor
public import SemialgMoments.New.ArithVarMain

/-!
# Theorem A's inclusion and Theorem C, unconditionally

With `LiftProof.varInclusion_all` (`𝒱_n ⊆ 2πi 𝓘_{n-1}`) and `MassHypCor.massHyp`, the
conditional statements of `New/ArithVarMain.lean` lose their hypotheses.
-/

@[expose] public section
noncomputable section

open Complex Filter Topology Set

namespace SemialgMoments.ArithVar

/-- **Theorem C**, unconditionally: `mdim(M) = max_{(a,d) ∈ E} (d + ℓ(A_{a,d}))`. -/
theorem thmC_uncond (E : Finset (ℚ × ℕ)) (A : ℚ × ℕ → ℂ) (hE : ∀ p ∈ E, 0 < p.1 ∧ 1 ≤ p.2)
    (hA : ∀ p ∈ E, A p ≠ 0) :
    mdim (fun m : ℕ => ∑ p ∈ E, A p / ((m : ℂ) + ((p.1 : ℚ) : ℂ)) ^ p.2) =
      E.sup (fun p => (p.2 : ℕ∞) + ell (A p)) :=
  thmC LiftProof.varInclusion_all massHyp E A hE hA

/-- **Theorem C, fixed dimension**, unconditionally. -/
theorem thmC_iff_uncond {n : ℕ} (E : Finset (ℚ × ℕ)) (A : ℚ × ℕ → ℂ)
    (hE : ∀ p ∈ E, 0 < p.1 ∧ 1 ≤ p.2) (hA : ∀ p ∈ E, A p ≠ 0) :
    HasPres n (fun m : ℕ => ∑ p ∈ E, A p / ((m : ℂ) + ((p.1 : ℚ) : ℂ)) ^ p.2) ↔
      ∀ p ∈ E, p.2 ≤ n ∧ A p ∈ saSpan (n - p.2) :=
  thmC_iff (LiftProof.varInclusion_all n) (fun q _ => massHyp q) E A hE hA

/-- **Coefficients of variations** (Theorem B, coefficient form), unconditionally. -/
theorem thmB_coeff_uncond {n : ℕ} {Δ : ℝ → ℂ} (hΔ : InV n Δ) {e : ℕ} {k₀ : ℤ} {J : ℕ}
    {c : ℤ → ℕ → ℂ} (h : PLExp' Δ e k₀ J c) (k : ℤ) (hk : k₀ ≤ k) (j : ℕ) (hj : j ≤ J) :
    FiltVar.piSA n j (c k j) :=
  thmB_coeff (LiftProof.varInclusion_all n) (fun q _ => massHyp q) hΔ h k hk j hj

end SemialgMoments.ArithVar
