module

public import SemialgMoments.New.OneVarGrowthMain
public import SemialgMoments.New.OneVarAlgWronsk
public import SemialgMoments.New.OneVarStructure

/-!
# The branch space claim for one-variable semialgebraic pairs

`branchSpaceClaim_oneVar`: for a semialgebraic pair `P` with all `N i ≤ 1` whose moments are
algebraic numbers, not all zero, `BranchClaim.ClaimFor P.moment` holds — unconditionally.

Assembly of
* `OneVar.exists_arcDecompQ` (the arc decomposition, `New/OneVarStructure.lean`),
* `OneVar.claimFor_of_arcDecompQ_reg` (the claim from `RegHyp`, `New/OneVarAlgWronsk.lean`),
* `OneVar.ArcDecompQ.regHyp_of_modGrowth_momGen` (`RegHyp` from the moderate growth of the arc
  integrals, `New/OneVarRegMain.lean`),
* `OneVar.ArcData.modGrowth_momGen` (moderate growth of the arc integrals,
  `New/OneVarGrowthMain.lean`).
-/

@[expose] public section
noncomputable section

open Polynomial

namespace SemialgMoments.OneVar

open Monodromy BranchClaim

/-- **`RegHyp` for an arc decomposition over `ℚ̄`, unconditionally.** -/
theorem ArcDecompQ.regHyp {M : ℕ → ℂ} {r : ℝ} {K : ℕ} {φ ρ : Fin K → ℂ → ℂ} {a b : Fin K → ℝ}
    {p : Fin K → ℂ[X][X]} {R : ℂ → ℂ} {S₀ : Set ℂ} (D : ArcDecompQ M r φ ρ a b p R S₀) {t₀ : ℝ}
    (ht₀ : 0 < t₀) (htr : t₀ < r)
    (hray : ∀ t : ℝ, 0 < t → t ≤ t₀ → (t : ℂ) ∉ ArcDecomp.singSet φ a b p S₀)
    (hreg : ∀ k, (t₀ : ℂ)⁻¹ ∈ Regular (p k)) (q : Sheet p → ℚ) :
    RegHyp (ArcDecomp.singSet φ a b p S₀) M p hreg q := by
  have h0 := hray t₀ ht₀ le_rfl
  have hnorm : ‖(t₀ : ℂ)‖ < r := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht₀]; exact htr
  refine D.regHyp_of_modGrowth_momGen ht₀ htr hray hreg q fun k => ?_
  exact (D.decomp.arcData k).modGrowth_momGen (D.decomp.reg k) (D.decomp.crit k)
    D.decomp.singSet_finite (Or.inl (Or.inl rfl))
    (fun z hz => Or.inr (Set.mem_iUnion.2 ⟨k, hz⟩)) h0
    (D.decomp.off_arc k _ hnorm (ne_zero_of_notMem_singSet h0))

/-- **The branch space claim for an arc decomposition over `ℚ̄`, unconditionally.** -/
theorem claimFor_of_arcDecompQ {M : ℕ → ℂ} {r : ℝ} {K : ℕ} {φ ρ : Fin K → ℂ → ℂ}
    {a b : Fin K → ℝ} {p : Fin K → ℂ[X][X]} {R : ℂ → ℂ} {S₀ : Set ℂ}
    (D : ArcDecompQ M r φ ρ a b p R S₀) (hM : ∀ m, M m ∈ Problem26.KZ.Qbar)
    (hne : ∃ m, M m ≠ 0) : ClaimFor M :=
  claimFor_of_arcDecompQ_reg D hM hne fun _ h1 h2 h3 hreg q => D.regHyp h1 h2 h3 hreg q

end SemialgMoments.OneVar

namespace SemialgMoments

/-- **The branch space claim for one-variable semialgebraic pairs.** -/
theorem branchSpaceClaim_oneVar : ∀ P : SemialgPair, (∀ i, P.N i ≤ 1) →
    (∀ m, P.moment m ∈ Problem26.KZ.Qbar) → (∃ m, P.moment m ≠ 0) →
    BranchClaim.ClaimFor P.moment := by
  intro P hN hM hne
  obtain ⟨r, K, φ, ρ, a, b, p, R, S₀, D⟩ := OneVar.exists_arcDecompQ P hN
  exact OneVar.claimFor_of_arcDecompQ D hM hne

end SemialgMoments

end
end

#print axioms SemialgMoments.branchSpaceClaim_oneVar
#print axioms SemialgMoments.OneVar.ArcDecompQ.regHyp
