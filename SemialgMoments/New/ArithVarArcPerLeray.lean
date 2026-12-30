module

public import SemialgMoments.New.ArithVarArcPerParab
public import SemialgMoments.New.ArithVarLerayFinal

/-!
# Consequences of single arc–period decompositions

* `leray2Concl_of_arcPerDecomp`: the continuation analysis of `ArithVarLeray*` applies to one
  sequence: if `M` has an arc–period decomposition, every branch difference `Δ` of `M`
  (`VarOf M Δ`) satisfies the conclusion of `Leray2`, hence `Δ ∈ 2πi ℐ_1`.
* Unconditional instances: `inTwoPiI_two_parab` (the non-planar complex observable `x² + i y` on
  `[0,1]²`, outside the polytope class), `inTwoPiI_two_square` (`x + i y`), and
  `leray2Concl_of_le_one` (pairs in `≤ 1` variables, a second proof of a known case).
-/

@[expose] public section
noncomputable section

open Filter Topology Set Polynomial Problem26

namespace SemialgMoments.ArithVar.ArcPer

open SemialgMoments.OneVar SemialgMoments.ArithVar.Leray SemialgMoments.ArithVar.Two

/-- **`Leray2` for one sequence with an arc–period decomposition.** -/
theorem leray2Concl_of_arcPerDecomp {M : ℕ → ℂ}
    (H : ∃ (𝒟 : PerDatum) (r : ℝ) (K : ℕ) (φ ρ : Fin K → ℂ → ℂ) (a b : Fin K → ℝ) (R : ℂ → ℂ)
      (S₀ : Set ℂ), ArcPerDecomp M 𝒟 r φ ρ a b R S₀)
    {Δ : ℝ → ℂ} (hV : VarOf M Δ) : Two.Leray2Concl Δ := by
  obtain ⟨𝒟, r, K, φ, ρ, a, b, R, S₀, DQ⟩ := H
  have hA := germSystem_perSys DQ.good
  obtain ⟨D, ε, hε, hDa, hsys, hΔ⟩ := perSys_ray_of_decomp DQ hA hV
  exact leray2Concl_of_perSys_ray DQ.good hε hDa hsys hΔ

/-- **`𝒱 ⊆ 2πi ℐ_1` for the pair `(x² + i y, 1_{[0,1]²})`** (unconditional). -/
theorem inTwoPiI_two_parab {Δ : ℝ → ℂ} (hV : VarOf parabPair.moment Δ) : InTwoPiI 2 Δ := by
  obtain ⟨𝒟, h⟩ := arcPerDecomp_parab
  exact (leray2Concl_of_arcPerDecomp ⟨𝒟, _, _, _, _, _, _, _, _, h⟩ hV).inTwoPiI

/-- The same for `(x + i y, 1_{[0,1]²})`. -/
theorem inTwoPiI_two_square {Δ : ℝ → ℂ} (hV : VarOf squarePair.moment Δ) : InTwoPiI 2 Δ :=
  (leray2Concl_of_arcPerDecomp arcPerDecomp_square hV).inTwoPiI

/-- `Leray2Concl` for branch differences of pairs in `≤ 1` variables, via the arc–period route. -/
theorem leray2Concl_of_le_one (P : SemialgPair) (h : ∀ i, P.N i ≤ 1) {Δ : ℝ → ℂ}
    (hV : VarOf P.moment Δ) : Two.Leray2Concl Δ :=
  leray2Concl_of_arcPerDecomp (arcPerDecomp_of_le_one P h) hV

end SemialgMoments.ArithVar.ArcPer
