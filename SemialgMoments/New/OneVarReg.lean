module

public import SemialgMoments.New.OneVarClaim
public import SemialgMoments.New.OneVarRegGrowth

/-!
# Regular singularities, III: `RegHyp` from moderate growth

`ArcDecomp.regHyp_of_modGrowth`: for an arc decomposition, `RegHyp` (the second analytic input
of `claimFor_of_arcDecompQ_hyps`, `New/OneVarClaim.lean`) follows from the *moderate growth*
(`ModGrowth`, `New/OneVarRegGrowth.lean`) of the moment series and of the acquired terms
`A_i(t) = t⁻¹ φ_i(t⁻¹)`.

Proof.  `Z = Y + 2πi Σ q_i A_i` continues along all paths avoiding the singular set and has
moderate growth (closure under sums).  If `D Z` is fixed by all loops it extends to a
single-valued holomorphic function on the complement of the singular set
(`exists_extension_of_loopInvariant`), which has polynomial growth at the points of the singular
set and at infinity (`D` has polynomial coefficients, and `ModGrowth` controls all derivatives;
a punctured disc is covered by two slit discs).  By Riemann and Liouville it is rational with
poles in the singular set (`exists_rational_of_growth`), and the segment `(0, t₀]` avoids the
singular set.
-/

@[expose] public section
noncomputable section

open Filter Topology unitInterval Polynomial Problem26

namespace SemialgMoments.OneVar

open Monodromy BranchClaim Submodule

variable {M : ℕ → ℂ} {r : ℝ} {K : ℕ} {φ ρ : Fin K → ℂ → ℂ} {a b : Fin K → ℝ}
  {p : Fin K → ℂ[X][X]} {R : ℂ → ℂ} {S₀ : Set ℂ}

/-- The series germ and the acquired terms continue along all paths avoiding the singular
set. -/
theorem ArcDecomp.pathCont (D : ArcDecomp M r φ ρ a b p R S₀) {t₀ : ℂ} (ht₀ : ‖t₀‖ < r)
    (hreg : ∀ k, t₀⁻¹ ∈ Regular (p k)) :
    PathCont (ArcDecomp.singSet φ a b p S₀) t₀ ((seriesSum M : ℂ → ℂ) : GermAt t₀) ∧
    ∀ i, PathCont (ArcDecomp.singSet φ a b p S₀) t₀ (acqGerm p hreg i) :=
  ⟨pathCont_of_cont fun γ => by
      obtain ⟨π, n, h, -⟩ := D.exists_perm ht₀ hreg γ
      exact ⟨_, h⟩,
    fun i => pathCont_of_cont fun γ => by
      obtain ⟨π, n, -, h⟩ := D.exists_perm ht₀ hreg γ
      exact ⟨_, h i⟩⟩

/-- **`RegHyp` from moderate growth** of the series and of the acquired terms. -/
theorem ArcDecomp.regHyp_of_modGrowth (D : ArcDecomp M r φ ρ a b p R S₀) {t₀ : ℝ}
    (ht₀ : ‖(t₀ : ℂ)‖ < r)
    (hray : ∀ t : ℝ, 0 < t → t ≤ t₀ → (t : ℂ) ∉ ArcDecomp.singSet φ a b p S₀)
    (h0 : (t₀ : ℂ) ∉ ArcDecomp.singSet φ a b p S₀)
    (hreg : ∀ k, (t₀ : ℂ)⁻¹ ∈ Regular (p k)) (q : Sheet p → ℚ)
    (hY : ModGrowth (ArcDecomp.singSet φ a b p S₀) (t₀ : ℂ)
      ((seriesSum M : ℂ → ℂ) : GermAt (t₀ : ℂ)))
    (hA : ∀ i, ModGrowth (ArcDecomp.singSet φ a b p S₀) (t₀ : ℂ) (acqGerm p hreg i)) :
    RegHyp (ArcDecomp.singSet φ a b p S₀) M p hreg q := by
  intro Dop _ hinv
  obtain ⟨cY, cA⟩ := D.pathCont ht₀ hreg
  have hZe := germ_avgFun M (acqFun p hreg) q (t₀ : ℂ)
  have cS : PathCont (ArcDecomp.singSet φ a b p S₀) (t₀ : ℂ)
      (∑ i, ((q i : ℚ) : ℂ) • ((acqFun p hreg i : ℂ → ℂ) : GermAt (t₀ : ℂ))) :=
    PathCont.sum _ fun i _ => (cA i).smul _
  have mS : ModGrowth (ArcDecomp.singSet φ a b p S₀) (t₀ : ℂ)
      (∑ i, ((q i : ℚ) : ℂ) • ((acqFun p hreg i : ℂ → ℂ) : GermAt (t₀ : ℂ))) :=
    ModGrowth.sum _ (fun i _ => (cA i).smul _) fun i _ => (hA i).smul _ (cA i)
  have cZ : PathCont (ArcDecomp.singSet φ a b p S₀) (t₀ : ℂ)
      ((avgFun M (acqFun p hreg) q : ℂ → ℂ) : GermAt (t₀ : ℂ)) := by
    rw [hZe]; exact cY.add (cS.smul _)
  have mZ : ModGrowth (ArcDecomp.singSet φ a b p S₀) (t₀ : ℂ)
      ((avgFun M (acqFun p hreg) q : ℂ → ℂ) : GermAt (t₀ : ℂ)) := by
    rw [hZe]; exact ModGrowth.add cY (cS.smul _) hY (mS.smul _ cS)
  obtain ⟨F, A, B, hFg, hB, hAB⟩ :=
    rational_of_modGrowth D.singSet_finite h0 Dop cZ mZ hinv
  refine ⟨A, B, fun t ht ht' hz => hray t ht ht' (hB _ hz), ?_⟩
  have hF : F =ᶠ[𝓝 (t₀ : ℂ)] Dop.app (avgFun M (acqFun p hreg) q) := Germ.coe_eq.1 hFg
  have hS : ∀ᶠ z in 𝓝 (t₀ : ℂ), z ∉ ArcDecomp.singSet φ a b p S₀ :=
    D.singSet_finite.isClosed.isOpen_compl.mem_nhds h0
  filter_upwards [hF, hS] with z e hz
  rw [← e]
  exact hAB z hz

end SemialgMoments.OneVar

end
end
