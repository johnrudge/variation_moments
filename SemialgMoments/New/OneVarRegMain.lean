module

public import SemialgMoments.New.OneVarRegAlg

/-!
# Regular singularities, VI: `RegHyp` from the moderate growth of the arc integrals

`ArcDecompQ.regHyp_of_modGrowth_momGen`: for an `ArcDecompQ`, the hypothesis `RegHyp` of
`claimFor_of_arcDecompQ_hyps` (`New/OneVarClaim.lean`) holds at every admissible base point as
soon as each arc integral `momGen (φ k) (ρ k) (a k) (b k)` has moderate growth along continuation
(`ModGrowth`, `New/OneVarRegGrowth.lean`).  The rational part `R` and the acquired algebraic
terms are dealt with here (`modGrowth_rational`, `ArcDecomp.modGrowth_acqGerm`); what remains is
a statement about a single analytic arc.
-/

@[expose] public section
noncomputable section

open Filter Topology Metric Set unitInterval Polynomial Problem26

namespace SemialgMoments.OneVar

open Monodromy BranchClaim

/-- **A function holomorphic off `S` which is rational has moderate growth.** -/
theorem modGrowth_rational {S : Set ℂ} (hS : S.Finite) {t₀ : ℂ} {R : ℂ → ℂ}
    (hR : ∀ z, z ∉ S → AnalyticAt ℂ R z) {P Q : ℂ[X]} (hQ : Q ≠ 0)
    (hPQ : ∀ z, z ∉ S → R z * Q.eval z = P.eval z) :
    PathCont S t₀ ((R : ℂ → ℂ) : GermAt t₀) ∧ ModGrowth S t₀ ((R : ℂ → ℂ) : GermAt t₀) := by
  have hc : PathCont S t₀ ((R : ℂ → ℂ) : GermAt t₀) := fun b γ hγ =>
    ⟨_, PCont.of_analytic γ fun t => hR _ (hγ t)⟩
  have henv : Envelope S t₀ ((R : ℂ → ℂ) : GermAt t₀) fun z => ‖R z‖ := by
    intro b γ hγ f hf
    have h1 : PCont γ ((R : ℂ → ℂ) : GermAt t₀) ((R : ℂ → ℂ) : GermAt b) :=
      PCont.of_analytic γ fun t => hR _ (hγ t)
    have h2 : f b = R b := (Germ.coe_eq.1 (hf.unique h1)).self_of_nhds
    rw [h2]
  have hT : (Q.roots.toFinset : Set ℂ).Finite := Finset.finite_toSet _
  have hroot : ∀ z, Q.eval z = 0 → z ∈ (Q.roots.toFinset : Set ℂ) := fun z hz =>
    Finset.mem_coe.2 (Multiset.mem_toFinset.2 ((mem_roots hQ).2 hz))
  have hval : ∀ z, z ∉ S → Q.eval z ≠ 0 → ‖R z‖ = ‖P.eval z‖ * ‖Q.eval z‖⁻¹ := by
    intro z hz hq
    rw [← hPQ z hz, norm_mul, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.2 hq), mul_one]
  obtain ⟨-, hfin, hinf⟩ := (moder_eval P).mul (moder_inv_eval hQ)
  refine ⟨hc, modGrowth_of_envelope hS hc henv (fun s hs => ?_) ?_⟩
  · obtain ⟨N, C, ε, hε, h⟩ := hfin s
    obtain ⟨ε₁, hε₁, hball⟩ : ∃ ε₁ : ℝ, 0 < ε₁ ∧
        ∀ z ∈ (Q.roots.toFinset : Set ℂ), dist z s < ε₁ → z = s := by
      have hcl : IsClosed ((Q.roots.toFinset : Set ℂ) \ {s}) := (hT.subset sdiff_subset).isClosed
      obtain ⟨ε₁, hε₁, hb⟩ := Metric.mem_nhds_iff.1
        (hcl.isOpen_compl.mem_nhds (show s ∈ ((Q.roots.toFinset : Set ℂ) \ {s})ᶜ by simp))
      exact ⟨ε₁, hε₁, fun z hz hd => by_contra fun hne => hb (mem_ball.2 hd) ⟨hz, hne⟩⟩
    refine ⟨N, C, min ε ε₁, lt_min hε hε₁, fun z hz hd => ?_⟩
    have hzs : z ≠ s := fun e => hz (e ▸ hs)
    have hq : Q.eval z ≠ 0 := fun h0 =>
      hzs (hball z (hroot z h0) (lt_of_lt_of_le hd (min_le_right _ _)))
    show ‖R z‖ ≤ _
    rw [hval z hz hq]
    exact h z hzs (lt_of_lt_of_le hd (min_le_left _ _))
  · obtain ⟨N, C, R₀, h⟩ := hinf
    obtain ⟨R₁, hR₁⟩ := isBounded_iff_forall_norm_le.1 hT.isBounded
    refine ⟨N, C, max R₀ R₁, fun z hz hzR => ?_⟩
    have hq : Q.eval z ≠ 0 := fun h0 =>
      absurd (hR₁ z (hroot z h0)) (not_le.2 (lt_of_le_of_lt (le_max_right _ _) hzR))
    show ‖R z‖ ≤ _
    rw [hval z hz hq]
    exact h z (lt_of_le_of_lt (le_max_left _ _) hzR)

variable {M : ℕ → ℂ} {r : ℝ} {K : ℕ} {φ ρ : Fin K → ℂ → ℂ} {a b : Fin K → ℝ}
  {p : Fin K → ℂ[X][X]} {R : ℂ → ℂ} {S₀ : Set ℂ}

/-- Each arc integral continues along all paths avoiding the singular set. -/
theorem ArcDecomp.pathCont_momGen (D : ArcDecomp M r φ ρ a b p R S₀) {t₀ : ℂ} (ht₀ : ‖t₀‖ < r)
    (k : Fin K) :
    PathCont (ArcDecomp.singSet φ a b p S₀) t₀
      ((momGen (φ k) (ρ k) (a k) (b k) : ℂ → ℂ) : GermAt t₀) := by
  refine pathCont_of_cont fun γ => ?_
  have hne : ∀ t, γ.1 t ≠ 0 := fun t h => γ.2 t (Or.inl (Or.inl h))
  have hE : ∀ t, (γ.1 t)⁻¹ ∉ excSet (φ k) (a k) (b k) (p k) := fun t h =>
    γ.2 t (Or.inr (mem_iUnion.2 ⟨k, ⟨_, h, inv_inv _⟩⟩))
  have h0 : γ.1 0 = t₀ := γ.1.source
  have h1 : γ.1 1 = t₀ := γ.1.target
  have ht0 : t₀ ≠ 0 := h0 ▸ hne 0
  obtain ⟨F, hF, hF0, -⟩ := (D.arcData k).momGen_continuation γ.1.continuous hne hE
    (by rw [h0]; exact D.off_arc k t₀ ht₀ ht0) (by rw [h1]; exact D.off_arc k t₀ ht₀ ht0)
  rw [h0] at hF0
  exact ⟨_, F, hF, Germ.coe_eq.2 hF0, rfl⟩

/-- **`RegHyp` for an arc decomposition over `ℚ̄`, from the moderate growth of the arc
integrals.**  The hypotheses on `t₀`, `hreg`, `q` are those under which
`claimFor_of_arcDecompQ_hyps` asks for `RegHyp`. -/
theorem ArcDecompQ.regHyp_of_modGrowth_momGen (D : ArcDecompQ M r φ ρ a b p R S₀) {t₀ : ℝ}
    (ht₀ : 0 < t₀) (htr : t₀ < r)
    (hray : ∀ t : ℝ, 0 < t → t ≤ t₀ → (t : ℂ) ∉ ArcDecomp.singSet φ a b p S₀)
    (hreg : ∀ k, (t₀ : ℂ)⁻¹ ∈ Regular (p k)) (q : Sheet p → ℚ)
    (hmom : ∀ k, ModGrowth (ArcDecomp.singSet φ a b p S₀) (t₀ : ℂ)
      ((momGen (φ k) (ρ k) (a k) (b k) : ℂ → ℂ) : GermAt (t₀ : ℂ))) :
    RegHyp (ArcDecomp.singSet φ a b p S₀) M p hreg q := by
  have hnorm : ‖(t₀ : ℂ)‖ < r := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht₀]; exact htr
  have h0 := hray t₀ ht₀ le_rfl
  obtain ⟨P, Q, hQ, hPQ⟩ := D.rational
  have hS₀ : ∀ z, z ∉ ArcDecomp.singSet φ a b p S₀ → z ∉ S₀ := fun z hz h =>
    hz (Or.inl (Or.inr h))
  obtain ⟨cR, mR⟩ := modGrowth_rational (t₀ := (t₀ : ℂ)) D.decomp.singSet_finite
    (fun z hz => D.decomp.analytic_R z (hS₀ z hz)) hQ (fun z hz => hPQ z (hS₀ z hz))
  have hser : (seriesSum M : ℂ → ℂ) =ᶠ[𝓝 (t₀ : ℂ)]
      R + fun t => ∑ k, momGen (φ k) (ρ k) (a k) (b k) t := by
    have : ∀ᶠ t in 𝓝 (t₀ : ℂ), ‖t‖ < r := continuous_norm.continuousAt.eventually_lt
      continuousAt_const hnorm
    exact this.mono fun t ht => D.decomp.sum_eq t ht
  have hgerm : ((seriesSum M : ℂ → ℂ) : GermAt (t₀ : ℂ)) = ((R : ℂ → ℂ) : GermAt (t₀ : ℂ)) +
      ∑ k, ((momGen (φ k) (ρ k) (a k) (b k) : ℂ → ℂ) : GermAt (t₀ : ℂ)) := by
    rw [Germ.coe_eq.2 hser, Germ.coe_add]
    congr 1
    exact BranchClaim.germ_finsetSum _ _
  have hY : ModGrowth (ArcDecomp.singSet φ a b p S₀) (t₀ : ℂ)
      ((seriesSum M : ℂ → ℂ) : GermAt (t₀ : ℂ)) := by
    rw [hgerm]
    exact ModGrowth.add cR (PathCont.sum _ fun k _ => D.decomp.pathCont_momGen hnorm k) mR
      (ModGrowth.sum _ (fun k _ => D.decomp.pathCont_momGen hnorm k) fun k _ => hmom k)
  exact D.decomp.regHyp_of_modGrowth_series hnorm hray h0 hreg q hY

end SemialgMoments.OneVar

end
end

#print axioms SemialgMoments.OneVar.ArcDecompQ.regHyp_of_modGrowth_momGen
#print axioms SemialgMoments.OneVar.ArcDecomp.regHyp_of_modGrowth_series
#print axioms SemialgMoments.OneVar.rational_of_modGrowth
#print axioms SemialgMoments.OneVar.modGrowth_of_envelope
#print axioms SemialgMoments.OneVar.modGrowth_acq
#print axioms SemialgMoments.OneVar.exists_rational_of_growth
#print axioms SemialgMoments.OneVar.exists_extension_of_loopInvariant
