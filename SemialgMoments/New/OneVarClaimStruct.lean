module

public import SemialgMoments.New.OneVarInterface
public import SemialgMoments.New.OneVarClaimAbs
public import SemialgMoments.New.PolyOneVarCurve

/-!
# One-variable pairs: the branch structure of an arc decomposition at a base point

Let `D : ArcDecomp M r φ ρ a b p R S₀`, and let `t₀` be a point of the disc off the singular set.
Then `1/t₀` is a regular point of every curve `p k`, and the *acquired terms* are the germs at
`t₀` of

  `acqFun p hreg ⟨k, j⟩ t = t⁻¹ · φ_{k,j}(t⁻¹)`,

`φ_{k,j}` the local branches of `p k` at `1/t₀`; they are indexed by the finite type `Sheet p`.

* `ArcDecomp.exists_perm`: along every loop `γ` avoiding the singular set there are a permutation
  `π` of the sheets and integers `n_i` such that the series germ `Y` continues to
  `Y + 2πi Σ_i n_i A_i` and every acquired term `A_i` continues to `A_{π i}`.
* `ArcDecomp.diffSpace_le`, `ArcDecomp.finite_branchSpace`: `W ⊆ span {A_i}`, and the branch
  space is finite-dimensional.
-/

@[expose] public section
noncomputable section

open Filter Topology unitInterval Polynomial

namespace SemialgMoments.OneVar

open Monodromy BranchClaim Submodule

variable {M : ℕ → ℂ} {r : ℝ} {K : ℕ} {φ ρ : Fin K → ℂ → ℂ} {a b : Fin K → ℝ}
  {p : Fin K → ℂ[X][X]} {R : ℂ → ℂ} {S₀ : Set ℂ} {t₀ : ℂ}

theorem ne_zero_of_notMem_singSet (h0 : t₀ ∉ ArcDecomp.singSet φ a b p S₀) : t₀ ≠ 0 :=
  fun h => h0 (Or.inl (Or.inl h))

theorem regular_of_notMem_singSet (h0 : t₀ ∉ ArcDecomp.singSet φ a b p S₀) (k : Fin K) :
    t₀⁻¹ ∈ Regular (p k) := by
  by_contra h
  exact h0 (Or.inr (Set.mem_iUnion.2 ⟨k, ⟨t₀⁻¹, Or.inr h, inv_inv _⟩⟩))

/-- The sheets of the curves `p k`. -/
abbrev Sheet (p : Fin K → ℂ[X][X]) : Type := Σ k : Fin K, Fin (p k).natDegree

/-- The acquired term of the sheet `i`: `t ↦ t⁻¹ φ_i(t⁻¹)`. -/
def acqFun (p : Fin K → ℂ[X][X]) (hreg : ∀ k, t₀⁻¹ ∈ Regular (p k)) (i : Sheet p) : ℂ → ℂ :=
  fun t => t⁻¹ * (localBranches (hreg i.1)).φ i.2 t⁻¹

/-- The germ at `t₀` of the acquired term. -/
def acqGerm (p : Fin K → ℂ[X][X]) (hreg : ∀ k, t₀⁻¹ ∈ Regular (p k)) (i : Sheet p) : GermAt t₀ :=
  ((acqFun p hreg i : ℂ → ℂ) : GermAt t₀)

theorem analyticAt_acqFun (ht0 : t₀ ≠ 0) (hreg : ∀ k, t₀⁻¹ ∈ Regular (p k)) (i : Sheet p) :
    AnalyticAt ℂ (acqFun p hreg i) t₀ :=
  (analyticAt_inv ht0).mul (AnalyticAt.comp (g := (localBranches (hreg i.1)).φ i.2) (f := Inv.inv)
    ((localBranches (hreg i.1)).analytic i.2 _ (localBranches (hreg i.1)).center_mem)
    (analyticAt_inv ht0))

namespace ArcDecomp

variable (D : ArcDecomp M r φ ρ a b p R S₀)
include D

/-- **The branch structure.**  Along a loop avoiding the singular set the series acquires `2πi`
times an integer combination of the acquired terms, and the acquired terms are permuted. -/
theorem exists_perm (ht₀ : ‖t₀‖ < r) (hreg : ∀ k, t₀⁻¹ ∈ Regular (p k))
    (γ : Loop (singSet φ a b p S₀) t₀) :
    ∃ (π : Equiv.Perm (Sheet p)) (n : Sheet p → ℤ),
      Cont γ.1 ((seriesSum M : ℂ → ℂ) : GermAt t₀)
        (((seriesSum M : ℂ → ℂ) : GermAt t₀) + twoPiI • ∑ i, (n i : ℂ) • acqGerm p hreg i) ∧
      ∀ i, Cont γ.1 (acqGerm p hreg i) (acqGerm p hreg (π i)) := by
  have hne : ∀ s, γ.1 s ≠ 0 := fun s h => γ.2 s (Or.inl (Or.inl h))
  have ht0 : t₀ ≠ 0 := γ.1.source ▸ hne 0
  have hinv : Tendsto (fun t : ℂ => t⁻¹) (𝓝 t₀) (𝓝 t₀⁻¹) := (continuousAt_inv₀ ht0).tendsto
  -- the acquired terms of the series
  obtain ⟨g, hg, hc⟩ := D.cont ht₀ γ
  have hn : ∀ k, ∃ nk : Fin (p k).natDegree → ℤ, g k =ᶠ[𝓝 t₀⁻¹] fun z =>
      twoPiI * ∑ j, (nk j : ℂ) * (localBranches (hreg k)).φ j z := fun k =>
    (hg k).exists_eq_sum (localBranches (hreg k)) (localBranches (hreg k)).center_mem
  choose nn hnn using hn
  let n : Sheet p → ℤ := fun i => nn i.1 i.2
  have hev : (fun t => seriesSum M t + ∑ k, t⁻¹ * g k t⁻¹) =ᶠ[𝓝 t₀]
      fun t => seriesSum M t + twoPiI * ∑ i, (n i : ℂ) * acqFun p hreg i t := by
    have h1 : ∀ᶠ t in 𝓝 t₀, ∀ k, g k t⁻¹ =
        twoPiI * ∑ j, (nn k j : ℂ) * (localBranches (hreg k)).φ j t⁻¹ :=
      eventually_all.2 fun k => hinv.eventually (hnn k)
    filter_upwards [h1] with t ht
    congr 1
    rw [Fintype.sum_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ht k, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [acqFun, n]
    ring
  have hgerm : ((fun t => seriesSum M t + ∑ k, t⁻¹ * g k t⁻¹ : ℂ → ℂ) : GermAt t₀) =
      ((seriesSum M : ℂ → ℂ) : GermAt t₀) + twoPiI • ∑ i, (n i : ℂ) • acqGerm p hreg i := by
    rw [Germ.coe_eq.2 hev]
    have e1 : (fun t => seriesSum M t + twoPiI * ∑ i, (n i : ℂ) * acqFun p hreg i t) =
        seriesSum M + twoPiI • fun t => ∑ i, ((n i : ℂ) • acqFun p hreg i) t := by
      funext t
      simp [smul_eq_mul]
    rw [e1, Germ.coe_add, Germ.coe_smul, BranchClaim.germ_finsetSum]
    congr 2
  -- the permutation of the sheets
  have hperm : ∀ k, ∃ πk : Equiv.Perm (Fin (p k).natDegree), ∀ j,
      Cont γ.1 (acqGerm p hreg ⟨k, j⟩) (acqGerm p hreg ⟨k, πk j⟩) := by
    intro k
    let γk : Path t₀⁻¹ t₀⁻¹ :=
      { toFun := fun s => (γ.1 s)⁻¹
        continuous_toFun := γ.1.continuous.inv₀ hne
        source' := by simp
        target' := by simp }
    have hregk : ∀ s, γk s ∈ Regular (p k) := by
      intro s
      by_contra h
      exact γ.2 s (Or.inr (Set.mem_iUnion.2 ⟨k, ⟨(γ.1 s)⁻¹, Or.inr h, inv_inv _⟩⟩))
    obtain ⟨πk, hπk⟩ := BranchClaim.exists_perm_continuation (hreg k) γk hregk
    refine ⟨πk, fun j => ?_⟩
    obtain ⟨F, hF, hF0, hF1, -⟩ := hπk j
    have hF' : IsContinuation (fun s => (γ.1 s)⁻¹) F := hF
    refine ⟨fun s z => z⁻¹ * F s z⁻¹, isContinuation_inv hne hF', Germ.coe_eq.2 ?_,
      Germ.coe_eq.2 ?_⟩
    · exact (hinv.eventually hF0).mono fun z hz => by simp only [acqFun]; rw [hz]
    · exact (hinv.eventually hF1).mono fun z hz => by simp only [acqFun]; rw [hz]
  choose πk hπk using hperm
  refine ⟨Equiv.sigmaCongrRight πk, n, hgerm ▸ hc, fun i => ?_⟩
  obtain ⟨k, j⟩ := i
  exact hπk k j

/-- The branch differences lie in the span of the acquired terms. -/
theorem diffSpace_le (ht₀ : ‖t₀‖ < r) (hreg : ∀ k, t₀⁻¹ ∈ Regular (p k)) :
    diffSpace (singSet φ a b p S₀) t₀ ((seriesSum M : ℂ → ℂ) : GermAt t₀) ≤
      span ℂ (Set.range (acqGerm p hreg)) := by
  rw [diffSpace, span_le]
  rintro _ ⟨b, ⟨γ, hγ⟩, rfl⟩
  obtain ⟨π, n, hY, -⟩ := D.exists_perm ht₀ hreg γ
  rw [hγ.unique hY, add_sub_cancel_left]
  exact smul_mem _ _ (sum_mem fun i _ => smul_mem _ _ (subset_span ⟨i, rfl⟩))

/-- The branch space of the series is finite-dimensional. -/
theorem finite_branchSpace (ht₀ : ‖t₀‖ < r) (hreg : ∀ k, t₀⁻¹ ∈ Regular (p k)) :
    Module.Finite ℂ
      (branchSpace (singSet φ a b p S₀) t₀ ((seriesSum M : ℂ → ℂ) : GermAt t₀)) := by
  have hle : branchSpace (singSet φ a b p S₀) t₀ ((seriesSum M : ℂ → ℂ) : GermAt t₀) ≤
      span ℂ (insert ((seriesSum M : ℂ → ℂ) : GermAt t₀) (Set.range (acqGerm p hreg))) := by
    rw [branchSpace, span_le]
    rintro b ⟨γ, hγ⟩
    obtain ⟨π, n, hY, -⟩ := D.exists_perm ht₀ hreg γ
    rw [hγ.unique hY]
    exact add_mem (subset_span (Set.mem_insert _ _)) (smul_mem _ _ (sum_mem fun i _ =>
      smul_mem _ _ (subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩))))
  have : FiniteDimensional ℂ (span ℂ (insert ((seriesSum M : ℂ → ℂ) : GermAt t₀)
      (Set.range (acqGerm p hreg)))) :=
    FiniteDimensional.span_of_finite ℂ ((Set.finite_range _).insert _)
  exact Submodule.finiteDimensional_of_le hle

end ArcDecomp

end SemialgMoments.OneVar

end
end

#print axioms SemialgMoments.OneVar.ArcDecomp.exists_perm
#print axioms SemialgMoments.OneVar.ArcDecomp.finite_branchSpace
