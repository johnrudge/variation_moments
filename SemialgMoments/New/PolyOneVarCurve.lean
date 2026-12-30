module

public import SemialgMoments.New.PolyOneVarAbs
public import SemialgMoments.Monodromy.Continuation

/-!
# Sums over the fibre of an algebraic curve, and their continuation

For `p : ℂ[X][X]` (a polynomial `p(t, ξ)`; `Monodromy.spec p t = p(t, ·)`):

* `exists_perm_continuation` — along a loop in the regular locus the local root functions
  `φ_j` at the base point are continued into each other, through a permutation of the sheets.
* `fibreSum p F t = Σ_{ξ : p(t, ξ) = 0} F ξ`, `fibreSum_eventuallyEq`, `analyticAt_fibreSum` —
  the trace of a function along the fibre is holomorphic at regular points.
* `cont_fibre_log` — the trace of a function of logarithmic type `R + q L` (`L` a logarithm of
  a non-vanishing `U`) continues along every loop to itself plus
  `2πi Σ_j m_j q(φ_j)`: the acquired terms are the values of `q` on the sheets.
-/

@[expose] public section
noncomputable section

open Filter Topology unitInterval Polynomial

namespace SemialgMoments

namespace BranchClaim

open Monodromy Submodule BranchSpace

variable {p : ℂ[X][X]}

/-- **Continuation of the sheets along a loop.**  Along a loop in the regular locus each local
root function at the base point continues to another one, and this defines a permutation of the
sheets. -/
theorem exists_perm_continuation {t₀ : ℂ} (ht₀ : t₀ ∈ Regular p) (γ : Path t₀ t₀)
    (hreg : ∀ s, γ s ∈ Regular p) :
    ∃ π : Equiv.Perm (Fin p.natDegree), ∀ j, ∃ F : I → ℂ → ℂ, IsContinuation γ F ∧
      F 0 =ᶠ[𝓝 t₀] (localBranches ht₀).φ j ∧ F 1 =ᶠ[𝓝 t₀] (localBranches ht₀).φ (π j) ∧
      ∀ s, ∀ᶠ z in 𝓝 (γ s), (spec p z).eval (F s z) = 0 := by
  set B := localBranches ht₀ with hB
  let γR : C(I, Regular p) := ⟨fun s => ⟨γ s, hreg s⟩, by fun_prop⟩
  have step : ∀ j, ∃ j' : Fin p.natDegree, ∃ F : I → ℂ → ℂ, IsContinuation γ F ∧
      F 0 =ᶠ[𝓝 t₀] B.φ j ∧ F 1 =ᶠ[𝓝 t₀] B.φ j' ∧
      ∀ s, ∀ᶠ z in 𝓝 (γ s), (spec p z).eval (F s z) = 0 := by
    intro j
    let e : Curve p := ⟨(t₀, B.φ j t₀), ht₀, B.root t₀ B.center_mem j⟩
    have h : γR 0 = e.proj := Subtype.ext γ.source
    have hz : ∀ s, (liftPath γR e h s).z = γ s := fun s => liftPath_z γR e h s
    have hcont : IsContinuation γ (fun s => (liftPath γR e h s).branch) := by
      have := isContinuation_branch (liftPath γR e h).continuous
      have e2 : (fun s => (liftPath γR e h s).z) = γ := funext hz
      rwa [e2] at this
    have hstart : e.branch =ᶠ[𝓝 t₀] B.φ j :=
      Curve.branch_eventuallyEq_of_mem_sheet B (e := e) ⟨B.center_mem, rfl⟩
    set e' := liftPath γR e h 1 with he'
    have hz' : e'.z = t₀ := (hz 1).trans γ.target
    obtain ⟨j', hj'⟩ := B.exists_eq (z := e'.z) (by rw [hz']; exact B.center_mem) e'.root
    have hend : e'.branch =ᶠ[𝓝 e'.z] B.φ j' :=
      Curve.branch_eventuallyEq_of_mem_sheet B (e := e') ⟨by rw [hz']; exact B.center_mem, hj'⟩
    rw [hz'] at hend
    refine ⟨j', _, hcont, ?_, hend, fun s => ?_⟩
    · simpa using hstart
    · have := (liftPath γR e h s).branch_root
      rwa [hz] at this
  choose π F hF hF0 hF1 hroot using step
  have hinj : Function.Injective π := by
    intro j₁ j₂ h
    have h1 : F j₁ 1 =ᶠ[𝓝 (γ 1)] F j₂ 1 := by
      rw [γ.target]
      exact (hF1 j₁).trans (h ▸ (hF1 j₂).symm)
    have h0 := (hF j₁).eventuallyEq γ.continuous (hF j₂) (t₀ := 1) h1 0
    rw [γ.source] at h0
    have h2 : B.φ j₁ t₀ = B.φ j₂ t₀ :=
      ((hF0 j₁).symm.trans (h0.trans (hF0 j₂))).self_of_nhds
    exact B.inj t₀ B.center_mem h2
  refine ⟨Equiv.ofBijective π (Finite.injective_iff_bijective.1 hinj), fun j => ?_⟩
  exact ⟨F j, hF j, hF0 j, hF1 j, hroot j⟩

variable (p) in
/-- The sum of `F` over the roots of `p(t, ·)`. -/
def fibreSum (F : ℂ → ℂ) (t : ℂ) : ℂ := ∑ ξ ∈ (spec p t).roots.toFinset, F ξ

theorem fibreSum_eventuallyEq {t₀ : ℂ} (ht₀ : t₀ ∈ Regular p) (F : ℂ → ℂ) :
    fibreSum p F =ᶠ[𝓝 t₀] fun z => ∑ j, F ((localBranches ht₀).φ j z) := by
  set B := localBranches ht₀
  filter_upwards [Metric.ball_mem_nhds t₀ B.pos] with z hz
  rw [fibreSum, (B.roots_toFinset hz).1, Finset.sum_image fun i _ j _ h => B.inj z hz h]

/-- The trace of a function along the fibre is holomorphic at a regular point. -/
theorem analyticAt_fibreSum {t₀ : ℂ} (ht₀ : t₀ ∈ Regular p) {F : ℂ → ℂ}
    (hF : ∀ ξ, (spec p t₀).eval ξ = 0 → AnalyticAt ℂ F ξ) : AnalyticAt ℂ (fibreSum p F) t₀ := by
  set B := localBranches ht₀
  refine (Finset.analyticAt_fun_sum _ fun j _ => ?_).congr (fibreSum_eventuallyEq ht₀ F).symm
  exact (hF _ (B.root t₀ B.center_mem j)).comp (B.analytic j t₀ B.center_mem)

/-- **Continuation of the trace of a function of logarithmic type.** -/
theorem cont_fibre_log {S : Set ℂ} (hS : ∀ t, t ∉ S → t ∈ Regular p) {t₀ : ℂ}
    (ht₀ : t₀ ∈ Regular p) (good : Set ℂ)
    (hgood : ∀ t ξ, t ∉ S → (spec p t).eval ξ = 0 → ξ ∈ good) {R q U L : ℂ → ℂ}
    (R_an : ∀ ξ ∈ good, AnalyticAt ℂ R ξ) (q_an : ∀ ξ ∈ good, AnalyticAt ℂ q ξ)
    (U_an : ∀ ξ ∈ good, AnalyticAt ℂ U ξ) (U_ne : ∀ ξ ∈ good, U ξ ≠ 0)
    (L_an : ∀ j, AnalyticAt ℂ L ((localBranches ht₀).φ j t₀))
    (exp_L : ∀ j, ∀ᶠ ξ in 𝓝 ((localBranches ht₀).φ j t₀), Complex.exp (L ξ) = U ξ)
    (γ : Loop S t₀) :
    ∃ m : Fin p.natDegree → ℤ, Cont γ.1
      (∑ j, ((fun z => R ((localBranches ht₀).φ j z) + q ((localBranches ht₀).φ j z) *
        L ((localBranches ht₀).φ j z) : ℂ → ℂ) : GermAt t₀))
      (∑ j, ((fun z => R ((localBranches ht₀).φ j z) + q ((localBranches ht₀).φ j z) *
        L ((localBranches ht₀).φ j z) : ℂ → ℂ) : GermAt t₀) +
        ∑ j, (2 * Real.pi * Complex.I * m j) •
          ((fun z => q ((localBranches ht₀).φ j z) : ℂ → ℂ) : GermAt t₀)) := by
  set B := localBranches ht₀ with hB
  obtain ⟨π, hπ⟩ := exists_perm_continuation ht₀ γ.1 fun s => hS _ (γ.2 s)
  have step : ∀ j, ∃ m : ℤ, Cont γ.1
      ((fun z => R (B.φ j z) + q (B.φ j z) * L (B.φ j z) : ℂ → ℂ) : GermAt t₀)
      (((fun z => R (B.φ (π j) z) + q (B.φ (π j) z) * L (B.φ (π j) z) : ℂ → ℂ) : GermAt t₀) +
        (2 * Real.pi * Complex.I * m) • ((fun z => q (B.φ (π j) z) : ℂ → ℂ) : GermAt t₀)) := by
    intro j
    obtain ⟨F, hF, hF0, hF1, hroot⟩ := hπ j
    obtain ⟨g, hg⟩ : ∃ g : I → ℂ, g = fun s => F s (γ.1 s) := ⟨_, rfl⟩
    have hgc : Continuous g := by rw [hg]; exact hF.continuous_diag γ.1.continuous
    have hgg : ∀ s, g s ∈ good := fun s => by
      rw [hg]; exact hgood _ _ (γ.2 s) (hroot s).self_of_nhds
    have hg0 : g 0 = B.φ j t₀ := by
      rw [hg]; simp only [γ.1.source]; exact hF0.self_of_nhds
    have hg1 : g 1 = B.φ (π j) t₀ := by
      rw [hg]; simp only [γ.1.target]; exact hF1.self_of_nhds
    have hL0 : AnalyticAt ℂ L (g 0) := by rw [hg0]; exact L_an j
    have hL1 : AnalyticAt ℂ L (g 1) := by rw [hg1]; exact L_an (π j)
    have hE0 : ∀ᶠ ξ in 𝓝 (g 0), Complex.exp (L ξ) = U ξ := by rw [hg0]; exact exp_L j
    have hE1 : ∀ᶠ ξ in 𝓝 (g 1), Complex.exp (L ξ) = U ξ := by rw [hg1]; exact exp_L (π j)
    obtain ⟨c, hc, hc0, hexp⟩ := exists_exp_lift (γ := g) (u := U) hgc
      (fun s => U_an _ (hgg s)) (fun s => U_ne _ (hgg s)) hE0.self_of_nhds
    obtain ⟨h1, h2, -⟩ := cont_log_of_lift (γ := g) (u := U) (L := L) (c := c) hgc
      (fun s => U_an _ (hgg s)) (fun s => U_ne _ (hgg s)) hL0 hE0 hc hexp hc0
    obtain ⟨m, hm⟩ : ∃ m : ℤ, logLift U g c 1 =ᶠ[𝓝 (g 1)]
        fun s => L s + 2 * Real.pi * Complex.I * m :=
      eventuallyEq_add_int_of_exp_eq
        (analyticAt_logLift (U_an _ (hgg 1)) (U_ne _ (hgg 1))).continuousAt hL1.continuousAt (by
          filter_upwards [exp_logLift (c := c) (U_an _ (hgg 1)) (U_ne _ (hgg 1)) (hexp 1), hE1]
            with s h1 h2
          rw [h1, h2])
    have hH : IsContinuation g (fun s ξ => R ξ + q ξ * logLift U g c s ξ) :=
      ⟨fun s => (R_an _ (hgg s)).add ((q_an _ (hgg s)).mul (h1.analyticAt s)), fun s => by
        filter_upwards [h1.locally_eq s] with s' hs'
        filter_upwards [hs'] with z hz
        simp only [hz]⟩
    have hpb : IsContinuation γ.1
        (fun s z => (fun s ξ => R ξ + q ξ * logLift U g c s ξ) s (F s z)) :=
      hF.pullback (by rw [← hg]; exact hH)
    refine ⟨m, _, hpb, Germ.coe_eq.2 ?_, Germ.coe_eq.2 ?_⟩
    · have hc0' : ContinuousAt (F 0) (γ.1 0) := (hF.analyticAt 0).continuousAt
      have hgF : g 0 = F 0 (γ.1 0) := by rw [hg]
      rw [hgF] at h2
      have A' := hc0'.eventually h2
      rw [γ.1.source] at A'
      filter_upwards [A', hF0] with z hz1 hz2
      rw [hz1, hz2]
    · have hc1' : ContinuousAt (F 1) (γ.1 1) := (hF.analyticAt 1).continuousAt
      have hgF : g 1 = F 1 (γ.1 1) := by rw [hg]
      rw [hgF] at hm
      have A' := hc1'.eventually hm
      rw [γ.1.target] at A'
      filter_upwards [A', hF1] with z hz1 hz2
      rw [hz1, hz2]
      change _ = R (B.φ (π j) z) + q (B.φ (π j) z) * L (B.φ (π j) z) +
        (2 * Real.pi * Complex.I * m) * q (B.φ (π j) z)
      ring
  choose m hm using step
  refine ⟨fun j => m (π.symm j), ?_⟩
  have key := Cont.finsetSum (γ := γ.1) Finset.univ fun j _ => hm j
  have e := Equiv.sum_comp π (fun j =>
    ((fun z => R (B.φ j z) + q (B.φ j z) * L (B.φ j z) : ℂ → ℂ) : GermAt t₀) +
      (2 * Real.pi * Complex.I * m (π.symm j)) • ((fun z => q (B.φ j z) : ℂ → ℂ) : GermAt t₀))
  simp only [Equiv.symm_apply_apply] at e
  rw [e, Finset.sum_add_distrib] at key
  exact key

end BranchClaim

end SemialgMoments

end
end

#print axioms SemialgMoments.BranchClaim.exists_perm_continuation
#print axioms SemialgMoments.BranchClaim.cont_fibre_log
