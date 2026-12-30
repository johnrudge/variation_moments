module

public import SemialgMoments.Families.SAResDens

/-!
# `RayFibHyp` from semialgebraic chains in the fibres

Milestone 6 towards `RayFibHyp`. `RayChainHyp 𝔇` keeps only the topological content of the
transport lemma: along a clean ray, the continued germ is, near `0+`, `2πi r⁻¹` times the
integral of the residue form over a semialgebraic chain `Σ_j n_j Φ_j(r, ·)|_{A_j}` in `F_{1/r}`,
with `Φ_j` jointly semialgebraic over `∅` and `A_j ⊆ ℝ^q` semialgebraic over `∅`. The densities
are no longer part of the hypothesis: they are `resDens 𝔇 (Φ_j r)`, semialgebraic over `∅` by
`sa_resDens_fam`.

**`rayFibHyp_of_chain`**: `RayChainHyp 𝔇 → RayFibHyp 𝔇`.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology

namespace SemialgMoments.ArithVar.VarN

open OAI.NumberTheory.Transcendence.Geo SemialgMoments.Families.OMin CubeDatum

/-- **Transported fibre periods are integrals over semialgebraic chains.** -/
def RayChainHypK (k : Set ℝ) (𝔇 : CubeDatum) : Prop :=
  ∃ E : Set ℂ, E.Finite ∧ ∀ (x₁ : ℝ) (g a : ℂ → ℂ), 0 < x₁ →
    (∀ x : ℝ, 0 < x → x ≤ x₁ → (x : ℂ)⁻¹ ∉ E) → 𝔇.Afib (x₁ : ℂ)⁻¹ a →
    g =ᶠ[𝓝 (x₁ : ℂ)] (fun z => z⁻¹ * a z⁻¹) →
    (∀ x : ℝ, 0 < x → x ≤ x₁ → AnalyticAt ℂ g x) →
    ∃ (m : ℕ) (n : Fin m → ℤ) (A : Fin m → Set (Fin 𝔇.q → ℝ)) (Φ : Fin m → ℝ → Cub 𝔇.q 𝔇.N),
      (∀ j, SA k fun x => x ∈ A j) ∧
      (∀ j, SA k fun z : ℝ × (Fin 𝔇.q → ℝ) => Φ j z.1 z.2) ∧
      ∀ᶠ r in 𝓝[>] (0 : ℝ), (∀ j, IntegrableOn (resDens 𝔇 (Φ j r)) (A j)) ∧
        g r = 2 * Real.pi * Complex.I *
          (((r : ℂ))⁻¹ * ∑ j, (n j : ℂ) * ∫ x in A j, resDens 𝔇 (Φ j r) x)

/-- `RayChainHypK` without parameters. -/
def RayChainHyp (𝔇 : CubeDatum) : Prop := RayChainHypK ∅ 𝔇

theorem rayRepHyp_of_chain {k : Set ℝ} {𝔇 : CubeDatum} [𝔇.CoeffK k] (h : RayChainHypK k 𝔇) :
    RayRepHypK k 𝔇 := by
  obtain ⟨E, hE, hc⟩ := h
  refine ⟨E, hE, fun x₁ g a hx₁ hray ha hga hg => ?_⟩
  obtain ⟨m, n, A, Φ, hA, hΦ, hev⟩ := hc x₁ g a hx₁ hray ha hga hg
  obtain ⟨K, hKd⟩ : ∃ K : Fin m → (Fin (𝔇.q + 1) → ℝ) → ℂ,
      ∀ j y, K j y = resDens 𝔇 (Φ j (y 0)) (Fin.tail y) := ⟨_, fun _ _ => rfl⟩
  have hfib : ∀ j r, ArithVar.fib (K j) r = resDens 𝔇 (Φ j r) := fun j r => by
    funext x; rw [ArithVar.fib, hKd, Fin.cons_zero, Fin.tail_cons]
  have hK : ∀ j, SA k (K j) := fun j => by
    have h1 := sa_resDens_fam 𝔇 (hΦ j)
    have h2 : SA k fun y : Fin (𝔇.q + 1) → ℝ => (y 0, Fin.tail y) := by
      unfold Fin.tail; sadef
    have h3 := SA.comp h1 h2
    have e : K j = (fun z : ℝ × (Fin 𝔇.q → ℝ) => resDens 𝔇 (Φ j z.1) z.2) ∘
        (fun y : Fin (𝔇.q + 1) → ℝ => (y 0, Fin.tail y)) := funext fun y => hKd j y
    rw [e]; exact h3
  refine ⟨m, n, A, K, hA, hK, hev.mono fun r hr => ?_⟩
  simp only [hfib]
  exact hr

/-- **`RayFibHyp` from semialgebraic chains.** -/
theorem rayFibHyp_of_chain {k : Set ℝ} {𝔇 : CubeDatum} [𝔇.CoeffK k] (h : RayChainHypK k 𝔇) :
    RayFibHypK k 𝔇 :=
  rayFibHyp_of_rep (rayRepHyp_of_chain h)

end SemialgMoments.ArithVar.VarN
