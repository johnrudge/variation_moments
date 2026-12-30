module

public import SemialgMoments.Families.OSChain

/-!
# `RayFibHyp` from continuous semialgebraic simplices and Ohmoto–Shiota

Milestone 7 towards `RayFibHyp`. `RaySimplexHypK kp 𝔇` is `RayChainHypK kp 𝔇` for chains made of
continuous semialgebraic simplices `Φ_j(r, ·)|_{τ_j}` which stay in the non-degenerate region
(`dJ ≠ 0`, `∇_z U ≠ 0`). It has **no integrability clause**: integrability follows from
`OSHyp` (`integral_resDens_simplex`).

**`rayFibHyp_of_simplex`**: `OSHyp 𝔇.q 𝔇.N → RaySimplexHypK kp 𝔇 → RayFibHypK kp 𝔇`.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology

namespace SemialgMoments.ArithVar.VarN

variable {kp : Set ℝ}

open OAI.NumberTheory.Transcendence.Geo SemialgMoments.Families.OMin CubeDatum ExplLift

/-- **Transported fibre periods are integrals over continuous semialgebraic simplices.** -/
def RaySimplexHypK (kp : Set ℝ) (𝔇 : CubeDatum) : Prop :=
  ∃ E : Set ℂ, E.Finite ∧ ∀ (x₁ : ℝ) (g a : ℂ → ℂ), 0 < x₁ →
    (∀ x : ℝ, 0 < x → x ≤ x₁ → (x : ℂ)⁻¹ ∉ E) → 𝔇.Afib (x₁ : ℂ)⁻¹ a →
    g =ᶠ[𝓝 (x₁ : ℂ)] (fun z => z⁻¹ * a z⁻¹) →
    (∀ x : ℝ, 0 < x → x ≤ x₁ → AnalyticAt ℂ g x) →
    ∃ (m : ℕ) (n : Fin m → ℤ) (S : Fin m → Finset (Fin 𝔇.q → ℝ))
      (Φ : Fin m → ℝ → Cub 𝔇.q 𝔇.N),
      (∀ j, AffineIndependent ℝ ((↑) : S j → Fin 𝔇.q → ℝ)) ∧
      (∀ j, SA kp fun x => x ∈ interior (convexHull ℝ (S j : Set (Fin 𝔇.q → ℝ)))) ∧
      (∀ j, SA kp fun z : ℝ × (Fin 𝔇.q → ℝ) => Φ j z.1 z.2) ∧
      ∀ᶠ r in 𝓝[>] (0 : ℝ),
        (∀ j, ContinuousOn (Φ j r) (convexHull ℝ (S j : Set (Fin 𝔇.q → ℝ)))) ∧
        (∀ j, ∀ x ∈ convexHull ℝ (S j : Set (Fin 𝔇.q → ℝ)),
          dJ 𝔇 (Φ j r x) ≠ 0 ∧ gradSq 𝔇 (Φ j r x) ≠ 0) ∧
        g r = 2 * Real.pi * Complex.I * (((r : ℂ))⁻¹ * ∑ j, (n j : ℂ) *
          ∫ x in interior (convexHull ℝ (S j : Set (Fin 𝔇.q → ℝ))), resDens 𝔇 (Φ j r) x)

/-- `RaySimplexHypK` without parameters. -/
def RaySimplexHyp (𝔇 : CubeDatum) : Prop := RaySimplexHypK ∅ 𝔇

theorem rayChainHyp_of_simplex {𝔇 : CubeDatum} [𝔇.CoeffK kp] (hOS : OSHyp 𝔇.q 𝔇.N) (h : RaySimplexHypK kp 𝔇) :
    RayChainHypK kp 𝔇 := by
  obtain ⟨E, hE, hc⟩ := h
  refine ⟨E, hE, fun x₁ g a hx₁ hray ha hga hg => ?_⟩
  obtain ⟨m, n, S, Φ, hS, hA, hΦ, hev⟩ := hc x₁ g a hx₁ hray ha hga hg
  refine ⟨m, n, fun j => interior (convexHull ℝ (S j : Set (Fin 𝔇.q → ℝ))), Φ, hA, hΦ,
    hev.mono fun r ⟨hcont, hnd, he⟩ => ⟨fun j => ?_, he⟩⟩
  have hsl : SA (Set.univ : Set ℝ) (Φ j r) := by
    have h1 := (hΦ j).to_univ
    have h2 : SA (Set.univ : Set ℝ) fun x : Fin 𝔇.q → ℝ => (r, x) := by sadef
    exact h1.comp h2
  obtain ⟨Ψ, -, hi, -⟩ := integral_resDens_simplex 𝔇 hOS (S j) (hS j) hsl (hcont j) (hnd j)
  exact hi

/-- **`RayFibHyp` from continuous semialgebraic simplices and Ohmoto–Shiota.** -/
theorem rayFibHyp_of_simplex {𝔇 : CubeDatum} [𝔇.CoeffK kp] (hOS : OSHyp 𝔇.q 𝔇.N) (h : RaySimplexHypK kp 𝔇) :
    RayFibHypK kp 𝔇 :=
  rayFibHyp_of_chain (rayChainHyp_of_simplex hOS h)

end SemialgMoments.ArithVar.VarN
