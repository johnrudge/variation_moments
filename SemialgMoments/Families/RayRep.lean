module

public import SemialgMoments.Families.IqOps
public import SemialgMoments.New.ArithVarNTransportRay

/-!
# `RayFibHyp` from a semialgebraic representation of the transported period

Milestone 3 towards `RayFibHyp`. `RayRepHyp 𝔇` isolates the geometric content of the transport
lemma (Hardt triviality over the ray, triangulation over `𝕜`, `C¹`-ization of the transported
chain, homology): along a clean ray the continued germ is, near `0+`,
`2πi r⁻¹ Σ_j n_j ∫_{A_j} K_j(r, x) dx` with `A_j ⊆ ℝ^q` and `K_j` semialgebraic over `∅` and
integrable fibres. **`rayFibHyp_of_rep`**: `RayRepHyp 𝔇 → RayFibHyp 𝔇`.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology

namespace SemialgMoments.ArithVar.VarN

open OAI.NumberTheory.Transcendence.Geo SemialgMoments.Families.OMin CubeDatum

/-- **Semialgebraic representation of transported fibre periods along clean rays.** -/
def RayRepHypK (k : Set ℝ) (𝔇 : CubeDatum) : Prop :=
  ∃ E : Set ℂ, E.Finite ∧ ∀ (x₁ : ℝ) (g a : ℂ → ℂ), 0 < x₁ →
    (∀ x : ℝ, 0 < x → x ≤ x₁ → (x : ℂ)⁻¹ ∉ E) → 𝔇.Afib (x₁ : ℂ)⁻¹ a →
    g =ᶠ[𝓝 (x₁ : ℂ)] (fun z => z⁻¹ * a z⁻¹) →
    (∀ x : ℝ, 0 < x → x ≤ x₁ → AnalyticAt ℂ g x) →
    ∃ (m : ℕ) (n : Fin m → ℤ) (A : Fin m → Set (Fin 𝔇.q → ℝ))
      (K : Fin m → (Fin (𝔇.q + 1) → ℝ) → ℂ),
      (∀ j, SA k fun x => x ∈ A j) ∧ (∀ j, SA k (K j)) ∧
      ∀ᶠ r in 𝓝[>] (0 : ℝ), (∀ j, IntegrableOn (ArithVar.fib (K j) r) (A j)) ∧
        g r = 2 * Real.pi * Complex.I *
          (((r : ℂ))⁻¹ * ∑ j, (n j : ℂ) * ∫ x in A j, ArithVar.fib (K j) r x)

/-- `RayRepHypK` without parameters. -/
def RayRepHyp (𝔇 : CubeDatum) : Prop := RayRepHypK ∅ 𝔇

/-- **`RayFibHyp` from the semialgebraic representation.** -/
theorem rayFibHyp_of_rep {k : Set ℝ} {𝔇 : CubeDatum} (h : RayRepHypK k 𝔇) : RayFibHypK k 𝔇 := by
  obtain ⟨E, hE, hrep⟩ := h
  refine ⟨E, hE, fun x₁ g a hx₁ hray ha hga hg => ?_⟩
  obtain ⟨m, n, A, K, hA, hK, hev⟩ := hrep x₁ g a hx₁ hray ha hga hg
  have hj : ∀ j, InIK k 𝔇.q fun r => ∫ x in A j, ArithVar.fib (K j) r x := fun j =>
    inIK_of_setIntegral (hA j) (hK j) (hev.mono fun r hr => ⟨hr.1 j, rfl⟩)
  have hsum : InIK k 𝔇.q fun r => ∑ j, (n j : ℂ) * ∫ x in A j, ArithVar.fib (K j) r x := by
    have := InIK.sum Finset.univ fun j _ => (hj j).zsmul (n j)
    refine this.congr ?_
    exact Eventually.of_forall fun r => by simp [zsmul_eq_mul]
  exact ⟨_, hsum.mul_inv, hev.mono fun r hr => hr.2⟩

end SemialgMoments.ArithVar.VarN
