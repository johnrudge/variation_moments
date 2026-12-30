module

public import SemialgMoments.Families.ContinuationSing
public import SemialgMoments.Families.SingPairAmb

/-!
# Proposition `continuation` with the transport of Section `trivial`

`continuation_path`: as `continuation_sing`, with `κ_τ = (Ψ_τ)_* κ_0` for any family of
homeomorphisms `Ψ_τ` of `(Y, D)` carrying the fibre over `s_0` to the fibre over `s_τ`
(`PathTrans`, `IsPathTrans`, Families/SingPairAmb).
-/

open Filter Topology Metric Set unitInterval

@[expose] public section
noncomputable section

namespace SemialgMoments.ArithVar.VarN.RayTop.Sing

open CubeDatum TrivChains CubHom Monodromy HomTransport

/-- **Proposition `continuation`**, with the transport of Section `trivial`: for every family of
maps `Ψ_τ` of the pairs carrying `F_{s_0}` to `F_{s_τ}`, the classes `κ_τ = (Ψ_τ)_* [σ(Q_p)]` give
the continuation of `H`. -/
theorem continuation_path {n : ℕ} {M : ℕ → ℂ} (hM : HasPres n M) :
    ∃ (J : ℕ) (𝔇 : Fin J → CubeDatum) (K : ℕ) (c u : Fin K → ℂ) (E : Set ℂ),
      (∀ k, c k ∈ Problem26.KZ.Qbar) ∧ (∀ k, u k ∈ Problem26.KZ.Qbar) ∧ (∀ j, (𝔇 j).q + 1 ≤ n) ∧
      (∀ j, (𝔇 j).Alg) ∧ E.Finite ∧ (∀ a ∈ E, IsAlgebraic ℚ a) ∧ (0 : ℂ) ∈ E ∧
      (∀ k, u k ∈ E) ∧
      -- `G` converges near zero
      (∃ ρ > 0, ∀ t : ℂ, ‖t‖ < ρ → HasSum (fun m => M m * t ^ m) (∑' m, M m * t ^ m)) ∧
      -- near infinity, `H` is the sum of its pieces
      (∃ R : ℝ, ∀ s : ℂ, R < ‖s‖ →
        Hser M s = (∑ k, c k / (s - u k)) + ∑ j, (𝔇 j).per (𝔇 j).σc s) ∧
      -- continuation of `H` along paths in `ℂ ∖ E`, via the transported singular classes
      (∃ R : ℝ, ∀ γ : I → ℂ, Continuous γ → (∀ τ, γ τ ∉ E) → R < ‖γ 0‖ →
        ∃ hσ : ∀ j, ΦS (SC (𝔇 j) (γ 0)) (𝔇 j).σc ∈ ZS (SC (𝔇 j) (γ 0)) (𝔇 j).D ((𝔇 j).q + 1),
          (∃ κ : ∀ j τ, LamS (𝔇 j) (γ τ), (∀ j, IsTransportS (𝔇 j) γ (κ j)) ∧
            ∀ j, κ j 0 = clsS (𝔇 j).D _ (hσ j)) ∧
          ∀ (P : ∀ j, PathTrans (𝔇 j) γ) (κ : ∀ j τ, LamS (𝔇 j) (γ τ)),
            (∀ j, IsPathTrans (P j) (κ j)) →
            (∀ j, κ j 0 = clsS (𝔇 j).D _ (hσ j)) →
            ∃ F : I → ℂ → ℂ, IsContinuation γ F ∧ F 0 =ᶠ[𝓝 (γ 0)] Hser M ∧
              ∀ τ, ((F τ : ℂ → ℂ) : Germ (𝓝 (γ τ)) ℂ) =
                ((fun s => ∑ k, c k / (s - u k) : ℂ → ℂ) : Germ (𝓝 (γ τ)) ℂ) +
                  ∑ j, pairCS (𝔇 j) (γ τ) (κ j τ)) ∧
      -- continuation of `G` in the coordinate `t = 1/s`
      ∀ ρ : ℝ, (∀ t : ℂ, ‖t‖ < ρ → HasSum (fun m => M m * t ^ m) (∑' m, M m * t ^ m)) →
        ∀ γ : I → ℂ, Continuous γ → (∀ τ, γ τ ≠ 0 ∧ ∀ a ∈ E, a ≠ 0 → γ τ ≠ a⁻¹) →
          ‖γ 0‖ < ρ →
          ∃ F : I → ℂ → ℂ, IsContinuation γ F ∧ F 0 =ᶠ[𝓝 (γ 0)] fun t => ∑' m, M m * t ^ m := by
  obtain ⟨J, 𝔇, K, c, u, E, hc, hu, hq, halg, hEf, hEa, h0E, huE, hconv, hinf, ⟨R, hR⟩, ht⟩ :=
    continuation_sing hM
  refine ⟨J, 𝔇, K, c, u, E, hc, hu, hq, halg, hEf, hEa, h0E, huE, hconv, hinf,
    ⟨R, fun γ hγ hγE hRγ => ?_⟩, ht⟩
  obtain ⟨hσ, hex, hall⟩ := hR γ hγ hγE hRγ
  exact ⟨hσ, hex, fun P κ hκ hκ0 => hall κ (fun j => isTransportS_of_path hγ (P j) (hκ j)) hκ0⟩

end SemialgMoments.ArithVar.VarN.RayTop.Sing
