module

public import SemialgMoments.Families.ResDensInt

/-!
# The variation inclusion without Ohmoto–Shiota

`rayChainHyp_of_cube'` / `rayFibHyp_of_cube'`: the passage from continuous semialgebraic cubes to
`RayChainHyp`, with integrability from `integrableOn_resDens_sa` instead of `OSCubeHyp`.

**`varInclusion_all_of_core_noOS`**: `∀ n, VarInclusion n` from Lemma lift, the tube decomposition
and the single-chain core of the pairing.
-/

@[expose] public section
noncomputable section

open Set Filter Topology

namespace SemialgMoments.ArithVar.VarN

variable {kp : Set ℝ}

open OAI.NumberTheory.Transcendence.Geo SemialgMoments.Families.OMin CubeDatum FibStokes Collapse

local notation "Uℝ" => (Set.univ : Set ℝ)

theorem rayChainHyp_of_cube' {𝔇 : CubeDatum} [𝔇.CoeffK kp] (h : RayCubeHypK kp 𝔇) : RayChainHypK kp 𝔇 := by
  obtain ⟨E, hE, hc⟩ := h
  refine ⟨E, hE, fun x₁ g a hx₁ hray ha hga hg => ?_⟩
  obtain ⟨m, n, Φ, hΦ, hev⟩ := hc x₁ g a hx₁ hray ha hga hg
  refine ⟨m, n, fun _ => Vc, Φ, fun _ => sa_Vc_empty, hΦ,
    hev.mono fun r ⟨hcont, hnd, he⟩ => ⟨fun j => ?_, he⟩⟩
  have hsl : SA Uℝ (Φ j r) := by
    have h1 := (hΦ j).to_univ
    have h2 : SA Uℝ fun x : Fin 𝔇.q → ℝ => (r, x) := by sadef
    exact h1.comp h2
  exact integrableOn_resDens_sa hsl (hcont j) fun x hx => hnd j x hx

theorem rayFibHyp_of_cube' {𝔇 : CubeDatum} [𝔇.CoeffK kp] (h : RayCubeHypK kp 𝔇) : RayFibHypK kp 𝔇 :=
  rayFibHyp_of_chain (rayChainHyp_of_cube' h)

namespace RayTop

/-- **The variation inclusion** from Lemma lift, the tube decomposition and the single-chain core
of the pairing (no Ohmoto–Shiota, no triangulation hypothesis). -/
theorem varInclusion_all_of_core_noOS (hL : ∀ n, LiftHyp n)
    (hTube : ∀ 𝔇 : CubeDatum, TubeHypAt 𝔇) (hC : ∀ 𝔇 : CubeDatum, CoreHyp 𝔇) :
    ∀ n, VarInclusion n :=
  varInclusion_all_currentAt' hL WKOS.locTrivHyp hTube fun 𝔇 h𝔇 _ =>
    haveI := h𝔇.coeffK; rayFibHyp_of_cube' (rayCubeHyp_of_compS 𝔇 (chainCompHypS_of_core 𝔇 (hC 𝔇) (triHypS 𝔇)))

end RayTop

end SemialgMoments.ArithVar.VarN
