module

public import SemialgMoments.Families.G1Main
public import SemialgMoments.Families.LiftProof
public import SemialgMoments.New.MassHypCor
public import SemialgMoments.New.ArithVarVar

/-!
# Theorem A, unconditionally

`thmA_superset` assumed, for the given presentation, the mass bound and a holomorphic extension of
`P` to a slit disc. The first is Lemma growth(3) (`massHyp`), the second follows from Lemma
growth(1) in general (`Growth1Gen.growth_one`) by `ConvExp.holExt'`. With the geometric inclusion
(`LiftProof.varInclusion_all`) this gives `𝒱_n = 2πi ℐ_{n-1}` for `n ≥ 1` and `𝒱_0 ⊆ {0}`.
-/

@[expose] public section
noncomputable section

open Filter Topology

namespace SemialgMoments.ArithVar

/-- **Lemma growth(1)** in the form `ExpHyp`: every presentation has a convergent expansion. -/
theorem expHyp_all (q : ℕ) : ExpHyp q := fun _ _ hK => Growth1Gen.growth_one hK

/-- **Theorem A, `2πi ℐ_q ⊆ 𝒱_{q+1}`**, for every presentation. -/
theorem thmA_superset_uncond {q : ℕ} {K : (Fin (q + 1) → ℝ) → ℂ} {P : ℝ → ℂ}
    (hK : ParamRep q K P) : InV (q + 1) (fun t : ℝ => 2 * Real.pi * Complex.I * P t) := by
  obtain ⟨e, k₀, J, g, hc⟩ := Growth1Gen.growth_one hK
  exact thmA_superset hK (massHyp q K P hK) hc.holExt'

/-- **Theorem A**: `𝒱_{q+1} = 2πi ℐ_q`. -/
theorem thmA (q : ℕ) (Δ : ℝ → ℂ) : InV (q + 1) Δ ↔ InTwoPiI (q + 1) Δ := by
  refine ⟨fun h => LiftProof.varInclusion_all (q + 1) Δ h, fun h => ?_⟩
  obtain ⟨P, ⟨K, hK⟩, he⟩ := h
  exact (thmA_superset_uncond hK).congr he

/-- **Theorem A**, `𝒱_0 = {0}` (as germs at `0+`). -/
theorem thmA_zero (Δ : ℝ → ℂ) (h : InV 0 Δ) : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), Δ t = 0 :=
  LiftProof.varInclusion_all 0 Δ h

end SemialgMoments.ArithVar

end
