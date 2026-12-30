module

public import SemialgMoments.Families.C1Dens

/-!
# Absolute convergence of the integral over a continuous semialgebraic simplex

Appendix "Integration over transported chains", subsection "Continuous semialgebraic maps", for
one simplex `τ = conv(s) ⊆ ℝ^q`.

`OSHyp q N` is the input from Ohmoto–Shiota [os, Theorem 3.1] for one simplex. For a continuous
semialgebraic `φ : τ → ℂ^N` there is a semialgebraic homeomorphism `χ` of `τ`, preserving `τ°`,
such that `φ ∘ χ` is `C¹` up to the boundary. "`C¹` up to the boundary" is encoded as the
restriction of a global `C¹` map, which is equivalent by Whitney's extension theorem. The clause
`det Dχ ≥ 0` is the paper's degree argument: `χ` is isotopic to the identity through maps
preserving `τ`.

**`integral_resDens_simplex`**: under `OSHyp`, if `φ(τ)` stays where `dJ ≠ 0` and `∇_z U ≠ 0`,
then `resDens φ` is integrable on `τ°` and its integral is that of the `C¹` density of `φ ∘ χ`.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology

namespace SemialgMoments.ArithVar.VarN

open OAI.NumberTheory.Transcendence.Geo SemialgMoments.Families.OMin CubeDatum ExplLift

local notation "Uℝ" => (Set.univ : Set ℝ)

/-- **Ohmoto–Shiota `C¹`-ization, one simplex** (hypothesis, cited from [os]). -/
def OSHyp (q N : ℕ) : Prop :=
  ∀ (s : Finset (Fin q → ℝ)), AffineIndependent ℝ ((↑) : s → Fin q → ℝ) →
    ∀ φ : Cub q N, SA Uℝ φ → ContinuousOn φ (convexHull ℝ (s : Set (Fin q → ℝ))) →
    ∃ (χ ψ : (Fin q → ℝ) → (Fin q → ℝ)) (Ψ : Cub q N),
      SA Uℝ χ ∧ ContinuousOn χ (convexHull ℝ (s : Set (Fin q → ℝ))) ∧
      ContinuousOn ψ (interior (convexHull ℝ (s : Set (Fin q → ℝ)))) ∧
      MapsTo χ (convexHull ℝ (s : Set (Fin q → ℝ))) (convexHull ℝ (s : Set (Fin q → ℝ))) ∧
      MapsTo χ (interior (convexHull ℝ (s : Set (Fin q → ℝ))))
        (interior (convexHull ℝ (s : Set (Fin q → ℝ)))) ∧
      MapsTo ψ (interior (convexHull ℝ (s : Set (Fin q → ℝ))))
        (interior (convexHull ℝ (s : Set (Fin q → ℝ)))) ∧
      (∀ y ∈ interior (convexHull ℝ (s : Set (Fin q → ℝ))), χ (ψ y) = y) ∧
      (∀ x ∈ interior (convexHull ℝ (s : Set (Fin q → ℝ))), ψ (χ x) = x) ∧
      (∀ x ∈ interior (convexHull ℝ (s : Set (Fin q → ℝ))), DifferentiableAt ℝ χ x →
        0 ≤ (fderiv ℝ χ x).det) ∧
      ContDiff ℝ 1 Ψ ∧ ∀ x ∈ convexHull ℝ (s : Set (Fin q → ℝ)), Ψ x = φ (χ x)

variable (𝔇 : CubeDatum)

/-- **Integral of the residue density over a continuous semialgebraic simplex.** -/
theorem integral_resDens_simplex (hOS : OSHyp 𝔇.q 𝔇.N) (s : Finset (Fin 𝔇.q → ℝ))
    (hs : AffineIndependent ℝ ((↑) : s → Fin 𝔇.q → ℝ)) {φ : Cub 𝔇.q 𝔇.N} (hφ : SA Uℝ φ)
    (hφc : ContinuousOn φ (convexHull ℝ (s : Set (Fin 𝔇.q → ℝ))))
    (hnd : ∀ x ∈ convexHull ℝ (s : Set (Fin 𝔇.q → ℝ)), dJ 𝔇 (φ x) ≠ 0 ∧ gradSq 𝔇 (φ x) ≠ 0) :
    ∃ Ψ : Cub 𝔇.q 𝔇.N, ContDiff ℝ 1 Ψ ∧
      IntegrableOn (resDens 𝔇 φ) (interior (convexHull ℝ (s : Set (Fin 𝔇.q → ℝ)))) ∧
      ∫ x in interior (convexHull ℝ (s : Set (Fin 𝔇.q → ℝ))), resDens 𝔇 φ x =
        ∫ x in interior (convexHull ℝ (s : Set (Fin 𝔇.q → ℝ))), resDens 𝔇 Ψ x := by
  set K := convexHull ℝ (s : Set (Fin 𝔇.q → ℝ))
  set V := interior K
  obtain ⟨χ, ψ, Ψ, hχs, hχc, hψc, hχK, hχV, hψV, hχψ, hψχ, hor, hΨ, hΨe⟩ := hOS s hs φ hφ hφc
  have hVs : SA Uℝ fun x => x ∈ V := sa_interior_k (sa_convexHull s)
  obtain ⟨hiff, heq⟩ := integral_resDens_os 𝔇 isOpen_interior hVs hφ hχs
    (hχc.mono interior_subset) hψc hχV hψV hχψ hψχ hor
  have hloc : ∀ x ∈ V, resDens 𝔇 (φ ∘ χ) x = resDens 𝔇 Ψ x := fun x hx =>
    resDens_congr 𝔇 (Filter.eventually_of_mem (isOpen_interior.mem_nhds hx) fun y hy =>
      (hΨe y (interior_subset hy)).symm)
  have hKc : IsCompact K := s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  have hΨi : IntegrableOn (resDens 𝔇 Ψ) K := integrableOn_resDens_C1 𝔇 hΨ hKc fun x hx => by
    rw [hΨe x hx]; exact hnd _ (hχK hx)
  have hΨV : IntegrableOn (resDens 𝔇 (φ ∘ χ)) V :=
    (hΨi.mono_set interior_subset).congr_fun (fun x hx => (hloc x hx).symm) isOpen_interior.measurableSet
  refine ⟨Ψ, hΨ, hiff.2 hΨV, ?_⟩
  rw [heq]
  exact setIntegral_congr_fun isOpen_interior.measurableSet hloc

end SemialgMoments.ArithVar.VarN
