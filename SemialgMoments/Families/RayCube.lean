module

public import SemialgMoments.Families.Collapse

/-!
# `RayFibHyp` from continuous semialgebraic cubes

The cubical form of `RaySimplexHyp` and `OSHyp`, matching the cubical chains of `FibFam`,
`fibPer` and `fibPerC`. A simplex `Δ` becomes a cube via the collapse map
(`integral_resDens_collapse`).

* `OSCubeHyp q N`: Ohmoto–Shiota `C¹`-ization of a continuous semialgebraic map on `[0,1]^q`
  (cited from [os]; `[0,1]^q` is a polyhedron);
* `RayCubeHypK kp 𝔇`: transported fibre periods are integrals over continuous semialgebraic cubes;
* **`rayFibHyp_of_cube`**: `OSCubeHyp 𝔇.q 𝔇.N → RayCubeHypK kp 𝔇 → RayFibHypK kp 𝔇`.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology

namespace SemialgMoments.ArithVar.VarN

variable {kp : Set ℝ}

open OAI.NumberTheory.Transcendence.Geo SemialgMoments.Families.OMin CubeDatum ExplLift Collapse

local notation "Uℝ" => (Set.univ : Set ℝ)

/-- **Ohmoto–Shiota `C¹`-ization on the cube** (hypothesis, cited from [os]). -/
def OSCubeHyp (q N : ℕ) : Prop :=
  ∀ φ : Cub q N, SA Uℝ φ → ContinuousOn φ (cube q) →
    ∃ (χ ψ : (Fin q → ℝ) → (Fin q → ℝ)) (Ψ : Cub q N),
      SA Uℝ χ ∧ ContinuousOn χ (cube q) ∧ ContinuousOn ψ Vc ∧
      MapsTo χ (cube q) (cube q) ∧ MapsTo χ Vc Vc ∧ MapsTo ψ Vc Vc ∧
      (∀ y ∈ Vc, χ (ψ y) = y) ∧ (∀ x ∈ Vc, ψ (χ x) = x) ∧
      (∀ x ∈ Vc, DifferentiableAt ℝ χ x → 0 ≤ (fderiv ℝ χ x).det) ∧
      ContDiff ℝ 1 Ψ ∧ ∀ x ∈ cube q, Ψ x = φ (χ x)

theorem Vc_sub_cube {q : ℕ} : (Vc : Set (Fin q → ℝ)) ⊆ cube q := fun x hx =>
  ⟨fun k => (hx k).1.le, fun k => (hx k).2.le⟩

variable (𝔇 : CubeDatum) [𝔇.CoeffK kp]

/-- **Integral of the residue density over a continuous semialgebraic cube.** -/
theorem integral_resDens_cube (hOS : OSCubeHyp 𝔇.q 𝔇.N) {φ : Cub 𝔇.q 𝔇.N} (hφ : SA Uℝ φ)
    (hφc : ContinuousOn φ (cube 𝔇.q))
    (hnd : ∀ x ∈ cube 𝔇.q, dJ 𝔇 (φ x) ≠ 0 ∧ gradSq 𝔇 (φ x) ≠ 0) :
    ∃ Ψ : Cub 𝔇.q 𝔇.N, ContDiff ℝ 1 Ψ ∧ IntegrableOn (resDens 𝔇 φ) Vc ∧
      ∫ x in Vc, resDens 𝔇 φ x = ∫ x in Vc, resDens 𝔇 Ψ x := by
  obtain ⟨χ, ψ, Ψ, hχs, hχc, hψc, hχK, hχV, hψV, hχψ, hψχ, hor, hΨ, hΨe⟩ := hOS φ hφ hφc
  obtain ⟨hiff, heq⟩ := integral_resDens_os 𝔇 isOpen_Vc sa_Vc hφ hχs
    (hχc.mono Vc_sub_cube) hψc hχV hψV hχψ hψχ hor
  have hloc : ∀ x ∈ Vc, resDens 𝔇 (φ ∘ χ) x = resDens 𝔇 Ψ x := fun x hx =>
    resDens_congr 𝔇 (Filter.eventually_of_mem (isOpen_Vc.mem_nhds hx) fun y hy =>
      (hΨe y (Vc_sub_cube hy)).symm)
  have hΨi : IntegrableOn (resDens 𝔇 Ψ) (cube 𝔇.q) :=
    integrableOn_resDens_C1 𝔇 hΨ isCompact_Icc fun x hx => by
      rw [hΨe x hx]; exact hnd _ (hχK hx)
  have hΨV : IntegrableOn (resDens 𝔇 (φ ∘ χ)) Vc :=
    (hΨi.mono_set Vc_sub_cube).congr_fun (fun x hx => (hloc x hx).symm) isOpen_Vc.measurableSet
  refine ⟨Ψ, hΨ, hiff.2 hΨV, ?_⟩
  rw [heq]
  exact setIntegral_congr_fun isOpen_Vc.measurableSet hloc

/-- **Transported fibre periods are integrals over continuous semialgebraic cubes.** -/
def RayCubeHypK (kp : Set ℝ) (𝔇 : CubeDatum) : Prop :=
  ∃ E : Set ℂ, E.Finite ∧ ∀ (x₁ : ℝ) (g a : ℂ → ℂ), 0 < x₁ →
    (∀ x : ℝ, 0 < x → x ≤ x₁ → (x : ℂ)⁻¹ ∉ E) → 𝔇.Afib (x₁ : ℂ)⁻¹ a →
    g =ᶠ[𝓝 (x₁ : ℂ)] (fun z => z⁻¹ * a z⁻¹) →
    (∀ x : ℝ, 0 < x → x ≤ x₁ → AnalyticAt ℂ g x) →
    ∃ (m : ℕ) (n : Fin m → ℤ) (Φ : Fin m → ℝ → Cub 𝔇.q 𝔇.N),
      (∀ j, SA kp fun z : ℝ × (Fin 𝔇.q → ℝ) => Φ j z.1 z.2) ∧
      ∀ᶠ r in 𝓝[>] (0 : ℝ),
        (∀ j, ContinuousOn (Φ j r) (cube 𝔇.q)) ∧
        (∀ j, ∀ x ∈ cube 𝔇.q, dJ 𝔇 (Φ j r x) ≠ 0 ∧ gradSq 𝔇 (Φ j r x) ≠ 0) ∧
        g r = 2 * Real.pi * Complex.I * (((r : ℂ))⁻¹ * ∑ j, (n j : ℂ) *
          ∫ x in Vc, resDens 𝔇 (Φ j r) x)

/-- `RayCubeHypK` without parameters. -/
def RayCubeHyp (𝔇 : CubeDatum) : Prop := RayCubeHypK ∅ 𝔇

theorem sa_Vc_empty {q : ℕ} : SA kp fun x : Fin q → ℝ => x ∈ Vc := by
  unfold Vc; simp only [Set.mem_ofPred_eq]; sadef

theorem rayChainHyp_of_cube {𝔇 : CubeDatum} [𝔇.CoeffK kp] (hOS : OSCubeHyp 𝔇.q 𝔇.N) (h : RayCubeHypK kp 𝔇) :
    RayChainHypK kp 𝔇 := by
  obtain ⟨E, hE, hc⟩ := h
  refine ⟨E, hE, fun x₁ g a hx₁ hray ha hga hg => ?_⟩
  obtain ⟨m, n, Φ, hΦ, hev⟩ := hc x₁ g a hx₁ hray ha hga hg
  refine ⟨m, n, fun _ => Vc, Φ, fun _ => sa_Vc_empty, hΦ,
    hev.mono fun r ⟨hcont, hnd, he⟩ => ⟨fun j => ?_, he⟩⟩
  have hsl : SA Uℝ (Φ j r) := by
    have h1 := (hΦ j).to_univ
    have h2 : SA Uℝ fun x : Fin 𝔇.q → ℝ => (r, x) := by sadef
    exact h1.comp h2
  obtain ⟨Ψ, -, hi, -⟩ := integral_resDens_cube 𝔇 hOS hsl (hcont j) (hnd j)
  exact hi

/-- **`RayFibHyp` from continuous semialgebraic cubes and Ohmoto–Shiota.** -/
theorem rayFibHyp_of_cube {𝔇 : CubeDatum} [𝔇.CoeffK kp] (hOS : OSCubeHyp 𝔇.q 𝔇.N) (h : RayCubeHypK kp 𝔇) :
    RayFibHypK kp 𝔇 :=
  rayFibHyp_of_chain (rayChainHyp_of_cube hOS h)

end SemialgMoments.ArithVar.VarN
