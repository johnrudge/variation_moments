module

public import SemialgMoments.Families.SingWell3
public import SemialgMoments.Families.FaceRetr3

/-!
# Retraction supplies for the fibre pair and the complement pair

* `retrSupply_fibre`: off a finite set, `F_s` has face-preserving smooth retractions near every
  compact subset (from `faceRetrHyp`).
* `retrSupply_comp`: for every `s`, `Y ∖ F_s` has them (the `z`-preserving retraction onto `Y`,
  `exists_retrY`, cut off near the compact set).
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric
open scoped ContDiff

namespace SemialgMoments.ArithVar.VarN.RayTop.Sing

open CubeDatum SemialgMoments.Families

variable (𝔇 : CubeDatum)

theorem retrSupply_fibre : ∃ E : Set ℂ, E.Finite ∧ ∀ s ∉ E, RetrSupply 𝔇 (𝔇.F s) := by
  obtain ⟨E, hE, h⟩ := faceRetrHyp 𝔇
  refine ⟨E, hE, fun s hs K hK hKS => ?_⟩
  obtain ⟨V, hKV, ⟨R⟩⟩ := h s hs K hK hKS
  exact ⟨V, hKV, ⟨Sing.FaceRetr.toPRetr R⟩⟩

theorem retrSupply_comp (s : ℂ) : RetrSupply 𝔇 (𝔇.Y \ 𝔇.F s) := by
  intro K hK hKS
  have hKY : K ⊆ 𝔇.Y := fun y hy => (hKS hy).1
  obtain ⟨V, hVo, hKV, p, hpd, hpY, hpz, hpid⟩ := exists_retrY 𝔇 hK hKY
  have hpc : ContinuousOn p V := fun y hy => (hpd y hy).continuousAt.continuousWithinAt
  set Uf : (Fin 𝔇.N → ℂ) → ℂ := fun y => MvPolynomial.eval y 𝔇.U with hUf
  have hUfd : ContDiff ℝ (⊤ : ℕ∞) Uf := (contDiff_evalP 𝔇.U).restrict_scalars ℝ
  set W := V ∩ (fun y => Uf (p y)) ⁻¹' {s}ᶜ with hW
  have hWo : IsOpen W :=
    (hUfd.continuous.comp_continuousOn hpc).isOpen_inter_preimage hVo isOpen_compl_singleton
  have hKW : K ⊆ W := fun y hy => ⟨hKV hy, by
    show Uf (p y) ≠ s
    rw [hpid y (hKV hy) (hKY hy)]
    intro h
    exact (hKS hy).2 ⟨hKY hy, h⟩⟩
  obtain ⟨ρ₂, hρ₂, hρ₂W⟩ := hK.exists_cthickening_subset_open hWo hKW
  obtain ⟨χ, hχ, -, hχs, -, hχ1⟩ := exists_cutoff_compact hK.cthickening hWo hρ₂W
  set π : (Fin 𝔇.N → ℂ) → (Fin 𝔇.N → ℂ) := fun y => χ y • p y with hπ
  have hπd : ContDiff ℝ (⊤ : ℕ∞) π :=
    contDiff_smul_of_tsupport hWo hχ hχs fun y hy => (hpd y hy.1).contDiffWithinAt
  have hV'W : thickening ρ₂ K ⊆ W := (thickening_subset_cthickening _ _).trans hρ₂W
  have hπp : ∀ y ∈ thickening ρ₂ K, π y = p y := fun y hy => by
    simp only [hπ, hχ1 y (thickening_subset_cthickening _ _ hy), one_smul]
  refine ⟨thickening ρ₂ K, self_subset_thickening hρ₂ _, ⟨{
    π := π
    smooth := hπd
    isOpen := isOpen_thickening
    mem := fun y hy => by
      rw [hπp y hy]
      have hyW := hV'W hy
      exact ⟨hpY y hyW.1, fun hF => hyW.2 hF.2⟩
    id := fun y hy hyS => by
      rw [hπp y hy]; exact hpid y (hV'W hy).1 hyS.1
    face := fun y hy j ε hε hj => by
      rw [hπp y hy, z_eq_zv, hpz y (hV'W hy).1]; exact hj }⟩⟩

end SemialgMoments.ArithVar.VarN.RayTop.Sing
