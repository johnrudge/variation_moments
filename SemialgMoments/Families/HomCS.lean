module

public import SemialgMoments.Families.CubeSd2

/-!
# Face-adapted homology up to subdivision of the smooth side

`HomCS 𝔇 S T Z Z' := ∃ k, HomCF 𝔇 S T Z (Sd^[k] Z')`. Fibre periods of smooth cycles do not see
subdivision (`fibPerC_Sd_iter`), so the pairing extends (`pairing_of_coreS`). This relation is what
triangulation naturally produces: its relative terms lie in single faces only cell by cell on a
dyadic grid.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric

namespace SemialgMoments.ArithVar.VarN.RayTop

open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Geo.SA
open CubeDatum TrivChains TrivHyp FibStokes

local notation "Uℝ" => (Set.univ : Set ℝ)

variable {𝔇 : CubeDatum} {q : ℕ}

/-- **Face-adapted homology up to subdivision of the second chain.** -/
def HomCS (𝔇 : CubeDatum) (S T : Set (Fin 𝔇.N → ℂ)) (Z Z' : Chain q 𝔇.N) : Prop :=
  ∃ k : ℕ, HomCF 𝔇 S T Z (Sd^[k] Z')

theorem HomCF.toHomCS {S T : Set (Fin 𝔇.N → ℂ)} {Z Z' : Chain q 𝔇.N} (h : HomCF 𝔇 S T Z Z') :
    HomCS 𝔇 S T Z Z' := ⟨0, h⟩

theorem HomCF.transS {S T : Set (Fin 𝔇.N → ℂ)} {Z Z' Z'' : Chain q 𝔇.N}
    (h : HomCF 𝔇 S T Z Z') (h' : HomCS 𝔇 S T Z' Z'') : HomCS 𝔇 S T Z Z'' := by
  obtain ⟨k, h'⟩ := h'
  exact ⟨k, h.trans h'⟩

theorem chainImg_Sd_iter_sub (k : ℕ) {Z : Chain q 𝔇.N} : chainImg (Sd^[k] Z) ⊆ chainImg Z := by
  intro y hy
  simp only [chainImg, mem_iUnion] at hy
  obtain ⟨c', hc', x, hx, rfl⟩ := hy
  obtain ⟨c, hc, j, hj, rfl⟩ := mem_support_Sd_iter k hc'
  exact mem_chainImg hc (cell_mem_cube hj hx)

variable (𝔇)

/-- The residue density of a `C¹` cube in the good set is continuous on the cube. -/
theorem continuousOn_resDens_of {c : Cub 𝔇.q 𝔇.N} (hc : ContDiff ℝ 1 c)
    (hcG : ∀ x ∈ cube 𝔇.q, c x ∈ G 𝔇) : ContinuousOn (resDens 𝔇 c) (cube 𝔇.q) := by
  set Dm : (Fin 𝔇.q → ℝ) → (Fin 𝔇.N → ℂ) × (Fin 𝔇.q → Fin 𝔇.N → ℂ) :=
    fun x => (c x, fun j : Fin 𝔇.q => fderiv ℝ c x (Pi.single j 1)) with hDm
  have hD : Continuous Dm :=
    hc.continuous.prodMk (continuous_pi fun j =>
      (hc.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have : ContinuousOn (fun x => Rf 𝔇 (Dm x).1 (Dm x).2) (cube 𝔇.q) :=
    ((continuousOn_Rf 𝔇).mono (subset_refl _)).comp hD.continuousOn
      fun x hx => ⟨hcG x hx, mem_univ _⟩
  refine this.congr fun x _ => ?_
  exact resDens_eq_Rf 𝔇 ((hc.differentiable one_ne_zero) x)

variable {𝔇}

/-- **The pairing for `HomCS`, from the core.** -/
theorem pairing_of_coreS (hC : CoreHyp 𝔇) : ∃ E : Set ℂ, E.Finite ∧
    ∀ s ∉ E, ∀ Z Z' : Chain 𝔇.q 𝔇.N, RelCycC 𝔇.q Z (𝔇.F s) (𝔇.D ∩ 𝔇.F s) →
      (∀ c ∈ Z.support, SA Uℝ c) → BdryInFaces 𝔇 𝔇.q Z → SuppIn Z' (𝔇.F s) →
      RelCycle 𝔇.q Z' (𝔇.D ∩ 𝔇.F s) → HomCS 𝔇 (𝔇.F s) (𝔇.D ∩ 𝔇.F s) Z Z' →
      perVc 𝔇 Z = fibPerC 𝔇 Z' := by
  obtain ⟨E, hE, hP⟩ := pairing_of_core hC
  refine ⟨E ∪ K₀ 𝔇, hE.union (K₀_finite 𝔇), ?_⟩
  intro s hs Z Z' hZ hZsa hZf hZ' hZ'r ⟨k, hh⟩
  simp only [mem_union, not_or] at hs
  rw [hP s hs.1 Z _ hZ hZsa hZf (suppIn_Sd_iter k hZ') (relCycle_Sd_iter k hZ'r) hh]
  refine fibPerC_Sd_iter 𝔇 k fun c hc => continuousOn_resDens_of 𝔇
    ((hZ' c hc).1.of_le (WithTop.coe_le_coe.2 le_top)) fun x hx => ?_
  have hF := (hZ' c hc).2 x hx
  exact ⟨ExplLift.dJ_ne_of_mem_Y 𝔇 hF.1, gradSq_ne_zero_of 𝔇 hF.1 (by rw [hF.2]; exact hs.2)⟩

end SemialgMoments.ArithVar.VarN.RayTop
