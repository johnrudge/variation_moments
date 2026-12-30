module

public import SemialgMoments.Families.TriChart2

/-!
# Triangulation up to subdivision

**`triHypS`**: `TriHypSK kp 𝔇` holds. Off the finite set of `face_collapse`, a smooth relative cycle
`Z'` of `(F_s, D ∩ F_s)`, `s = 1/r`, is face-adapted homologous to `Z₁` with grid face-adapted
boundary (level `k`); `Z₁` lies in a compact piece `SC 𝔇 r M`, which has a semialgebraic chart from
a triangulation (`exists_chart`); simplicial approximation (`approx_chart`) gives `Z₃`, and
`Sd^k Z₃` is the required face-adapted semialgebraic relative cycle.

**`varInclusion_all_of_core_tri`**: the variation inclusion from Lemma lift, the tube decomposition,
Ohmoto–Shiota `C¹`-ization and the single-chain core of the pairing.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Geo.SA

namespace SemialgMoments.ArithVar.VarN.RayTop

variable {kp : Set ℝ}

open CubeDatum TrivChains TrivHyp

variable {𝔇 : CubeDatum} [𝔇.CoeffK kp]

theorem sa_cell {q : ℕ} (k : ℕ) (j : Fin q → ℕ) : SA kp (cell k j) := by
  unfold cell; sadef

theorem bdryInFaces_Sd_iter {q k : ℕ} {Z : Chain q 𝔇.N} (hg : BdryGrid 𝔇 k q Z) :
    BdryInFaces 𝔇 q (Sd^[k] Z) := by
  cases q with
  | zero => trivial
  | succ p =>
    intro c hc
    rw [bdry_Sd_iter] at hc
    obtain ⟨c₀, hc₀, j, hj, rfl⟩ := mem_support_Sd_iter k hc
    exact hg c₀ hc₀ j hj

/-- Simplicial approximation through a chart, with no assumption on the vertex set. -/
theorem approx_chart' {S : Set (Fin 𝔇.N → ℂ)} {V : Type} [Fintype V] {kp : Set ℝ} (C : Chart 𝔇 S V kp) {s : ℂ}
    (hSF : S ⊆ 𝔇.F s) {q : ℕ} {Z₁ : Chain q 𝔇.N} (hZ : SuppIn Z₁ S)
    (hZr : RelCycle q Z₁ (𝔇.D ∩ 𝔇.F s)) {k : ℕ} (hg : BdryGrid 𝔇 k q Z₁) :
    ∃ Z₃ : Chain q 𝔇.N, (∀ c ∈ Z₃.support, SA kp c) ∧ RelCycC q Z₃ (𝔇.F s) (𝔇.D ∩ 𝔇.F s) ∧
      BdryGrid 𝔇 k q Z₃ ∧ HomCFK 𝔇 k (𝔇.F s) (𝔇.D ∩ 𝔇.F s) Z₁ Z₃ := by
  by_cases hne : Nonempty V
  · exact approx_chart C hSF hZ hZr hg
  · have hZ0 : Z₁ = 0 := by
      by_contra h
      obtain ⟨c, hc⟩ := Finsupp.support_nonempty_iff.2 h
      have hy := (hZ c hc).2 0 ⟨le_rfl, fun _ => zero_le_one⟩
      obtain ⟨-, h1⟩ := C.simplex _ hy
      rw [not_nonempty_iff] at hne
      simp at h1
    subst hZ0
    refine ⟨0, by simp, ?_, ?_, ⟨0, 0, suppInC_zero _, suppInC_zero _, fun c hc => by simp at hc,
      by simp⟩⟩
    · cases q with
      | zero => exact suppInC_zero _
      | succ p => exact ⟨suppInC_zero _, by rw [map_zero]; exact suppInC_zero _⟩
    · cases q with
      | zero => trivial
      | succ p => intro c hc; simp at hc

variable (𝔇) in
/-- **Triangulation up to subdivision.** -/
theorem triHypS : TriHypSK kp 𝔇 := by
  obtain ⟨E, hE, hcol⟩ := face_collapse 𝔇
  refine ⟨E, hE, fun r hr hs Z' hZ' hZ'r => ?_⟩
  obtain ⟨Z₁, k, hZ₁, hZ₁r, hg, hhom⟩ := hcol _ hs Z' hZ' hZ'r
  obtain ⟨M, hM⟩ := exists_SC hr (isCompact_chainImg (suppInC_of_suppIn hZ₁))
    (chainImg_sub (suppInC_of_suppIn hZ₁))
  have hZS : SuppIn Z₁ (SC 𝔇 r M) := fun c hc =>
    ⟨(hZ₁ c hc).1, fun x hx => hM (mem_chainImg hc hx)⟩
  obtain ⟨V, hV, ⟨C⟩⟩ := exists_chart 𝔇 (kp := kp) r M
  obtain ⟨Z₃, hsa, hrel, hg3, hK⟩ := approx_chart' C (SC_sub_F hr M) hZS hZ₁r hg
  refine ⟨Sd^[k] Z₃, relCycC_Sd_iter k hrel, fun c hc => ?_, bdryInFaces_Sd_iter hg3,
    ⟨k, ((hhom.Sd_iter k).trans hK.toHomCF_Sd).symm⟩⟩
  obtain ⟨c₀, hc₀, j, -, rfl⟩ := mem_support_Sd_iter k hc
  exact (hsa c₀ hc₀).comp (sa_cell k j)

/-- **The variation inclusion** from Lemma lift, the tube decomposition, Ohmoto–Shiota
`C¹`-ization and the single-chain core of the pairing. -/
theorem varInclusion_all_of_core_tri (hL : ∀ n, LiftHyp n) (hTube : ∀ 𝔇 : CubeDatum, TubeHypAt 𝔇)
    (hOS : ∀ q N, OSCubeHyp q N) (hC : ∀ 𝔇 : CubeDatum, CoreHyp 𝔇) : ∀ n, VarInclusion n :=
  varInclusion_all_of_coreS hL hTube hOS hC fun 𝔇 h𝔇 => haveI := h𝔇.coeffK; triHypS 𝔇

end SemialgMoments.ArithVar.VarN.RayTop
