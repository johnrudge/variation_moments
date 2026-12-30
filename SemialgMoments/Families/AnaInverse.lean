module

public import SemialgMoments.Families.AnaFun

/-!
# Analytic inverses on the closed cube

If `Ψ` is analytic near the closed cube with invertible derivative there, and `Θ` is an inverse
of `Ψ` on the cube mapping it to itself, then `Θ` is continuous (compactness) and locally
analytic (inverse function theorem).
-/

@[expose] public section
noncomputable section

open Set Filter Topology Function
open scoped ContDiff
open OAI.NumberTheory.Transcendence Rect

namespace SemialgMoments.Ana

variable {N : ℕ}

/-- The inverse of a continuous bijection of the compact cube is continuous. -/
theorem continuousOn_inverse {Ψ Θ : BoxSpace N → BoxSpace N} (hΨc : ContinuousOn Ψ tile)
    (hΨt : MapsTo Ψ tile tile) (hΘt : MapsTo Θ tile tile) (hΨΘ : ∀ z ∈ tile, Ψ (Θ z) = z)
    (hΘΨ : ∀ x ∈ tile, Θ (Ψ x) = x) : ContinuousOn Θ tile := by
  haveI : CompactSpace (tile : Set (BoxSpace N)) := isCompact_iff_compactSpace.1 compact_tile
  let e : (tile : Set (BoxSpace N)) ≃ (tile : Set (BoxSpace N)) :=
    { toFun := fun x => ⟨Ψ x, hΨt x.2⟩
      invFun := fun z => ⟨Θ z, hΘt z.2⟩
      left_inv := fun x => Subtype.ext (hΘΨ x x.2)
      right_inv := fun z => Subtype.ext (hΨΘ z z.2) }
  have hec : Continuous e :=
    Continuous.subtype_mk (hΨc.comp_continuous continuous_subtype_val fun x => x.2) _
  let h := hec.homeoOfEquivCompactToT2
  have hc : Continuous fun z : (tile : Set (BoxSpace N)) => Θ z :=
    continuous_subtype_val.comp h.symm.continuous
  exact continuousOn_iff_continuous_domRestrict.2 hc

/-- **Local analyticity of the inverse.** -/
theorem anaL_inverse {Ψ Θ : BoxSpace N → BoxSpace N} {O : Set (BoxSpace N)}
    (hsub : tile ⊆ O) (hΨ : AnalyticOnNhd ℝ Ψ O)
    (hinv : ∀ x ∈ tile, ∃ f' : BoxSpace N ≃L[ℝ] BoxSpace N,
      HasFDerivAt Ψ (f' : BoxSpace N →L[ℝ] BoxSpace N) x)
    (hΘt : MapsTo Θ tile tile) (hΨΘ : ∀ z ∈ tile, Ψ (Θ z) = z) (hΘc : ContinuousOn Θ tile)
    (i : Fin N) : AnaL (fun z => Θ z i) := by
  intro q hq
  set p := Θ q
  have hp : p ∈ tile := hΘt hq
  have hf : ContDiffAt ℝ ω Ψ p := (hΨ p (hsub hp)).contDiffAt
  obtain ⟨f', hf'⟩ := hinv p hp
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  set h := hf.localInverse hf' hn
  have hΨp : Ψ p = q := hΨΘ q hq
  have ha : AnalyticAt ℝ h q := by
    have := (hf.to_localInverse hf' hn).analyticAt
    rwa [hΨp] at this
  have hleft := (hf.hasStrictFDerivAt' hf' hn).eventually_left_inverse
  have hT : Tendsto Θ (𝓝[tile] q) (𝓝 p) := hΘc q hq
  have hev : ∀ᶠ z in 𝓝[tile] q, Θ z = h z := by
    filter_upwards [hT.eventually hleft, self_mem_nhdsWithin] with z hz hzt
    rw [← hz, hΨΘ z hzt]; rfl
  refine ⟨fun z => h z i, ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) i).analyticAt _).comp ha, ?_⟩
  filter_upwards [hev] with z hz
  rw [hz]

end SemialgMoments.Ana
