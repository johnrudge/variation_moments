module

public import SemialgMoments.Families.CoreProof

/-!
# The tube decomposition up to period-null chains

`TubeHypAtW 𝔇` weakens `TubeHypAt 𝔇`: the decomposition `Z = tube Φ s ε + ∂e' + d' + z` may carry
an extra chain `z` whose period vanishes near `s`. Only periods enter the residue formula, so
`lerayHyp_of_tubeHypAtW` goes through unchanged, and the remainder absorbs degenerate cubes and
subdivisions (`per (Sd Z) = per Z`), which a chain-level proof of the tube sequence produces.

**`varInclusion_all_of_lift_tubeW`**: `∀ n, VarInclusion n` from `LiftHyp` and `TubeHypAtW`.
-/

@[expose] public section
noncomputable section

open Filter Topology Metric Set MeasureTheory

namespace SemialgMoments.ArithVar.VarN

variable {kp : Set ℝ}

open CubeDatum LerayTube LerayHypProof FibLoc TubeTriv

/-- **Leray tube exactness at one regular fibre, up to period-null chains.** -/
def TubeHypAtW (𝔇 : CubeDatum) : Prop :=
  ∃ E : Set ℂ, E.Finite ∧ ∀ s ∉ E, ∀ Z : Chain (𝔇.q + 1) 𝔇.N, SuppIn Z 𝔇.Y → 𝔇.Avoids Z s →
    (∃ (e : Chain (𝔇.q + 2) 𝔇.N) (d : Chain (𝔇.q + 1) 𝔇.N),
      SuppIn e 𝔇.Y ∧ SuppIn d 𝔇.D ∧ Z = bdry e + d) →
    ∃ (Φ : 𝔇.FibFam s) (ε : ℝ), 0 < ε ∧
      (∀ w ∈ closedBall s ε, (∀ j, ∀ x ∈ cube 𝔇.q, Φ.Ψ j w x ∈ 𝔇.F w) ∧
        RelCycle 𝔇.q (∑ j, Φ.coef j • Finsupp.single (Φ.Ψ j w) (1 : ℤ)) (𝔇.D ∩ 𝔇.F w)) ∧
      ∃ (e' : Chain (𝔇.q + 2) 𝔇.N) (d' z : Chain (𝔇.q + 1) 𝔇.N),
        SuppIn e' (𝔇.Y \ 𝔇.F s) ∧ SuppIn d' 𝔇.D ∧ (∀ᶠ s' in 𝓝 s, 𝔇.per z s' = 0) ∧
        Z = tube 𝔇 Φ s ε + bdry e' + d' + z

theorem tubeHypAtW_of_tubeHypAt {𝔇 : CubeDatum} (h : TubeHypAt 𝔇) : TubeHypAtW 𝔇 := by
  obtain ⟨E, hE, hT⟩ := h
  refine ⟨E, hE, fun s hs Z hZ hav hb => ?_⟩
  obtain ⟨Φ, ε, hε, hgood, e', d', he', hd', hZe⟩ := hT s hs Z hZ hav hb
  exact ⟨Φ, ε, hε, hgood, e', d', 0, he', hd', Eventually.of_forall fun s' => by
    simp [CubeDatum.per], by rw [hZe, add_zero]⟩

theorem per_add' {𝔇 : CubeDatum} (Z Z' : Chain (𝔇.q + 1) 𝔇.N) (s : ℂ) :
    𝔇.per (Z + Z') s = 𝔇.per Z s + 𝔇.per Z' s :=
  LerayCalc.per_add 𝔇 Z Z' s

/-- **`LerayHyp` from the weak tube decomposition.** -/
theorem lerayHyp_of_tubeHypAtW {𝔇 : CubeDatum} (h : TubeHypAtW 𝔇) : LerayHyp 𝔇 := by
  obtain ⟨E, hE, hT⟩ := h
  refine ⟨E, hE, fun s hs Z hZ hav hb => ?_⟩
  obtain ⟨Φ, ε, hε, hgood, e', d', z, he', hd', hz, hZe⟩ := hT s hs Z hZ hav hb
  obtain ⟨Φ', hΦ'⟩ := afib_of_tubeDecompAt (Z := tube 𝔇 Φ s ε + bdry e' + d') Φ hε hgood he' hd'
    rfl
  refine ⟨Φ', ?_⟩
  filter_upwards [hΦ', hz] with s' h1 h2
  rw [hZe, per_add', h2, add_zero]
  exact h1

/-- **`∀ n, VarInclusion n`** from Lemma lift and the weak tube decomposition. -/
theorem varInclusion_all_of_lift_tubeW (hL : ∀ n, LiftHyp n)
    (hTube : ∀ 𝔇 : CubeDatum, TubeHypAtW 𝔇) : ∀ n, VarInclusion n :=
  varInclusion_all_of_hyps hL (fun 𝔇 => TrivHyp.locSysHyp_of_locTriv (WKOS.locTrivHyp 𝔇))
    (fun 𝔇 => lerayHyp_of_tubeHypAtW (hTube 𝔇))
    (fun _ => transportHyp_of_fib (fun 𝔇 _ => fibLocSysHyp_of_locTriv (WKOS.locTrivHyp 𝔇))
      fun 𝔇 h𝔇 _ => by
      rcases Nat.eq_zero_or_pos 𝔇.q with h0 | h0
      · exact rayFibHyp_of_q_zero 𝔇 h𝔇 h0
      · haveI := h𝔇.coeffK
        exact rayFibHyp_of_cube' (RayTop.rayCubeHyp_of_compS 𝔇
          (RayTop.chainCompHypS_of_core 𝔇 (RayTop.coreHyp 𝔇) (RayTop.triHypS 𝔇))))

end SemialgMoments.ArithVar.VarN
