module

public import SemialgMoments.New.ArithVarNDefs

/-!
# `VarInclusion n`: the classical inputs, as narrow hypotheses

The four inputs of the paper's proof of `𝒱_n ⊆ 2πi ℐ_{n-1}` (paper, Sections 8 and 9), stated for
the concrete objects of `New/ArithVarNDefs.lean`.  Everything else (paths through singular points,
the passage `t ↔ s = 1/t`, sums over the pieces, the comparison of the two branches, the ray) is
proved in `New/ArithVarNMain.lean`.

* `LiftHyp n` (paper: rectilinearisation + Lemma lift, Sections 8.1–8.2): near `t = 0`, the moment
  series of a presentation of dimension `≤ n` is a rational function plus `Σ_j t⁻¹ ∫_{σ_j} ω_{1/t}`
  for finitely many cube data of dimension `≤ n`.
* `LocSysHyp 𝔇` (paper: Section 8.3, local triviality of `U : (Y, D) → ℂ` off a finite set `E₀`, and
  the Proposition continuation): the period germs `Bper 𝔇` form a local system on `ℂ ∖ E` for a
  finite `E`.
* `LerayHyp 𝔇` (paper: the Leray tube sequence and the residue formula, Section 8.4): off a finite
  set, the period of a chain in `Y ∖ F_s` which is a boundary relative to `D` in `Y` is `2πi` times
  a fibre period.
* `TransportHyp n` (paper: transport lemma and Corollary rays, Section 9): a function analytic along
  the ray `(0, x₁]` which near `x₁` is `Σ_j t⁻¹ a_j(1/t)` with `a_j` fibre-period germs of cube data
  of dimension `≤ n` is in `2πi ℐ_{n-1}` near `0+`.
-/

@[expose] public section
noncomputable section

open Filter Topology Metric Set MeasureTheory Problem26

namespace SemialgMoments.ArithVar.VarN

open CubeDatum

/-- **Lift** (rectilinearisation + Lemma lift). -/
def LiftHyp (n : ℕ) : Prop :=
  ∀ M : ℕ → ℂ, HasPres n M →
    ∃ (J : ℕ) (𝔇 : Fin J → CubeDatum) (Pn Pd : Polynomial ℂ), Pd ≠ 0 ∧
      (∀ j, (𝔇 j).q + 1 ≤ n) ∧ (∀ j, (𝔇 j).Alg) ∧
      ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∑' m, M m * t ^ m =
        Pn.eval t / Pd.eval t + ∑ j, t⁻¹ * (𝔇 j).per (𝔇 j).σc t⁻¹

/-- **Local system** (local triviality off a finite set + Proposition continuation). -/
def LocSysHyp (𝔇 : CubeDatum) : Prop :=
  ∃ E : Set ℂ, E.Finite ∧ BranchSys Eᶜ 𝔇.Bper

/-- **Leray** (tube sequence + residue formula). -/
def LerayHyp (𝔇 : CubeDatum) : Prop :=
  ∃ E : Set ℂ, E.Finite ∧ ∀ s ∉ E, ∀ Z : Chain (𝔇.q + 1) 𝔇.N, SuppIn Z 𝔇.Y → 𝔇.Avoids Z s →
    (∃ (e : Chain (𝔇.q + 2) 𝔇.N) (d : Chain (𝔇.q + 1) 𝔇.N),
      SuppIn e 𝔇.Y ∧ SuppIn d 𝔇.D ∧ Z = bdry e + d) →
    𝔇.Afib s (𝔇.per Z)

/-- **Transport along the ray** (transport lemma + Corollary rays). -/
def TransportHyp (n : ℕ) : Prop :=
  ∀ (J : ℕ) (𝔇 : Fin J → CubeDatum), (∀ j, (𝔇 j).q + 1 ≤ n) → (∀ j, (𝔇 j).Alg) →
    ∃ E : Set ℂ, E.Finite ∧ ∀ (x₁ : ℝ) (g : ℂ → ℂ) (a : Fin J → ℂ → ℂ), 0 < x₁ →
      ((x₁ : ℂ)⁻¹ ∉ E) → (∀ j, (𝔇 j).Afib (x₁ : ℂ)⁻¹ (a j)) →
      g =ᶠ[𝓝 (x₁ : ℂ)] (fun z => ∑ j, z⁻¹ * a j z⁻¹) →
      (∀ x : ℝ, 0 < x → x ≤ x₁ → AnalyticAt ℂ g x) → InTwoPiI n fun r => g r

end SemialgMoments.ArithVar.VarN
