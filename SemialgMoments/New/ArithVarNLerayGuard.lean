module

public import SemialgMoments.New.ArithVarNLerayHyp
public import SemialgMoments.New.ArithVarNLineGuard
public import SemialgMoments.New.ArithVarNLineLeray

/-!
# Checks for `TubeHyp`, and the main theorem with `TubeHyp` in place of `LerayHyp`

* `not_tubeHypNoBdry_line` (**guard**): `TubeHyp` without its boundary condition `Z = ∂e + d`
  is false, already for the line datum: via the proved reduction `afib_of_tubeDecomp` it would
  make the period of the standard cube a fibre-period germ far out, contradicting
  `not_afib_line_σc`.
* `constLine`, `tubeHyp_constLine`, `lerayHyp_constLine` (**non-vacuity**): a cube datum with
  constant `U` satisfies `TubeHyp` (and hence `LerayHyp`); see `tubeHyp_of_U_const` for all
  dimensions.
* `varInclusion_all_of_tubeHyp`: `∀ n, VarInclusion n` from `LiftHyp`, `LocSysHyp`, `TubeHyp`,
  `TransportHyp`.
-/

@[expose] public section
noncomputable section

open Filter Topology Metric Set MeasureTheory

namespace SemialgMoments.ArithVar.VarN

open CubeDatum LerayTube LerayHypProof

/-- `TubeHyp` with the boundary condition `Z = ∂e + d` dropped. -/
def TubeHypNoBdry (𝔇 : CubeDatum) : Prop :=
  ∃ E : Set ℂ, E.Finite ∧ ∀ s ∉ E, ∀ Z : Chain (𝔇.q + 1) 𝔇.N, SuppIn Z 𝔇.Y → 𝔇.Avoids Z s →
    ∃ Φ : 𝔇.FibFam s, ∀ᶠ s' in 𝓝 s, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∃ (e' : Chain (𝔇.q + 2) 𝔇.N) (d' : Chain (𝔇.q + 1) 𝔇.N),
        SuppIn e' (𝔇.Y \ 𝔇.F s') ∧ SuppIn d' 𝔇.D ∧ Z = tube 𝔇 Φ s' ε + bdry e' + d'

theorem suppIn_line_σc : SuppIn lineDatum.σc lineDatum.Y := by
  intro c hc
  have : c = lineDatum.σ := by
    simpa [CubeDatum.σc] using Finsupp.support_single_subset hc
  subst this
  exact ⟨lineDatum.σ_smooth, fun x _ => LineLeray.line_Y _⟩

theorem avoids_line_σc {s : ℂ} (hs : 2 < ‖s‖) : lineDatum.Avoids lineDatum.σc s := by
  have hev : ∀ᶠ s' in 𝓝 s, 1 < ‖s'‖ :=
    continuousAt_const.eventually_lt continuous_norm.continuousAt (by linarith : (1 : ℝ) < ‖s‖)
  filter_upwards [hev] with s' hs' c hc x hx
  have : c = lineDatum.σ := by
    simpa [CubeDatum.σc] using Finsupp.support_single_subset hc
  subst this
  intro h
  have hval : MvPolynomial.eval (lineDatum.σ x) lineDatum.U = (x 0 : ℂ) := by
    have hX : MvPolynomial.eval (lineDatum.σ x : Fin 1 → ℂ)
        (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℂ) = lineDatum.σ x 0 := MvPolynomial.eval_X _
    exact hX
  rw [hval] at h
  have h0 : 0 ≤ x 0 := hx.1 0
  have h1 : x 0 ≤ 1 := hx.2 0
  have : ‖s'‖ ≤ 1 := by
    rw [← h, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]; exact h1
  linarith

/-- **Guard**: `TubeHyp` without the boundary condition fails for the line datum. -/
theorem not_tubeHypNoBdry_line : ¬ TubeHypNoBdry lineDatum := by
  rintro ⟨E, hE, hT⟩
  have hinj : Function.Injective fun n : ℕ => (n : ℂ) + 3 := fun a b h => by
    simpa using h
  obtain ⟨n, hn⟩ := (hE.preimage hinj.injOn).exists_notMem
  set s : ℂ := (n : ℂ) + 3 with hsdef
  have hs : 2 < ‖s‖ := by
    have : s = ((n + 3 : ℝ) : ℂ) := by rw [hsdef]; push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  obtain ⟨Φ, hΦ⟩ := hT s hn lineDatum.σc suppIn_line_σc (avoids_line_σc hs)
  exact not_afib_line_σc hs (afib_of_tubeDecomp Φ hΦ)

/-- A cube datum with constant `U` (the line with `U = 0`). -/
def constLine : CubeDatum where
  q := 0
  k := 0
  eqs := Fin.elim0
  h := (1 : MvPolynomial (Fin 1) ℂ)
  U := (0 : MvPolynomial (Fin 1) ℂ)
  b := (1 : MvPolynomial (Fin 1) ℂ)
  etale := fun y _ _ => by simp
  σ := fun x _ => (x 0 : ℂ)
  σ_smooth := lineDatum.σ_smooth
  σ_mem := fun _ _ => ⟨fun i => Fin.elim0 i, by simp⟩
  σ_z := lineDatum.σ_z

theorem constLine_alg : CubeDatum.Alg (constLine) where
  qbar_eqs := fun i => Fin.elim0 i
  qbar_h := qbar_coeff_one
  qbar_U := fun _ => zero_mem Problem26.KZ.Qbar
  qbar_b := qbar_coeff_one


theorem tubeHyp_constLine : TubeHyp constLine := tubeHyp_of_U_const constLine 0 MvPolynomial.C_0.symm

theorem lerayHyp_constLine : LerayHyp constLine := lerayHyp_of_tubeHyp tubeHyp_constLine

/-- **The main theorem with `TubeHyp` in place of `LerayHyp`.** -/
theorem varInclusion_all_of_tubeHyp (hL : ∀ n, LiftHyp n)
    (hLoc : ∀ 𝔇 : CubeDatum, LocSysHyp 𝔇) (hTube : ∀ 𝔇 : CubeDatum, TubeHyp 𝔇)
    (hT : ∀ n, TransportHyp n) : ∀ n, VarInclusion n :=
  varInclusion_all_of_hyps hL hLoc (fun 𝔇 => lerayHyp_of_tubeHyp (hTube 𝔇)) hT

end SemialgMoments.ArithVar.VarN
