module

public import SemialgMoments.New.ArithVarNLerayFaces
public import SemialgMoments.New.ArithVarNLerayStokes
public import SemialgMoments.New.ArithVarNLerayTube
public import SemialgMoments.New.ArithVarNHyp

/-!
# `LerayHyp` from the topological tube hypothesis

`LerayHyp 𝔇` (the Leray tube sequence *and* the residue formula, paper Section 8.4) is split into
* a purely **topological** input, `TubeHyp 𝔇` (the exactness of the Leray tube sequence
  `H_q(F_s, F_s ∩ D) → H_p(Y ∖ F_s, D ∖ F_s) → H_p(Y, D)` at the middle term, for `s` off a
  finite set, in the form of an explicit chain decomposition: a relative boundary `Z` avoiding
  `F_{s'}` is, up to a boundary in `Y ∖ F_{s'}` and a chain in `D`, the Leray tube of radius `ε`
  around `F_{s'}` over a smooth family of relative fibre cycles, for `s'` near `s` and small
  `ε > 0`);
* the **analytic** part, proved here: chains in `D` have period `0` (`LerayFaces`), boundaries of
  chains in `Y ∖ F_{s'}` have period `0` at `s'` (Stokes, `LerayStokes`), the period of a tube
  is `-2πi` times the circle average of the fibre period (residue computation, `LerayTube`),
  and the circle average tends to the fibre period as `ε → 0`.

Main results:
* `afib_of_tubeDecomp`: one tube decomposition gives the `Afib` germ.
* `lerayHyp_of_tubeHyp : TubeHyp 𝔇 → LerayHyp 𝔇`.
* `tubeHyp_of_U_const`: `TubeHyp` holds when `U` is constant (non-vacuity, all dimensions).
-/

@[expose] public section
noncomputable section

open Filter Topology Metric Set MeasureTheory

namespace SemialgMoments.ArithVar.VarN

open CubeDatum LerayTube

/-- **The tube hypothesis** (topological Leray input). Off a finite set `E`, a chain `Z` in `Y`
avoiding the fibres near `s` which is a boundary relative to `D` in `Y` is, for every `s'` near
`s` and every small `ε > 0`, homologous in `(Y ∖ F_{s'}) ∪ D` to the Leray tube
`tube Φ s' ε = Σ_j n_j [(θ, x) ↦ Ψ_j(s' + ε e^{2πiθ}, x)]` over one smooth family `Φ` of relative
`q`-cycles of `(F_s, F_s ∩ D)`. -/
def TubeHyp (𝔇 : CubeDatum) : Prop :=
  ∃ E : Set ℂ, E.Finite ∧ ∀ s ∉ E, ∀ Z : Chain (𝔇.q + 1) 𝔇.N, SuppIn Z 𝔇.Y → 𝔇.Avoids Z s →
    (∃ (e : Chain (𝔇.q + 2) 𝔇.N) (d : Chain (𝔇.q + 1) 𝔇.N),
      SuppIn e 𝔇.Y ∧ SuppIn d 𝔇.D ∧ Z = bdry e + d) →
    ∃ Φ : 𝔇.FibFam s, ∀ᶠ s' in 𝓝 s, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∃ (e' : Chain (𝔇.q + 2) 𝔇.N) (d' : Chain (𝔇.q + 1) 𝔇.N),
        SuppIn e' (𝔇.Y \ 𝔇.F s') ∧ SuppIn d' 𝔇.D ∧ Z = tube 𝔇 Φ s' ε + bdry e' + d'

namespace LerayHypProof

variable {𝔇 : CubeDatum}

theorem relCycle_neg {q N : ℕ} {Z : Chain q N} {S : Set (Fin N → ℂ)} (h : RelCycle q Z S) :
    RelCycle q (-Z) S := by
  cases q with
  | zero => trivial
  | succ q =>
    intro c hc
    rw [map_neg, Finsupp.support_neg] at hc
    exact h c hc

/-- The fibre family with negated coefficients. -/
def negFam {s₀ : ℂ} (Φ : 𝔇.FibFam s₀) : 𝔇.FibFam s₀ where
  m := Φ.m
  coef := fun j => -Φ.coef j
  Ψ := Φ.Ψ
  smooth := Φ.smooth
  mem := Φ.mem
  cycle := Φ.cycle.mono fun s hs => by
    have : (∑ j, (-Φ.coef j) • Finsupp.single (Φ.Ψ j s) (1 : ℤ)) =
        -∑ j, Φ.coef j • Finsupp.single (Φ.Ψ j s) (1 : ℤ) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => neg_smul _ _
    rw [this]
    exact relCycle_neg hs

theorem fibPer_negFam {s₀ : ℂ} (Φ : 𝔇.FibFam s₀) (s : ℂ) :
    𝔇.fibPer (negFam Φ) s = -𝔇.fibPer Φ s := by
  simp only [CubeDatum.fibPer, negFam, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]
  rfl

theorem norm_circ_sub (s' : ℂ) (ε θ : ℝ) : ‖circ s' ε θ - s'‖ = |ε| := by
  have : (2 * Real.pi * Complex.I * (θ : ℂ)) = ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [circ, add_sub_cancel_left, norm_mul, this, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs]

/-- **One tube decomposition gives the residue formula.** -/
theorem afib_of_tubeDecomp {s : ℂ} {Z : Chain (𝔇.q + 1) 𝔇.N} (Φ : 𝔇.FibFam s)
    (hΦ : ∀ᶠ s' in 𝓝 s, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∃ (e' : Chain (𝔇.q + 2) 𝔇.N) (d' : Chain (𝔇.q + 1) 𝔇.N),
        SuppIn e' (𝔇.Y \ 𝔇.F s') ∧ SuppIn d' 𝔇.D ∧ Z = tube 𝔇 Φ s' ε + bdry e' + d') :
    𝔇.Afib s (𝔇.per Z) := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 Φ.mem
  refine ⟨negFam Φ, ?_⟩
  filter_upwards [hΦ, ball_mem_nhds s hr] with s' hs' hs'W
  have hW : ∀ s'' ∈ ball s r, ∀ j, ∀ x ∈ cube 𝔇.q, Φ.Ψ j s'' x ∈ 𝔇.F s'' :=
    fun s'' hs'' => hball s'' hs''
  have hδ : 0 < r - dist s' s := sub_pos.2 (mem_ball.1 hs'W)
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε < r - dist s' s :=
    (eventually_mem_nhdsWithin).and (nhdsWithin_le_nhds (Iio_mem_nhds hδ))
  -- the period equals `-2πi` times the circle average, for all small `ε > 0`
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      -(2 * Real.pi * Complex.I) * tubeAvg Φ s' ε = 𝔇.per Z s' := by
    filter_upwards [hs', hsmall] with ε hε hεs
    obtain ⟨e', d', he', hd', hZ⟩ := hε
    have hcirc : ∀ θ : ℝ, circ s' ε θ ∈ ball s r := fun θ => by
      rw [mem_ball]
      calc dist (circ s' ε θ) s ≤ dist (circ s' ε θ) s' + dist s' s := dist_triangle _ _ _
        _ = ε + dist s' s := by
          rw [dist_eq_norm, norm_circ_sub, abs_of_pos hεs.1]
        _ < r := by linarith [hεs.2]
    have hstokes : 𝔇.per (bdry e') s' = 0 := by
      refine LerayStokes.per_bdry_eq_zero 𝔇 e' s' fun c hc => ⟨(he' c hc).1, fun x hx => ?_⟩
      have h := (he' c hc).2 x hx
      exact ⟨h.1, fun hU => h.2 ⟨h.1, hU⟩⟩
    rw [hZ, LerayCalc.per_add, LerayCalc.per_add, hstokes,
      LerayFaces.per_eq_zero_of_suppIn_D 𝔇 d' hd' s',
      per_tube Φ isOpen_ball hW hεs.1.ne' hcirc, tubeAvg]
    ring
  -- let `ε → 0`
  have hlim : Tendsto (fun ε => -(2 * Real.pi * Complex.I) * tubeAvg Φ s' ε) (𝓝[>] (0 : ℝ))
      (𝓝 (-(2 * Real.pi * Complex.I) * 𝔇.fibPer Φ s')) := by
    rw [← tubeAvg_zero Φ s']
    exact ((continuous_const.mul (continuous_tubeAvg Φ s')).tendsto 0).mono_left
      nhdsWithin_le_nhds
  have hlim' : Tendsto (fun ε => -(2 * Real.pi * Complex.I) * tubeAvg Φ s' ε) (𝓝[>] (0 : ℝ))
      (𝓝 (𝔇.per Z s')) :=
    tendsto_const_nhds.congr' (hev.mono fun ε h => h.symm)
  have heq := tendsto_nhds_unique hlim' hlim
  rw [heq, fibPer_negFam]
  ring

end LerayHypProof

open LerayHypProof in
/-- **`LerayHyp` from the topological tube hypothesis.** -/
theorem lerayHyp_of_tubeHyp {𝔇 : CubeDatum} (h : TubeHyp 𝔇) : LerayHyp 𝔇 := by
  obtain ⟨E, hE, hT⟩ := h
  refine ⟨E, hE, fun s hs Z hZ hav hb => ?_⟩
  obtain ⟨Φ, hΦ⟩ := hT s hs Z hZ hav hb
  exact afib_of_tubeDecomp Φ hΦ

/-! ## Non-vacuity: constant `U` -/

namespace LerayHypProof

/-- The empty fibre family. -/
def emptyFam (𝔇 : CubeDatum) (s₀ : ℂ) : 𝔇.FibFam s₀ where
  m := 0
  coef := Fin.elim0
  Ψ := Fin.elim0
  smooth := fun j => Fin.elim0 j
  mem := Eventually.of_forall fun _ j => Fin.elim0 j
  cycle := Eventually.of_forall fun _ => by
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    cases h : 𝔇.q with
    | zero => trivial
    | succ q =>
      intro c hc
      simp at hc

theorem tube_emptyFam (𝔇 : CubeDatum) (s₀ s' : ℂ) (ε : ℝ) :
    tube 𝔇 (emptyFam 𝔇 s₀) s' ε = 0 := by
  unfold tube
  exact Finset.sum_eq_zero fun j _ => Fin.elim0 j

end LerayHypProof

open LerayHypProof in
/-- **Non-vacuity**: `TubeHyp` holds (with `E = {u₀}`) for every cube datum whose `U` is the
constant `u₀`: then `F_{s'} = ∅` for `s' ≠ u₀`, the tube is empty and `e' = e`, `d' = d`. -/
theorem tubeHyp_of_U_const (𝔇 : CubeDatum) (u₀ : ℂ) (hU : 𝔇.U = MvPolynomial.C u₀) :
    TubeHyp 𝔇 := by
  refine ⟨{u₀}, finite_singleton u₀, fun s hs Z _ _ ⟨e, d, he, hd, hZ⟩ => ?_⟩
  refine ⟨emptyFam 𝔇 s, ?_⟩
  have hne : ∀ᶠ s' in 𝓝 s, s' ≠ u₀ := continuousAt_id.eventually_ne hs
  filter_upwards [hne] with s' hs'
  refine Eventually.of_forall fun ε => ⟨e, d, fun c hc => ⟨(he c hc).1, fun x hx => ?_⟩, hd, ?_⟩
  · refine ⟨(he c hc).2 x hx, fun hF => hs' ?_⟩
    have : MvPolynomial.eval (c x) 𝔇.U = s' := hF.2
    rw [hU, MvPolynomial.eval_C] at this
    exact this.symm
  · rw [tube_emptyFam, zero_add, hZ]

end SemialgMoments.ArithVar.VarN
