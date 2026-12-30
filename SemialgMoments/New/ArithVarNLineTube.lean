module

public import SemialgMoments.New.ArithVarNLineTubeChains
public import SemialgMoments.New.ArithVarNLerayHyp

/-!
# `TubeHyp lineDatum`: non-vacuity of the tube hypothesis with non-empty fibres

For the line datum (`Y = ℂ`, `U = z`, `b = 1`, `D = {0, 1}`, fibres `F_s = {s}`) the tube
hypothesis holds with exceptional set `E = ∅` (`tubeHyp_line`).

Given `Z = ∂e + d` avoiding the fibres near `s`: `∂Z = 0`, so by `LineTube.decomp`, for every `s'`
near `s` and every `ε > 0`, `Z = n • [circle of radius ε around s'] + ∂e' + d'` with `e'` avoiding
`s'` and `d'` in `D`.  The circle is the Leray tube of the constant fibre family `Ψ(s) = s` with
coefficient `n` (`tube_lineFib`).  The integer `n` does not depend on `s'`: comparing periods
(Stokes, faces, residue) gives `per Z s' = -2πi n`, and `per Z` is the constant `2πi n₀` near `s`.
-/

@[expose] public section
noncomputable section

open Filter Topology Metric Set MeasureTheory

namespace SemialgMoments.ArithVar.VarN

namespace LineTube

open CubeDatum LerayTube

/-- The Leray tube of the constant fibre family is a multiple of the circle. -/
theorem tube_lineFib (s₀ s' : ℂ) (ε : ℝ) (n : ℤ) :
    tube lineDatum (LineLeray.lineFib s₀ n) s' ε = n • pc (circ s' ε) := by
  show ∑ _j : Fin 1, n • Finsupp.single (tubeCube lineDatum (fun s _ _ => s) s' ε) 1 = _
  rw [Fin.sum_univ_one]
  rfl

/-- The period of the tube of the constant fibre family at its centre. -/
theorem per_tube_lineFib (s₀ s' : ℂ) {ε : ℝ} (hε : ε ≠ 0) (n : ℤ) :
    lineDatum.per (tube lineDatum (LineLeray.lineFib s₀ n) s' ε) s' =
      -(2 * Real.pi * Complex.I) * n := by
  rw [per_tube (LineLeray.lineFib s₀ n) isOpen_univ
    (fun s'' _ _ _ _ => (LineLeray.line_F _ _).2 rfl) hε (fun _ => mem_univ _)]
  simp [LineLeray.fibPer_lineFib]

/-- `Z = ∂e + d` with `d` in `D` is a cycle. -/
theorem bdry_eq_zero_line (Z : Chain 1 1) (e : Chain 2 1) (d : Chain 1 1)
    (hd : SuppIn d lineDatum.D) (hZ : Z = bdry e + d) : bdry Z = 0 := by
  have hd' : ∀ c ∈ d.support, Continuous c ∧ ∀ x ∈ cube 1, c x 0 = 0 ∨ c x 0 = 1 :=
    fun c hc => ⟨(hd c hc).1.continuous, fun x hx => (LineLeray.line_D _).1 ((hd c hc).2 x hx)⟩
  rw [hZ, map_add, LineLeray.bdry_bdry_two, LineLeray.bdry_eq_zero_of_const d hd', add_zero]

/-- The period of a tube decomposition at the centre. -/
theorem per_decomp (s₀ s' : ℂ) {ε : ℝ} (hε : ε ≠ 0) (n : ℤ)
    (e' : Chain (lineDatum.q + 2) lineDatum.N) (d' : Chain (lineDatum.q + 1) lineDatum.N)
    (he' : SuppIn e' (lineDatum.Y \ lineDatum.F s')) (hd' : SuppIn d' lineDatum.D) :
    lineDatum.per (tube lineDatum (LineLeray.lineFib s₀ n) s' ε + bdry e' + d') s' =
      -(2 * Real.pi * Complex.I) * n := by
  have hst : lineDatum.per (bdry e') s' = 0 := by
    refine LerayStokes.per_bdry_eq_zero lineDatum e' s' fun c hc =>
      ⟨(he' c hc).1, fun x hx => ⟨((he' c hc).2 x hx).1, fun hU => ?_⟩⟩
    exact ((he' c hc).2 x hx).2 ⟨((he' c hc).2 x hx).1, hU⟩
  rw [LerayCalc.per_add, LerayCalc.per_add, per_tube_lineFib s₀ s' hε n, hst,
    LerayFaces.per_eq_zero_of_suppIn_D lineDatum d' hd' s']
  ring

end LineTube

open LineTube in
/-- **`TubeHyp` for the line datum**, with `E = ∅`: the tube hypothesis holds for a datum with
non-empty fibres (non-vacuity beyond the constant-`U` case `tubeHyp_of_U_const`). -/
theorem tubeHyp_line : TubeHyp lineDatum := by
  refine ⟨∅, finite_empty, fun s _ Z hZ hav ⟨e, d, _, hd, hZed⟩ => ?_⟩
  have hsm : ∀ c ∈ Z.support, ContDiff ℝ (⊤ : ℕ∞) c := fun c hc => (hZ c hc).1
  have hav' := (LineLS.avoids_iff Z s).1 hav
  have hb : bdry (Z : Chain 1 1) = 0 := bdry_eq_zero_line Z e d hd hZed
  obtain ⟨n0, hn0⟩ := LineLeray.per_line_eventually_const Z s hsm hav' hb
  refine ⟨LineLeray.lineFib s (-n0), ?_⟩
  filter_upwards [hn0, hav'] with s' hper hs'
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  obtain ⟨n, e', d', he', hd'', hZ'⟩ := decomp hε.ne' (fun c hc => ⟨hsm c hc, hs' c hc⟩) hb
  have he'Y : SuppIn e' (lineDatum.Y \ lineDatum.F s') := fun c hc =>
    ⟨(he' c hc).1, fun x hx => ⟨LineLeray.line_Y _,
      fun hF => (he' c hc).2 x hx ((LineLeray.line_F _ _).1 hF)⟩⟩
  rw [← tube_lineFib s s' ε n] at hZ'
  have hpd : lineDatum.per Z s' = -(2 * Real.pi * Complex.I) * n := by
    rw [hZ']
    exact per_decomp s s' hε.ne' n e' d' he'Y hd''
  have hn : n = -n0 := by
    have h1 : -(2 * Real.pi * Complex.I) * (n : ℂ) = (n0 : ℂ) * (2 * Real.pi * Complex.I) :=
      hpd.symm.trans hper
    have h2 : (2 * Real.pi * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have h3 : (n : ℂ) = ((-n0 : ℤ) : ℂ) := by
      push_cast
      apply mul_left_cancel₀ h2
      linear_combination -h1
    exact_mod_cast h3
  subst hn
  exact ⟨e', d', he'Y, hd'', hZ'⟩

/-- Consistency check: `LerayHyp lineDatum` again, now through the tube hypothesis. -/
theorem lerayHyp_line_of_tube : LerayHyp lineDatum := lerayHyp_of_tubeHyp tubeHyp_line

end SemialgMoments.ArithVar.VarN
