module

public import SemialgMoments.New.ArithVarNHyp

/-!
# The line datum: a test case for the hypotheses of `New/ArithVarNHyp.lean`

`lineDatum`: `p = 1`, `Y = ℂ`, `U = z`, `b = 1`, `σ(x) = x` on `[0, 1]`.  Its period is
`∫_0^1 dx/(s - x) = log(s/(s-1))`, the fibres `F_s = {s}` are points, `D = {0, 1}`.
The checks of the hypotheses on this datum are in `New/ArithVarNLine*.lean`.
-/

@[expose] public section
noncomputable section

open Filter Topology Metric Set MeasureTheory Problem26

namespace SemialgMoments.ArithVar.VarN

theorem qbar_coeff_one (d : Fin 1 →₀ ℕ) : (1 : MvPolynomial (Fin 1) ℂ).coeff d ∈ KZ.Qbar := by
  classical
  by_cases h : d = 0
  · subst h; simp
  · simp [MvPolynomial.coeff_one, Ne.symm h]

theorem qbar_coeff_X (d : Fin 1 →₀ ℕ) :
    (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℂ).coeff d ∈ KZ.Qbar := by
  classical
  by_cases h : Finsupp.single 0 1 = d
  · simp [MvPolynomial.coeff_X, h]
  · simp [MvPolynomial.coeff_X, h]

/-- The line datum. -/
def lineDatum : CubeDatum where
  q := 0
  k := 0
  eqs := Fin.elim0
  h := (1 : MvPolynomial (Fin 1) ℂ)
  U := (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℂ)
  b := (1 : MvPolynomial (Fin 1) ℂ)
  etale := fun y _ _ => by simp
  σ := fun x _ => (x 0 : ℂ)
  σ_smooth := by
    refine contDiff_pi.2 fun _ => ?_
    exact Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ (0 : Fin 1))
  σ_mem := fun _ _ => ⟨fun i => Fin.elim0 i, by simp⟩
  σ_z := fun x _ i => by
    have : i = 0 := Fin.fin_one_eq_zero i
    subst this; rfl

theorem lineDatum_alg : CubeDatum.Alg (lineDatum) where
  qbar_eqs := fun i => Fin.elim0 i
  qbar_h := qbar_coeff_one
  qbar_U := qbar_coeff_X
  qbar_b := qbar_coeff_one


end SemialgMoments.ArithVar.VarN
