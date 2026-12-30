module

public import SemialgMoments.New.ArithVarTwoFinal
public import SemialgMoments.New.ArithVarInclOneVar

/-!
# Checks on the hypothesis `Leray2`

* non-vacuity of the data shape: `FamOK`/`ChainOK` are satisfiable with a nonzero period
  (`example_period`: the curve `w = 0`, the form `dx`, the segment `[0, r]`, period `r`);
* cross-check: `Leray2 → VarInclusion 2`, consistent with the proven `VarInclusion 1`.
-/

@[expose] public section
noncomputable section

open Filter Topology Set Polynomial MeasureTheory unitInterval Problem26
open OAI.NumberTheory.Transcendence

namespace SemialgMoments.ArithVar.Two

open SemialgMoments.OneVar SemialgMoments.Monodromy SemialgMoments.ArithVar.Incl

theorem ev3_one (r : ℝ) (x w : ℂ) : ev3 1 r x w = 1 := by
  simp [ev3, spec3, spec]

theorem ev3_X (r : ℝ) (x w : ℂ) : ev3 X r x w = w := by
  simp [ev3, spec3, spec]

theorem bev_one (r x : ℂ) : bev 1 r x = 1 := by simp [bev]

theorem bev_X (r x : ℂ) : bev X r x = x := by simp [bev]

theorem bev_X_sub (r x : ℂ) : bev (X - C X) r x = x - r := by simp [bev]

theorem regular_X (r : ℝ) (x : ℂ) : x ∈ Regular (spec3 (X : KZ.Qbar[X][X][X]) r) := by
  have e : spec3 (X : KZ.Qbar[X][X][X]) r = X := by simp [spec3]
  rw [e]
  refine ⟨by simp, ?_⟩
  simpa [spec] using separable_X

/-- The example chain: the segment from `0` to `r` on the curve `w = 0`. -/
def exChain (r : ℝ) (τ : I) : ℂ × ℂ := (((τ : ℝ) * r : ℝ), 0)

theorem example_famOK : FamOK X 1 1 1 := by
  intro r _
  refine ⟨?_, fun x _ => ⟨regular_X r x, fun w _ => by rw [ev3_one]; exact one_ne_zero⟩⟩
  simp [specR]

theorem example_chainOK : ChainOK X 1 X (X - C X) 1 exChain := by
  refine ⟨?_, fun r _ τ => ⟨by simp [exChain, ev3_X], by rw [bev_one]; exact one_ne_zero⟩,
    X_ne_zero, ?_, fun r _ => ⟨?_, ?_⟩⟩
  · unfold exChain
    fun_prop
  · intro h
    have := congrArg (fun p => p.coeff 1) h
    simp at this
  · simp [exChain, bev_X]
  · simp [exChain, bev_X_sub]

/-- **Non-vacuity:** the period of `dx` along the segment `[0, r]` of the curve `w = 0` is `r`. -/
theorem example_period (r : ℝ) :
    per (spec3 X r) (Rfun 1 1 r) (exChain r) = r := by
  have hR : ∀ x w, Rfun 1 1 r x w = 1 := fun x w => by simp [Rfun, ev3_one]
  have hder : ∀ τ : ℝ, HasDerivAt (fun τ : ℝ => ((τ * r : ℝ) : ℂ)) (r : ℂ) τ := fun τ => by
    have := ((hasDerivAt_id τ).mul_const r).ofReal_comp
    simpa using this
  have hdf : deriv (fun τ : ℝ => ((τ * r : ℝ) : ℂ)) = fun _ => (r : ℂ) :=
    funext fun τ => (hder τ).deriv
  rw [per_eq_integral (fun τ : ℝ => ((τ * r : ℝ) : ℂ)) (fun _ => 0) (exChain r) (fun t => rfl)
    (by unfold exChain; fun_prop)
    (fun t => ⟨regular_X r _, by simp [exChain, spec3, spec]⟩)
    (fun t => by simp only [hR]; exact analyticAt_const) ∅
    (fun τ _ _ => by rw [hdf]; exact hder τ)
    (by rw [hdf]; simp only [hR]; exact intervalIntegrable_const)]
  rw [hdf]
  simp only [hR, one_mul, intervalIntegral.integral_const]
  simp

/-- The example data satisfy the shape of the conclusion of `Leray2` for the function
`Δ r = 2πi r`, which is therefore in `2πi · ℐ_1` (unconditionally). -/
theorem example_inTwoPiI : InTwoPiI 2 (fun r => 2 * Real.pi * Complex.I * r) := by
  refine inTwoPiI_two_of_periods (P := X) (N := 1) (D := 1) (B := 1) (m := 1) (fun _ => 1)
    (c := fun _ => exChain) (E₀ := fun _ => X) (E₁ := fun _ => X - C X) one_pos example_famOK
    (fun _ => example_chainOK) fun r _ => ?_
  simp [perSum, example_period]

/-- Cross-check: `Leray2` gives `VarInclusion 2`, and `VarInclusion 1` holds unconditionally. -/
theorem leray2_crossCheck (hL : Leray2) : VarInclusion 2 ∧ VarInclusion 1 :=
  ⟨varInclusion_two_of_leray2 hL, varInclusion_one⟩

end SemialgMoments.ArithVar.Two
