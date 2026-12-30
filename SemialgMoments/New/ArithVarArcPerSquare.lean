module

public import SemialgMoments.New.ArithVarArcPerOneVar
public import SemialgMoments.MatrixPair

/-!
# `ArcPerDecomp` for a complex observable with two-dimensional image

The pair `(u, 1_{[0,1]²})` with the complex observable `u(x, y) = x + i y` on the unit square:
its value distribution is the area measure of the square `[0,1] + i[0,1] ⊆ ℂ` (two-dimensional
image, `image_square`).  It is a planar term (`planarTerm_square`), so by the Green reduction
(`Planar.planarTerm_rep`) and `arcPerDecomp_of_le_one` it has an arc–period decomposition
(`arcPerDecomp_square`).

Mathematically: `Σ_m M_m t^m = ∫∫_Q dA(u)/(1 - t u)`, and for `|t| < 1/√2` (so that `1/t ∉ Q`)
Green's formula turns this into `(1/2i) ∮_{∂Q} ū du/(1 - t u)`, a sum of four Cauchy-type
transforms along the sides with the holomorphic densities `S(u) φ'/(2i)` (`S` = the Schwarz
function of the side: `ū = u, 2 - u, u - 2i, -u`); their jumps `π S(u)` give
`t⁻¹ g(t⁻¹) ∈ ℤ-span{π t⁻², 2π t⁻¹, 2πi t⁻¹}`, which are `2πi ×` periods of `dx` to algebraic end
points.  The area density never has to be continued: only the germ at `t = 0` is constrained.
-/

@[expose] public section
noncomputable section

open Filter Topology Set Polynomial MeasureTheory Problem26
open OAI.NumberTheory.Transcendence

namespace SemialgMoments.ArithVar.ArcPer

open SemialgMoments.ArithVar.Leray

/-- The observable `x + i y`. -/
def uSq (v : Fin 2 → ℝ) : ℂ := (v 0 : ℂ) + Complex.I * (v 1 : ℂ)

/-- The density `1_{[0,1]²}`. -/
def gSq : (Fin 2 → ℝ) → ℂ := (Icc (0 : Fin 2 → ℝ) 1).indicator fun _ => 1

theorem sa_uSq : Geo.SA ∅ uSq := by unfold uSq; sadef

theorem sa_gSq : Geo.SA ∅ gSq := by
  classical
  have h2 : gSq = fun x => if ∀ j, 0 ≤ x j ∧ x j ≤ 1 then (1 : ℂ) else 0 := by
    ext x
    simp only [gSq, indicator, mem_Icc, Pi.le_def, ← forall_and, Pi.zero_apply, Pi.one_apply]
  rw [h2]; sadef

theorem continuous_uSq : Continuous uSq := by unfold uSq; fun_prop

theorem integrable_uSq (m : ℕ) : Integrable fun x => uSq x ^ m * gSq x := by
  have e : (fun x => uSq x ^ m * gSq x) = (Icc (0 : Fin 2 → ℝ) 1).indicator fun x => uSq x ^ m := by
    funext x
    by_cases hx : x ∈ Icc (0 : Fin 2 → ℝ) 1 <;> simp [gSq, hx]
  rw [e]
  exact (integrable_indicator_iff measurableSet_Icc).2
    ((continuous_uSq.pow m).continuousOn.integrableOn_compact isCompact_Icc)

/-- The pair `(x + i y, 1_{[0,1]²})`. -/
def squarePair : SemialgPair where
  r := 1
  N := fun _ => 2
  f := fun _ => uSq
  g := fun _ => gSq
  semialg_f := fun _ => semialgFun_iff.2 sa_uSq
  semialg_g := fun _ => semialgFun_iff.2 sa_gSq
  integrable := fun _ m => integrable_uSq m

/-- The moments are `∫∫_{[0,1]²} (x + i y)^m dx dy`. -/
theorem squarePair_moment (m : ℕ) :
    squarePair.moment m = ∫ v in Icc (0 : Fin 2 → ℝ) 1, uSq v ^ m := by
  change ∑ _i : Fin 1, ∫ x, uSq x ^ m * gSq x = _
  rw [Fin.sum_univ_one, ← integral_indicator measurableSet_Icc]
  congr 1
  funext x
  by_cases hx : x ∈ Icc (0 : Fin 2 → ℝ) 1 <;> simp [gSq, hx]

/-- **The observable has two-dimensional image**: every point of the closed square
`[0,1] + i [0,1]` is a value of `u` on the support of the density. -/
theorem image_square (w : ℂ) (h0 : w.re ∈ Icc (0 : ℝ) 1) (h1 : w.im ∈ Icc (0 : ℝ) 1) :
    ∃ v ∈ Icc (0 : Fin 2 → ℝ) 1, uSq v = w := by
  refine ⟨![w.re, w.im], ⟨fun j => ?_, fun j => ?_⟩, ?_⟩
  · fin_cases j <;> simp [h0.1, h1.1]
  · fin_cases j <;> simp [h0.2, h1.2]
  · simp only [uSq, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [mul_comm]; exact Complex.re_add_im w

theorem qbar_I : Complex.I ∈ KZ.Qbar :=
  mem_algebraicClosure_iff.mpr (Complex.isIntegral_I ℚ).isAlgebraic

/-- The pair is a planar term `F(αx + βy) 1_Ω P` with `F = X`, `α = 1`, `β = i`, `P = 1`. -/
theorem planarTerm_square : Planar.PlanarTerm uSq gSq := by
  refine ⟨rfl, Icc 0 1, X, 1, Complex.I, 1, ?_, Metric.isBounded_Icc _ _, fun j => ?_,
    one_mem _, qbar_I, fun d => ?_, fun v _ => ?_, fun v hv => ?_, fun v hv => ?_⟩
  · refine semialgSet_iff.2 ?_
    classical
    have h2 : (fun x : Fin 2 → ℝ => x ∈ Icc (0 : Fin 2 → ℝ) 1) =
        fun x => ∀ j, 0 ≤ x j ∧ x j ≤ 1 := by
      ext x
      simp only [mem_Icc, Pi.le_def, ← forall_and, Pi.zero_apply, Pi.one_apply]
    rw [h2]; sadef
  · rw [coeff_X]; split_ifs
    · exact one_mem _
    · exact zero_mem _
  · rw [MvPolynomial.coeff_one]; split_ifs
    · exact one_mem _
    · exact zero_mem _
  · simp [uSq]
  · simp [gSq, hv]
  · simp [gSq, hv]

/-- **`ArcPerDecomp` holds for the complex observable `x + i y` on `[0,1]²`** (two-dimensional
image, area density). -/
theorem arcPerDecomp_square :
    ∃ (𝒟 : PerDatum) (r : ℝ) (K : ℕ) (φ ρ : Fin K → ℂ → ℂ) (a b : Fin K → ℝ) (R : ℂ → ℂ)
      (S₀ : Set ℂ), ArcPerDecomp squarePair.moment 𝒟 r φ ρ a b R S₀ :=
  arcPerDecomp_of_polytopeClass squarePair fun _ => Or.inr (Or.inl planarTerm_square)

end SemialgMoments.ArithVar.ArcPer
