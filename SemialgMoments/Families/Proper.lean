module

public import SemialgMoments.Families.Direction
public import Mathlib.Analysis.Polynomial.CauchyBound

/-!
# Properness in a good direction

Let `v` be a good direction for `g ≠ 0`.

* `continuous_coeff_lineP`: the coefficients of `t ↦ g(x + t v)` are continuous in `x`.
* **`line_zeros_bounded`**: the zeros `t` of `g(x + t v)` are bounded uniformly for `x` in a
  compact set. The proof uses Cauchy's bound and the constant top coefficient `g_top(v)`.
* `line_zeros_closed`: the set `{(x, t) | g(x + t v) = 0}` is closed.

Together, the projection of `{g = 0}` along `v` is proper with finite fibres.
-/

@[expose] public section
noncomputable section

open Set Polynomial Topology

namespace SemialgMoments.Families.OMin

theorem lineP_mul_X {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (i : Fin n) (x v : Fin n → ℝ) :
    lineP (p * MvPolynomial.X i) x v = lineP p x v * (C (x i) + C (v i) * X) := by
  simp [lineP, MvPolynomial.eval₂_mul]

theorem continuous_coeff_lineP {n : ℕ} (g : MvPolynomial (Fin n) ℝ) (v : Fin n → ℝ) (k : ℕ) :
    Continuous fun x => (lineP g x v).coeff k := by
  induction g using MvPolynomial.induction_on generalizing k with
  | C a => simp only [lineP, MvPolynomial.eval₂_C]; exact continuous_const
  | add p q hp hq =>
    simp only [lineP, MvPolynomial.eval₂_add, coeff_add]
    exact (hp k).add (hq k)
  | mul_X p i hp =>
    have h : ∀ x, (lineP (p * MvPolynomial.X i) x v).coeff k = (lineP p x v).coeff k * x i +
        (if k = 0 then 0 else (lineP p x v).coeff (k - 1) * v i) := by
      intro x
      rw [lineP_mul_X, mul_add, coeff_add, coeff_mul_C, ← mul_assoc]
      cases k with
      | zero => simp [coeff_mul_X_zero]
      | succ k => simp [coeff_mul_X, coeff_mul_C]
    simp_rw [h]
    cases k with
    | zero =>
      simp only [ite_true]
      exact ((hp 0).mul (continuous_apply i)).add continuous_const
    | succ k =>
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      exact ((hp (k + 1)).mul (continuous_apply i)).add ((hp k).mul continuous_const)

/-- **Zeros along good lines are locally bounded.** -/
theorem line_zeros_bounded {n : ℕ} {g : MvPolynomial (Fin n) ℝ} {v : Fin n → ℝ}
    (hv : MvPolynomial.eval v (MvPolynomial.homogeneousComponent g.totalDegree g) ≠ 0)
    {K : Set (Fin n → ℝ)} (hK : IsCompact K) :
    ∃ B : ℝ, ∀ x ∈ K, ∀ t : ℝ, MvPolynomial.eval (x + t • v) g = 0 → |t| ≤ B := by
  set c := MvPolynomial.eval v (MvPolynomial.homogeneousComponent g.totalDegree g)
  set D := g.totalDegree
  -- the bound function
  set F : (Fin n → ℝ) → ℝ := fun x => (∑ i ∈ Finset.range D, |(lineP g x v).coeff i|) / |c| + 1
  have hF : Continuous F :=
    ((continuous_finsetSum _ fun i _ => (continuous_coeff_lineP g v i).abs).div_const _).add
      continuous_const
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (f := F) hF.continuousOn
  refine ⟨B, fun x hx t ht => ?_⟩
  have hne : lineP g x v ≠ 0 := by
    intro h0
    have := coeff_lineP_top g x v
    rw [h0, coeff_zero] at this
    exact hv this.symm
  have hdeg : (lineP g x v).natDegree = D :=
    le_antisymm (natDegree_lineP_le g x v) (le_natDegree_of_ne_zero (by
      rw [coeff_lineP_top]; exact hv))
  have hlead : (lineP g x v).leadingCoeff = c := by
    rw [leadingCoeff, hdeg, coeff_lineP_top]
  have hroot : (lineP g x v).IsRoot t := by
    rw [IsRoot.def, eval_lineP]; exact ht
  have h1 := hroot.norm_lt_cauchyBound hne
  have h2 : (cauchyBound (lineP g x v) : ℝ) ≤ F x := by
    have hsup : ((Finset.range D).sup fun i => ‖(lineP g x v).coeff i‖₊) ≤
        ∑ i ∈ Finset.range D, ‖(lineP g x v).coeff i‖₊ :=
      Finset.sup_le fun i hi => Finset.single_le_sum (f := fun j => ‖(lineP g x v).coeff j‖₊)
        (fun _ _ => zero_le) hi
    have hsup' : (((Finset.range D).sup fun i => ‖(lineP g x v).coeff i‖₊ : NNReal) : ℝ) ≤
        ∑ i ∈ Finset.range D, |(lineP g x v).coeff i| := by
      have := NNReal.coe_le_coe.2 hsup
      simpa [NNReal.coe_sum] using this
    have hc : 0 < |c| := abs_pos.2 hv
    simp only [cauchyBound, hdeg, hlead, NNReal.coe_add, NNReal.coe_div, NNReal.coe_one,
      coe_nnnorm, Real.norm_eq_abs, F]
    gcongr
  have h3 : F x ≤ B := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hB x hx)
  have : |t| < F x := by
    have := NNReal.coe_lt_coe.2 h1
    simp only [coe_nnnorm, Real.norm_eq_abs] at this
    linarith
  linarith

theorem line_zeros_closed {n : ℕ} (g : MvPolynomial (Fin n) ℝ) (v : Fin n → ℝ) :
    IsClosed {p : (Fin n → ℝ) × ℝ | MvPolynomial.eval (p.1 + p.2 • v) g = 0} :=
  isClosed_eq ((MvPolynomial.continuous_eval g).comp
    (continuous_fst.add (continuous_snd.smul continuous_const))) continuous_const

end SemialgMoments.Families.OMin
